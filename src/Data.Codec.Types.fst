(* Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later *)

(**
Data.Codec.Types — Core types, record codec, helpers, lemmas, and combinators.

This module defines the bidirectional codec framework: a [codec a] is a
verified serializer/deserializer pair with roundtrip, error-bounds, and
n-bounds proofs.  All 22 combinators are standalone functions
returning codec records — no GADT, no n, no mutual recursion.

@header Data.Codec.Types

@section Types
- [codec a] — the legacy 8-field record: enc, dec, wfcv, wfcv_prop,
  rest_cond, roundtrip, dec_err_bound, dec_consumed_bound
- [codec_v2 a] — the strict partial isomorphism (Amendment 6): enc, dec,
  wfcv, rest_cond, rest_cond_v, law_fwd, law_bwd.  Coexistence only: the
  legacy [codec] has not been deleted, but **eleven [codec_v2] instances now
  ship** (see `@section codec_v2` below; F94–F101).  ⚠ `_v2` is a TEMPORARY
  name — Phase 5 deletes the legacy [codec] and renames this one to [codec].
  See the record's doc.
- [error_code] — sum type of parse errors
- [decode_error] — error record with position and optional label
- [decode_result a] — either an error or a value + bytes consumed

@section Combinators
Leaf: token, byte_val, satisfy, pure, uint8,
       word16be, word16le, word32be, word32le, varint, digits_to_int
Combinator: custom, product, sum, map_, count, label, alt,
            satisfy_many0, satisfy_many1, take_until, sep_by1,
            sep_by1_trailing, sep_by1_opt_trailing, opt_prefixed
Helpers (not codecs): one_of (returns an ad-hoc triple)

@section codec_v2
Strict instances (minimal ABI, no side condition on any law):
  token_v, byte_val_v, satisfy_v, pure_v, product_v, sum_v, map_v,
  count_v, label_v, bytes_v  (and text_v in [Data.Codec.Text])
T4.2b facets (F98, F101): take_v, then_drop_v, drop_then_v, between_v,
  optional_v, choice_v  (choice_v takes `squash (disjoint_all_v c1 c2)`)

⚠️ `text`, `bytes` and the ASCII predicates live in [Data.Codec.Text]
(module split, `fstar-codec` 0fdade0).  This module must NOT depend on it.

@section Lemmas
All lemmas are called explicitly in roundtrip proofs.  SMTPat is used
sparingly and only on pattern-matching decoders (bytes_decode,
lemma_seq_cons_append).

@section Proofs
Every combinator carries its own roundtrip, dec_err_bound, and
dec_consumed_bound proof.  Z3 rlimits are kept ≤ 120 via structural
decomposition (two exceptions, both documented in place:
`sep_by1_opt_trailing_roundtrip` and the `take_until` induction).  Zero
admits module-wide.  The [one_of] helper
returns an ad-hoc (enc, dec, wfcv) triple (its roundtrip is proven
per-instantiation for a concrete literal set); [take_until] is a genuine
[codec (list byte)] with a generic 0-admit roundtrip — see their NOTEs.
*)
module Data.Codec.Types

open FStar.Seq
open FStar.Seq.Properties
open FStar.UInt8
open FStar.UInt32
open FStar.List.Tot
open FStar.Math.Lemmas

module Seq = FStar.Seq
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module Classical = FStar.Classical


(** Core Types *)


(** A byte is a [UInt8.t]. *)
type byte = U8.t


(** A sequence of bytes. *)
type byte_seq = Seq.seq byte


(** Error codes returned by decoders. *)
type error_code =
  | UnexpectedEndOfInput    (** General: ran out of bytes while parsing. *)
  | ExpectedByte of byte    (** Expected a specific byte, got something else. *)
  | ExpectedPredicate       (** A byte failed a predicate check (e.g., is_digit, satisfy). *)
  | ExpectedEndOfInput      (** Expected exactly N bytes, got fewer.
                                Used by [text] combinator for fixed-string matching.
                                Distinct from [UnexpectedEndOfInput] which is general. *)
  | ExpectedText            (** Text literal mismatch in [text] combinator. *)
  | ExpectedSumTag           (** Sum tag byte not 0x00 or 0x01. *)


(** A decode error with code, position, and optional label. *)
type decode_error = { err_code: error_code; err_pos: nat; label: option string }


(** Construct a [decode_error] with no label.

    Use this instead of a record literal to ensure [label = None] by default. *)
let mk_decode_error (c: error_code) (n: nat) : decode_error =
  { err_code = c; err_pos = n; label = None }


(** Result of decoding: either an error or a value plus bytes consumed. *)
type decode_result (a: Type0) = either decode_error (a & nat)


(** Clamp negative integers to 0.

    Negative inputs are silently clamped to 0.  All codec wfcv guards
    reject negative values before reaching encoders, so this clamping
    is only a safety net for unguarded calls.  If [nat_of_int] receives
    a negative argument, the wfcv precondition failed first. *)
let nat_of_int (x: int) : nat = if x < 0 then 0 else x


(** Convert [nat] to [U32.t], clamping values ≥ 2^32 to 2^32−1.

    Prefer [u32_of_small_nat] when you have a proof that [n < 4294967296].
    Only use this when clamping is acceptable (e.g., error positions that
    are already bounded by buffer length). *)
let u32_of_nat (n: nat) : U32.t =
  U32.uint_to_t (if n > 4294967295 then 4294967295 else n)


(** A verified bidirectional codec for values of type ['a].

    Eight fields:
    - [enc]: serializer from ['a] to [byte_seq]
    - [dec]: deserializer from [byte_seq] to [decode_result a]
    - [wfcv]: well-formed-value guard (runtime-checkable)
    - [wfcv_prop]: well-formed-value property (proof-only, e.g., [v == x] for pure)
    - [rest_cond]: suffix condition — what must hold of bytes after the encoded value
    - [roundtrip]: lemma proving [dec (enc v ++ r) == Inr (v, |enc v|)]
      when [wfcv], [wfcv_prop], and [rest_cond] hold
    - [dec_err_bound]: lemma proving error position ≤ s length
    - [dec_consumed_bound]: lemma proving n bytes ≤ s length *)
noeq


type codec (a: Type) = {
  enc        : a -> Tot byte_seq;
  dec        : byte_seq -> Tot (decode_result a);
  wfcv       : a -> Tot bool;
  wfcv_prop  : a -> Tot prop;
  rest_cond  : a -> byte_seq -> Tot prop;
  roundtrip  : (v: a) -> (r: byte_seq) -> Lemma
    (requires wfcv v /\ wfcv_prop v /\ rest_cond v r)
    (ensures dec (enc v `Seq.append` r) == Inr (v, Seq.length (enc v)));
  dec_err_bound : (s: byte_seq) -> Lemma
    (ensures (match dec s with Inl err -> err.err_pos <= Seq.length s | _ -> True));
  dec_consumed_bound : (s: byte_seq) -> Lemma
    (ensures (match dec s with Inr (_, n) -> n <= Seq.length s | _ -> True));
}


(** pow2 *)
#push-options "--z3rlimit 40"
(* pow2 returns int (not nat) because callers use it in varint arithmetic
   expressions with mixed int+nat operands (e.g., value + piece * pow2 shift
   where value: int). int return type avoids explicit nat→int casts at each
   call site while staying within F*'s type promotion rules. *)


(** pow2. *)
let rec pow2 (n: nat) : Tot int (decreases n) =
  if n = 0 then 1 else 2 * pow2 (n - 1)
#pop-options


(** Length of the encoding of value [v] under codec [c]. *)
let len_of_enc (#a:Type) (c: codec a) (v: a) : GTot nat = Seq.length (c.enc v)


(** bytes_decode *)
let rec bytes_decode (bs: list byte) (s: byte_seq) : Tot (decode_result unit) (decreases bs) =
  match bs with
  | [] -> Inr ((), 0)
  | b :: tl ->
    if Seq.length s = 0 then Inl (mk_decode_error UnexpectedEndOfInput 0)
    else if Seq.index s 0 = b then
      match bytes_decode tl (Seq.slice s 1 (Seq.length s)) with
      | Inl err -> Inl ({err with err_pos = err.err_pos + 1})
      | Inr ((), n) -> Inr ((), 1 + n)
    else Inl (mk_decode_error (ExpectedByte b) 0)


(** varint_decode_go *)
#push-options "--z3rlimit 40"
let rec varint_decode_go (s: byte_seq) (n: nat) (p: nat) (value: int) (shift: nat)
  : Tot (decode_result int) (decreases n) =
  if n = 0 then Inl (mk_decode_error UnexpectedEndOfInput p)
  else if p >= Seq.length s then Inl (mk_decode_error UnexpectedEndOfInput p)
  else let b = U8.v (Seq.index s p) in
    let piece = b % 128 in
    let v' = value + piece * pow2 shift in
    if b < 128 then Inr (v', p + 1)
    else varint_decode_go s (n - 1) (p + 1) v' (shift + 7)
#pop-options


(** varint_encode_go *)
#push-options "--z3rlimit 40"
let rec varint_encode_go (nbytes: nat) (i: nat) (v: nat) (a: list byte)
  : Tot (list byte) (decreases (nbytes - i)) =
  if i >= nbytes then rev a
  else if v < 128 then rev ((U8.uint_to_t (nat_of_int v)) :: a)
  else let b = U8.uint_to_t (nat_of_int ((v % 128) + 128)) in
       varint_encode_go nbytes (i + 1) (v / 128) (b :: a)
#pop-options


(** digits_encode *)
#push-options "--z3rlimit 40"
let rec digits_encode (n: nat) : Tot (list byte) (decreases n) =
  if n < 10 then [U8.uint_to_t (0x30 + n)]
  else digits_encode (n / 10) @ [U8.uint_to_t (0x30 + (n % 10))]
#pop-options


(** Digit helpers *)
let dec_nat (k: nat) : nat = if k = 0 then 0 else k - 1


(** True if byte is an ASCII digit (0x30-0x39). *)
let is_digit (b: byte) : bool = 0x30 <= U8.v b && U8.v b <= 0x39


(** Accumulate integer value from digit byte list. *)
let rec acc_digits (ds: list byte) (a: int) : Tot int (decreases ds) =
  match ds with
  | [] -> a
  | d :: tl ->
    if is_digit d then acc_digits tl (a * 10 + (U8.v d - 0x30))
    else acc_digits tl a


(** True if every byte in the list is a digit. *)
let all_digits (ds: list byte) : bool = List.Tot.for_all is_digit ds


(**
[digits_to_int_decode_go]: the numeral walk.

A numeral has at least one digit, so a *success* SHALL have consumed at least
one byte.  Both stops (budget exhausted at `k = 0`, and input exhausted at
`i >= |s|`) therefore require `i > 0` as well as `f a`.  "Ran out of input" at
`i = 0` is a rejection (`ExpectedPredicate`), not a value: without the `i > 0`
conjunct the empty input decodes to `0` while `enc 0` is one byte, which makes
`law_bwd` FALSE (`research.md` F61).

The guard is rejection-only: every input the encoder can produce has at least
one digit, so every in-domain decode is unchanged (`REQ-ISO-PRESERVE`).
*)
#push-options "--z3rlimit 40"
let rec digits_to_int_decode_go (f: int -> bool) (s: byte_seq) (k: nat) (a: int) (i: nat)
  : Tot (decode_result int) (decreases k) =
  if k = 0 then
    if f a && i > 0 then Inr (a, i) else Inl (mk_decode_error ExpectedPredicate i)
  else if i >= Seq.length s then
    if f a && i > 0 then Inr (a, i) else Inl (mk_decode_error ExpectedPredicate i)
  else let b = U8.v (Seq.index s i) in
    if 0x30 <= b && b <= 0x39 then
      digits_to_int_decode_go f s (k-1) (a * 10 + (b - 0x30)) (i+1)
    else if i = 0 then Inl (mk_decode_error ExpectedPredicate 0)
    else if f a then Inr (a, i)
    else Inl (mk_decode_error ExpectedPredicate i)
#pop-options


(** Decode a digit string to integer, bounded by max digits and predicate. *)
let digits_to_int_decode (n: pos) (f: int -> bool) (s: byte_seq) : Tot (decode_result int) =
  digits_to_int_decode_go f s n 0 0


(** U32 bridge lemmas *)


(** Lemma: [10 < 2^32], proved by normalization. *)
let lemma_10_lt_u32max () : Lemma (10 < 4294967296) =
  assert_norm (10 < 4294967296)


(** Convert a nat known to be [< 2^32] into a [U32.t] without clamping.

    Requires proof that [x < 4294967296]. *)
let u32_of_small_nat (x: nat{x < 4294967296}) : Tot U32.t =
  assert_norm (pow2 32 = 4294967296);
  U32.uint_to_t x


(** Lemma: U32.v (u32_of_small_nat x) == x for bounded x. *)
let lemma_u32_v_small_nat (x: nat) : Lemma
  (requires x < 4294967296)
  (ensures U32.v (u32_of_small_nat x) == x)
  = assert_norm (pow2 32 = 4294967296);
    FStar.Math.Lemmas.small_mod x (pow2 32)


(** lemma_u32_bound_transitive is the canonical bound lemma. *)
(** lemma_u32_bound and lemma_bound_10 are convenience wrappers. *)
let lemma_u32_bound_transitive (x: nat) (n: nat) (m: U32.t) : Lemma
  (requires x <= n /\ n <= U32.v m)
  (ensures x < 4294967296)
  = assert_norm (pow2 32 = 4294967296);
    assert (U32.v m < 4294967296);
    assert (x < 4294967296)


(** Lemma: n ≤ U32.v len implies n < 2^32. *)
let lemma_u32_bound (n: nat) (m: U32.t) : Lemma
  (requires n <= U32.v m)
  (ensures n < 4294967296)
  = lemma_u32_bound_transitive n n m


(** Lemma: x ≤ 10 implies x < 2^32. *)
let lemma_bound_10 (x: nat) : Lemma
  (requires x <= 10)
  (ensures x < 4294967296)
  = lemma_10_lt_u32max ();
    lemma_u32_bound_transitive x 10 (u32_of_small_nat 10)


(** Lemma: error position shifted by buffer offset stays within U32 range. *)
let lemma_decode_err_pos_bound (i n: U32.t) (err_pos: nat) : Lemma
  (requires
    U32.v i + U32.v n < 4294967296 /\
    err_pos <= U32.v n)
  (ensures U32.v i + err_pos < 4294967296)
  = assert_norm (pow2 32 = 4294967296);
    assert (U32.v i + err_pos <= U32.v i + U32.v n);
    assert (U32.v i + err_pos < 4294967296)


(** Lemma: seq_of_list (seq_to_list s) == s (roundtrip identity). *)
let lemma_seq_list_bij (s: byte_seq) : Lemma
  (ensures seq_of_list (Seq.seq_to_list s) == s)
  = Seq.lemma_eq_intro (seq_of_list (Seq.seq_to_list s)) s


(** Lemma: seq_to_list (seq_of_list l) == l (roundtrip identity). *)
let rec lemma_seq_list_bij_rev (l: list byte) : Lemma
  (ensures Seq.seq_to_list (seq_of_list l) == l)
  (decreases l)
  = match l with
    | [] -> ()
    | _ :: tl -> lemma_seq_list_bij_rev tl


(** Lemma: Seq.length (seq_of_list l) == List.Tot.length l. *)
let rec lemma_seq_of_list_length (l: list byte) : Lemma
  (ensures Seq.length (seq_of_list l) == List.Tot.length l)
  (decreases l)
  = match l with
    | [] -> ()
    | _ :: tl -> lemma_seq_of_list_length tl


(** Lemma: [seq_to_list] distributes over append for a [seq_of_list] prefix.
    [seq_to_list (seq_of_list l ++ s) == l ++ seq_to_list s] for an arbitrary
    suffix [s].

    Proven by induction on [l] using the transparent internal stdlib bridges
    [FStar.Seq.Base.lemma_seq_of_list_cons], [FStar.Seq.Properties.append_cons],
    and [FStar.Seq.Base.lemma_seq_to_list_cons].  This is the fact fstar-proofs
    §11/§59/§60 described as "unprovable across module boundaries" — it is
    provable when the internal (transparent [= ()]) bridge lemmas are chained
    explicitly (precedent: [Network.IPv6.lemma_seq_to_list_of_list_append],
    0-admit, --z3rlimit 2000).  It is the bridge a [seq_to_list]-at-the-boundary
    decoder needs for a GENERAL-\ suffix roundtrip. *)
#push-options "--z3rlimit 2000"
let rec lemma_seq_to_list_of_list_append (l: list byte) (s: byte_seq) : Lemma
  (ensures Seq.seq_to_list (seq_of_list l `Seq.append` s) == l @ Seq.seq_to_list s)
  (decreases l)
  = match l with
    | [] ->
        Seq.lemma_eq_intro (seq_of_list [] `Seq.append` s) s;
        assert (Seq.seq_to_list (seq_of_list [] `Seq.append` s) == Seq.seq_to_list s);
        assert ([] @ Seq.seq_to_list s == Seq.seq_to_list s);
        ()
    | h :: t ->
        lemma_seq_to_list_of_list_append t s;
        let st = seq_of_list t in
        FStar.Seq.Base.lemma_seq_of_list_cons h t;
        FStar.Seq.Properties.append_cons h st s;
        let combined = st `Seq.append` s in
        FStar.Seq.Base.lemma_seq_to_list_cons h combined;
        assert (seq_of_list (h :: t) == Seq.cons h st);
        assert (Seq.cons h st `Seq.append` s == Seq.cons h combined);
        assert (Seq.seq_to_list (Seq.cons h combined) == h :: Seq.seq_to_list combined);
        assert (Seq.seq_to_list combined == t @ Seq.seq_to_list s);
        ()
#pop-options


(** Bytes decode bound lemmas *)
let lemma_bytes_decode_nil (s: byte_seq) : Lemma
  (ensures bytes_decode [] s == Inr ((), 0))
  [SMTPat (bytes_decode [] s)] = ()


(** Lemma: SMTPat unfold for bytes_decode on a cons list. *)
let lemma_bytes_decode_cons (b: byte) (tl: list byte) (s: byte_seq) : Lemma
  (ensures bytes_decode (b :: tl) s ==
    (if Seq.length s = 0 then Inl (mk_decode_error UnexpectedEndOfInput 0)
     else if Seq.index s 0 = b then
       match bytes_decode tl (Seq.slice s 1 (Seq.length s)) with
       | Inl err -> Inl ({err with err_pos = err.err_pos + 1})
       | Inr ((), n) -> Inr ((), 1 + n)
     else Inl (mk_decode_error (ExpectedByte b) 0)))
  [SMTPat (bytes_decode (b :: tl) s)] = ()


#push-options "--z3rlimit 80"
(** [lemma_bytes_decode_prefix]: decoding a byte-list depends only on a bounded
    prefix of the input. Extends [bytes_decode] to equal-length slices. *)
let rec lemma_bytes_decode_prefix (bs: list byte) (s: byte_seq) (i n m: nat)
  : Lemma
    (requires
      i + n <= Seq.length s /\
      List.Tot.length bs <= n /\
      n <= m /\
      i + m <= Seq.length s)
    (ensures bytes_decode bs (Seq.slice s i (i + n)) ==
             bytes_decode bs (Seq.slice s i (i + m)))
    (decreases bs)
  = match bs with
    | [] -> ()
    | b :: tl ->
        if Seq.index s i = b then begin
          lemma_bytes_decode_prefix tl s (i + 1) (n - 1) (m - 1);
          Seq.Properties.slice_slice s i (i + n) 1 n;
          Seq.Properties.slice_slice s i (i + m) 1 m
        end else ()
#pop-options


(** Lemma: successful bytes_decode consumes exactly |bs| bytes. *)
let rec lemma_bytes_decode_inr_consumed (bs: list byte) (s: byte_seq) (n: nat)
  : Lemma
    (requires bytes_decode bs s == Inr ((), n))
    (ensures n == List.Tot.length bs)
    (decreases bs)
  = match bs with
    | [] -> ()
    | b :: tl ->
        lemma_bytes_decode_cons b tl s;
        let tail_r = bytes_decode tl (Seq.slice s 1 (Seq.length s)) in
        match tail_r with
        | Inr ((), n) ->
            lemma_bytes_decode_inr_consumed tl (Seq.slice s 1 (Seq.length s)) n
        | Inl _ -> ()


(** Lemma: bytes_decode error position is bounded by the byte list length. *)
let rec lemma_bytes_decode_inl_bound (bs: list byte) (s: byte_seq) (err: decode_error)
  : Lemma
    (requires bytes_decode bs s == Inl err)
    (ensures err.err_pos <= List.Tot.length bs)
    (decreases bs)
  = match bs with
    | [] -> ()
    | b :: tl ->
      lemma_bytes_decode_cons b tl s;
      if Seq.length s = 0 then ()
      else if Seq.index s 0 = b then begin
        let tail_r = bytes_decode tl (Seq.slice s 1 (Seq.length s)) in
        match tail_r with
        | Inl tail_err ->
            lemma_bytes_decode_inl_bound tl (Seq.slice s 1 (Seq.length s)) tail_err;
            ()
        | _ -> ()
      end else ()


(** Proves that bytes_decode error positions are bounded by the input length. *)
(** Stronger than lemma_bytes_decode_inl_bound (which bounds by |bs|). *)
let rec lemma_bytes_decode_err_pos_le_input (bs: list byte) (s: byte_seq) : Lemma
  (ensures (match bytes_decode bs s with
            | Inl err -> err.err_pos <= Seq.length s
            | _ -> True))
  (decreases bs)
  = match bs with
    | [] -> ()
    | b :: tl ->
      lemma_bytes_decode_cons b tl s;
      if Seq.length s = 0 then ()
      else if Seq.index s 0 = b then begin
        lemma_bytes_decode_err_pos_le_input tl (Seq.slice s 1 (Seq.length s));
        let tail_r = bytes_decode tl (Seq.slice s 1 (Seq.length s)) in
        match tail_r with
        | Inl tail_err -> ()
        | _ -> ()
      end else ()


(** Proves that bytes_decode success means n <= Seq.length s. *)
#push-options "--z3rlimit 40"
let rec lemma_bytes_decode_consumed_le_input (bs: list byte) (s: byte_seq) : Lemma
  (ensures (match bytes_decode bs s with
            | Inr (_, n) -> n <= Seq.length s
            | _ -> True))
  (decreases bs)
  = match bs with
    | [] -> ()
    | b :: tl ->
      lemma_bytes_decode_cons b tl s;
      if Seq.length s = 0 then ()
      else if Seq.index s 0 = b then begin
        lemma_bytes_decode_consumed_le_input tl (Seq.slice s 1 (Seq.length s));
        match bytes_decode tl (Seq.slice s 1 (Seq.length s)) with
        | Inr (_, n) -> ()
        | _ -> ()
      end else ()
#pop-options


(** Varint decode bound lemmas *)
let shift_result (#a:Type) (p: nat) (r: decode_result a) : decode_result a =
  match r with
  | Inr (v, n) -> Inr (v, p + n)
  | Inl err -> Inl ({err with err_pos = err.err_pos + p})


#push-options "--z3rlimit 80"
(** [lemma_varint_decode_shift]: decoding from an offset equals shifting the
    decoded result by that offset.  Key to the [varint] prefix-invariance proof. *)
let rec lemma_varint_decode_shift
  (s: byte_seq) (n p: nat) (value: int) (shift: nat)
  : Lemma
    (requires p + n <= Seq.length s)
    (ensures varint_decode_go s n p value shift ==
             shift_result p (varint_decode_go (Seq.slice s p (p + n)) n 0 value shift))
    (decreases n)
  = if n = 0 then ()
    else begin
      let sub = Seq.slice s p (p + n) in
      let b = U8.v (Seq.index s p) in
      if b < 128 then ()
      else begin
        let piece = b % 128 in
        let v' = value + piece * pow2 shift in
        let shift' : nat = shift + 7 in
        lemma_varint_decode_shift s (n - 1) (p + 1) v' shift';
        lemma_varint_decode_shift sub (n - 1) 1 v' shift';
        Seq.Properties.slice_slice s p (p + n) 1 n;


        (* slice_slice above proves Seq.slice sub 1 n == Seq.slice s (p+1) (p+n).
           Chain: (1) vgo at p+1 == shift_result(p+1)(vgo on slice), (2) vgo on sub's sub ==
           shift_result(1)(vgo on sub-slice).  slice_slice bridges sub's sub == s's sub-sub. *)
        assert (varint_decode_go s n p value shift ==
                varint_decode_go s (n - 1) (p + 1) v' shift');
        assert (varint_decode_go s (n - 1) (p + 1) v' shift' ==
                shift_result (p + 1)
                  (varint_decode_go (Seq.slice s (p + 1) (p + n))
                                   (n - 1) 0 v' shift'));
        ()
      end
    end
#pop-options


(** Lemma: successful varint decode consumed is in (pos, pos+fuel]. *)
let rec lemma_varint_decode_inr_bound (s: byte_seq) (n p: nat) (value: int) (shift: nat)
                                       (v: int) (out_pos: nat)
  : Lemma
    (requires varint_decode_go s n p value shift == Inr (v, out_pos))
    (ensures out_pos <= p + n /\ out_pos > p)
    (decreases n)
  = if n = 0 then ()
    else if p >= Seq.length s then ()
    else begin
      let b = U8.v (Seq.index s p) in
      if b < 128 then ()
      else begin
        let piece = b % 128 in
        let v' = value + piece * pow2 shift in
        lemma_varint_decode_inr_bound s (n - 1) (p + 1) v' (shift + 7) v out_pos
      end
    end


(** Lemma: varint decode with fuel=10 consumes at most 10 bytes. *)
let lemma_varint_decode_inr_bound_10 (s: byte_seq) (v: int) (out_pos: nat) : Lemma
  (requires varint_decode_go s 10 0 0 0 == Inr (v, out_pos))
  (ensures out_pos <= 10 /\ out_pos > 0)
  = lemma_varint_decode_inr_bound s 10 0 0 0 v out_pos


(** Proves that a successful varint decode never consumes more bytes *)
(** than the input length. Structural induction on n. *)
#push-options "--z3rlimit 40"
let rec lemma_varint_decode_consumed_le_len (s: byte_seq) (n p: nat) (value: int) (shift: nat)
  : Lemma
    (ensures (match varint_decode_go s n p value shift with
              | Inr (_, n) -> n <= Seq.length s
              | Inl _ -> True))
    (decreases n)
  = if n = 0 then ()
    else if p >= Seq.length s then ()
    else begin
      let b = U8.v (Seq.index s p) in
      if b < 128 then ()
      else begin
        let piece = b % 128 in
        let v' = value + piece * pow2 shift in
        lemma_varint_decode_consumed_le_len s (n - 1) (p + 1) v' (shift + 7)
      end
    end
#pop-options


(** Lemma: varint decode error position ≤ input length. *)
let rec lemma_varint_decode_inl_len_bound (s: byte_seq) (n p: nat) (value: int) (shift: nat)
                                       (err: decode_error)
  : Lemma
    (requires varint_decode_go s n p value shift == Inl err /\ p <= Seq.length s)
    (ensures err.err_pos <= Seq.length s)
    (decreases n)
  = if n = 0 then ()
    else if p >= Seq.length s then ()
    else begin
      let b = U8.v (Seq.index s p) in
      if b < 128 then ()
      else begin
        let piece = b % 128 in
        let v' = value + piece * pow2 shift in
        lemma_varint_decode_inl_len_bound s (n - 1) (p + 1) v' (shift + 7) err
      end
    end


(** Digit decode bound lemmas *)
let rec lemma_digits_decode_inr_len_bound (f: int -> bool) (s: byte_seq) (k: nat)
                                       (a: int) (i: nat) (v: int) (n: nat)
  : Lemma
    (requires digits_to_int_decode_go f s k a i == Inr (v, n) /\ i <= Seq.length s)
    (ensures n <= Seq.length s)
    (decreases k)
  = if k = 0 then ()
    else if i >= Seq.length s then ()
    else begin
      let b = U8.v (Seq.index s i) in
      if 0x30 <= b && b <= 0x39 then begin
        assert (i + 1 <= Seq.length s);
        lemma_digits_decode_inr_len_bound f s (k-1)
          (a * 10 + (b - 0x30)) (i+1) v n
      end
      else ()
    end


(** Lemma: digits decode go bounds both Inr consumed and Inl err_pos. *)
let rec lemma_digits_decode_go_len_bound (f: int -> bool) (s: byte_seq) (k: nat) (a: int) (i: nat)
  : Lemma
    (requires i <= Seq.length s)
    (ensures (
      match digits_to_int_decode_go f s k a i with
      | Inr (v, n) -> n <= Seq.length s
      | Inl err -> err.err_pos <= Seq.length s))
    (decreases k)
  = if k = 0 then ()
    else if i >= Seq.length s then ()
    else begin
      let b = U8.v (Seq.index s i) in
      if 0x30 <= b && b <= 0x39 then begin
        assert (i + 1 <= Seq.length s);
        lemma_digits_decode_go_len_bound f s (k-1) (a * 10 + (b - 0x30)) (i+1)
      end
      else ()
    end


(** lemma_list_to_slice *)
#push-options "--z3rlimit 80"
let lemma_list_to_slice (l: list byte) (s: byte_seq) (p n: nat) : Lemma
    (requires
      p + n <= Seq.length s /\
      List.Tot.length l == n /\
      (forall (i: nat). i < n ==>
        List.Tot.index l i == Seq.index s (p + i)))
    (ensures seq_of_list l == Seq.slice s p (p + n))
  = let n = n in
    let o = p in
    let sl = Seq.slice s o (o + n) in
    let seq_l = seq_of_list l in
    let rec aux (i: nat) : Lemma
      (requires i <= n)
      (ensures (forall (j: nat). j < i ==> Seq.index seq_l j == Seq.index sl j))
      (decreases i)
    = if i = 0 then ()
      else begin
        aux (i - 1);
        let j = i - 1 in
        assert (Seq.index seq_l j == List.Tot.index l j);
        assert (Seq.index sl j == Seq.index s (o + j));
        assert (List.Tot.index l j == Seq.index s (o + j))
      end
    in
    aux n;
    Seq.lemma_eq_intro seq_l sl;
    Seq.lemma_eq_elim seq_l sl;
    ()
#pop-options


(** Infrastructure lemmas *)


(** slice after prefix *)
#push-options "--z3rlimit 80"
let lemma_slice_after_prefix (enc: byte_seq) (r: byte_seq) : Lemma
  (ensures Seq.slice (Seq.append enc r) (Seq.length enc)
    (Seq.length (Seq.append enc r)) == r)
  = Seq.lemma_len_append enc r;
    assert (Seq.length (Seq.append enc r) == Seq.length enc + Seq.length r);
    Seq.lemma_eq_intro
      (Seq.slice (Seq.append enc r) (Seq.length enc)
        (Seq.length enc + Seq.length r)) r;
    Seq.lemma_eq_elim
      (Seq.slice (Seq.append enc r) (Seq.length enc)
        (Seq.length enc + Seq.length r)) r
#pop-options


(** slice of append prefix: slice(s1 ++ s2, 0, |s1|) == s1 *)
let lemma_slice_append_prefix (s1 s2: byte_seq) : Lemma
  (ensures Seq.slice (Seq.append s1 s2) 0 (Seq.length s1) == s1)
  =
  Seq.lemma_len_append s1 s2;
  Seq.lemma_eq_intro (Seq.slice (Seq.append s1 s2) 0 (Seq.length s1)) s1


(** slice of cons *)
#push-options "--z3rlimit 40"
let lemma_slice_cons_spec (#a:Type) (x: a) (s: Seq.seq a) : Lemma
  (ensures Seq.slice (Seq.cons x s) 1 (Seq.length s + 1) == s)
  = Seq.lemma_eq_intro (Seq.slice (Seq.cons x s) 1 (Seq.length s + 1)) s;
    Seq.lemma_eq_elim (Seq.slice (Seq.cons x s) 1 (Seq.length s + 1)) s
#pop-options


(** Sequence equality from pointwise index equality.

    [Seq.lemma_eq_intro] relates two sequences whose lengths and pointwise
    indices agree, but in a goal that has already fixed the two slices the
    lengths are the parts SMT does not recover.  Stating them as an explicit
    hypothesis (with [n] threaded) makes the step reusable. *)
#push-options "--z3rlimit 40"
let lemma_eq_of_pointwise (#a:Type) (s1 s2: Seq.seq a) (n: nat) : Lemma
  (requires
    Seq.length s1 == n /\
    Seq.length s2 == n /\
    (forall (j: nat). j < n ==> Seq.index s1 j == Seq.index s2 j))
  (ensures Seq.equal s1 s2)
  = Seq.lemma_eq_intro s1 s2
#pop-options


(** Index of a one-off slice: [Seq.index (Seq.slice s 1 |s|) j == Seq.index s (j + 1)].

    Bridges a tail's index to the whole's index.  The fact itself is the stdlib's
    [FStar.Seq.Base.lemma_index_slice] (an [SMTPat] on [index (slice s i j) k]);
    this wrapper exists to name it, so that a proof that walks a tail can cite
    one lemma instead of depending on a trigger firing. *)
#push-options "--z3rlimit 40"
let lemma_index_slice_succ (#a:Type) (s: Seq.seq a) (j: nat) : Lemma
  (requires 1 + j < Seq.length s)
  (ensures Seq.index (Seq.slice s 1 (Seq.length s)) j == Seq.index s (j + 1))
  = Seq.lemma_index_slice s 1 (Seq.length s) j;
    assert (Seq.index (Seq.slice s 1 (Seq.length s)) j == Seq.index s (j + 1))
#pop-options


(** Tail of a one-off slice: [slice (slice s 1 |s|) 1 |s|-1 == slice s 2 |s|].

    The recursion that walks a tail reaches the tail of the tail, so the induction
    hypothesis must be applied at the *syntactic* sequence [slice s 1 (|s|)].
    [Seq.Properties.slice_slice] supplies this equation only as
    [slice s 1 (0 + (|s| - 1))], which does not match the endpoint [|s|]; the
    pointwise form below does. *)
#push-options "--z3rlimit 40"
let lemma_slice_tail (#a:Type) (s: Seq.seq a) : Lemma
  (requires 2 <= Seq.length s)
  (ensures Seq.equal
    (Seq.slice (Seq.slice s 1 (Seq.length s)) 1 (Seq.length s - 1))
    (Seq.slice s 2 (Seq.length s)))
  = let outer = Seq.slice s 1 (Seq.length s) in
    let lhs = Seq.slice outer 1 (Seq.length s - 1) in
    let rhs = Seq.slice s 2 (Seq.length s) in
    lemma_eq_of_pointwise lhs rhs (Seq.length s - 2)
#pop-options


(** bytes self-prefix *)
#push-options "--z3rlimit 80"
let rec lemma_bytes_self_prefix_spec (bs: list byte) (r: byte_seq) : Lemma
  (ensures bytes_decode bs (Seq.append (seq_of_list bs) r) == Inr ((), List.Tot.length bs))
  (decreases bs)
  = match bs with
    | [] -> ()
    | b :: tl ->
        let s_tl = seq_of_list tl in
        let s_app = Seq.append s_tl r in
        Seq.append_assoc (Seq.create 1 b) s_tl r;
        lemma_slice_cons_spec b s_app;
        lemma_bytes_self_prefix_spec tl r;
        ()
#pop-options


(** Digit lemma infrastructure *)
#push-options "--z3rlimit 40"
let rec lemma_all_digits_append_helper (ds1 ds2: list byte) : Lemma
  (ensures all_digits (ds1 @ ds2) == (all_digits ds1 && all_digits ds2))
  (decreases ds1)
  = match ds1 with
    | [] -> ()
    | d :: tl -> lemma_all_digits_append_helper tl ds2
#pop-options


#push-options "--z3rlimit 40"
(** [lemma_all_digits_cons]: a digit block splits into its head and tail. *)
#push-options "--z3rlimit 40"
let lemma_all_digits_cons (d: byte) (tl: list byte)
  : Lemma
    (requires all_digits (d :: tl))
    (ensures is_digit d /\ all_digits tl)
  = ()
#pop-options

(** [lemma_acc_digits_cons]: one digit step of the accumulator. *)
#push-options "--z3rlimit 40"
let lemma_acc_digits_cons (d: byte) (tl: list byte) (a: int)
  : Lemma
    (requires is_digit d)
    (ensures acc_digits (d :: tl) a == acc_digits tl (a * 10 + (U8.v d - 0x30)))
  = ()
#pop-options

(** [lemma_digits_encode_all_digits_helper]: [digits_encode] emits only digit bytes. *)
let rec lemma_digits_encode_all_digits_helper (n: nat) : Lemma
  (ensures all_digits (digits_encode n))
  (decreases n)
  = if n < 10 then ()
    else begin
      let ds_pre = digits_encode (n / 10) in
      let d = U8.uint_to_t (0x30 + (n % 10)) in
      lemma_digits_encode_all_digits_helper (n / 10);
      lemma_all_digits_append_helper ds_pre [d];
      ()
    end
#pop-options


#push-options "--z3rlimit 40"
(** [lemma_acc_digits_append_helper]: accumulated digit decoding appends cleanly. *)
let rec lemma_acc_digits_append_helper (ds1 ds2: list byte) (a: int) : Lemma
  (ensures acc_digits (ds1 @ ds2) a == acc_digits ds2 (acc_digits ds1 a))
  (decreases ds1)
  = match ds1 with
    | [] -> ()
    | d :: tl -> lemma_acc_digits_append_helper tl ds2
      (if 0x30 <= U8.v d && U8.v d <= 0x39 then a * 10 + (U8.v d - 0x30) else a)
#pop-options


#push-options "--z3rlimit 80"
(** [lemma_acc_digits_encode_helper]: accumulated digit encoding appends cleanly. *)
let rec lemma_acc_digits_encode_helper (n: nat) : Lemma
  (ensures acc_digits (digits_encode n) 0 == n)
  (decreases n)
  = if n < 10 then ()
    else begin
      let n_div = n / 10 in let n_mod = n % 10 in
      let d = U8.uint_to_t (0x30 + n_mod) in
      lemma_acc_digits_encode_helper n_div;
      lemma_acc_digits_append_helper (digits_encode n_div) [d] 0;
      ()
    end
#pop-options


(** Digit shift lemma *)
let nat_add (a b: nat) : nat = a + b


(** Nat increment. *)
let nat_incr (n: nat) : nat = n + 1


(**
[lemma_digits_slice_succ]: if [s]'s block of [1 + |tl|] bytes from [i] is
[d :: tl] as a sequence, then [s]'s block of [|tl|] bytes from [i + 1] is [tl].

This is a SLICE equation, not a decoder equation — which is the whole point of
the fix: the generalized decoder walk below needs only this, never a shift of
the decoder's own result.
*)
let lemma_digits_slice_succ (d: byte) (tl: list byte) (s: byte_seq) (i: nat)
  : Lemma
    (requires
      i + nat_incr (List.Tot.length tl) <= Seq.length s /\
      Seq.slice s i (i + nat_incr (List.Tot.length tl)) == seq_of_list (d :: tl))
    (ensures
      Seq.slice s (nat_incr i) (nat_incr i + List.Tot.length tl) == seq_of_list tl)
  = FStar.Seq.Base.lemma_seq_of_list_cons d tl;
    FStar.Seq.Base.lemma_create_len 1 d;
    (* `slice s i (i + 1 + |tl|)` = `d :: tl`, so its tail from `i+1` is `tl`. *)
    cons_index_slice s i (i + nat_incr (List.Tot.length tl)) (nat_incr i);
    Seq.lemma_eq_elim
      (Seq.cons (Seq.index s i) (Seq.slice s (nat_incr i) (i + nat_incr (List.Tot.length tl))))
      (Seq.slice s i (i + nat_incr (List.Tot.length tl)));
    Seq.lemma_eq_elim
      (Seq.slice s i (i + nat_incr (List.Tot.length tl)))
      (Seq.append (Seq.create 1 d) (seq_of_list tl));
    (* `slice (d :: tl) 1 (1+|tl|)` is `tl`.  Proved pointwise rather than by
       an append-slice lemma the stdlib does not provide. *)
    Seq.lemma_eq_intro
      (Seq.slice (Seq.append (Seq.create 1 d) (seq_of_list tl)) 1 (nat_incr (List.Tot.length tl)))
      (seq_of_list tl)

(**
[lemma_digits_block_index]: the byte at offset [i] of a block equal to
[seq_of_list ds] is [ds]'s head.  Derived from the slice hypothesis by
[index_slice] plus [seq_of_list_cons] — no shift of any decoder result.
*)
#push-options "--z3rlimit 40"
let lemma_digits_block_index (ds: list byte) (s: byte_seq) (i: nat)
  : Lemma
    (requires
      Cons? ds /\
      i + List.Tot.length ds <= Seq.length s /\
      Seq.slice s i (i + List.Tot.length ds) == seq_of_list ds)
    (ensures Seq.index s i == List.Tot.hd ds)
  = let d = List.Tot.hd ds in
    FStar.Seq.Base.lemma_seq_of_list_cons d (List.Tot.tl ds);
    Seq.lemma_index_slice s i (i + List.Tot.length ds) 0;
    FStar.Seq.Base.lemma_index_app1 (Seq.create 1 d) (seq_of_list (List.Tot.tl ds)) 0;
    FStar.Seq.Base.lemma_index_create 1 d 0
#pop-options

(**
[lemma_digits_walk]: **the decoder walk, generalized over the start index.**

This is the fix for `T1.7f.1a` (`research.md` F74/F75): the decoder never leaves
its sequence — it walks ONE [s] with a growing [i].  So the induction hypothesis
speaks about the same [s], and no shift of the decoder's result across sequences
is ever needed.  The old [lemma_digits_decode_shift] is gone.

[s]'s block of [|ds|] bytes from [i] is [ds]; the decoder is called at [(k, a, i)].
The stopping condition is stated on the byte *after* the block, exactly as the
top-level version states it on [r]'s first byte.
*)
#push-options "--z3rlimit 120"
let rec lemma_digits_walk
  (f: int -> bool) (s: byte_seq) (i: nat) (ds: list byte) (k: nat) (a: int)
  : Lemma
    (requires
      Cons? ds /\
      all_digits ds /\
      f (acc_digits ds a) /\
      List.Tot.length ds <= k /\
      i + List.Tot.length ds <= Seq.length s /\
      Seq.slice s i (i + List.Tot.length ds) == seq_of_list ds /\
      (List.Tot.length ds = k \/
       i + List.Tot.length ds = Seq.length s \/
       (i + List.Tot.length ds < Seq.length s /\
        not (is_digit (Seq.index s (i + List.Tot.length ds))))))
    (ensures
      digits_to_int_decode_go f s k a i
      == Inr (acc_digits ds a, i + List.Tot.length ds))
    (decreases ds)
  = let n = List.Tot.length ds in
    match ds with
    | [d] ->
      (* one digit left: the block is exactly the byte `d` at `i`. *)
      lemma_digits_block_index ds s i;
      if k = 1 then ()
      else (
        assert (k - 1 >= 1);
        ()
      )
    | d :: tl ->
      let d_val = U8.v d - 0x30 in
      let a' = a * 10 + d_val in
      let k' : nat = dec_nat k in
      (* the digit branch: the SAME `s`, index i + 1, budget k - 1 *)
      lemma_digits_block_index ds s i;
      lemma_digits_slice_succ d tl s i;
      lemma_all_digits_cons d tl;
      lemma_acc_digits_cons d tl a;
      assert (List.Tot.length tl <= k');
      assert (f (acc_digits tl a'));
      lemma_digits_walk f s (nat_incr i) tl k' a';
      assert (digits_to_int_decode_go f s k' a' (nat_incr i)
              == Inr (acc_digits tl a', nat_incr i + List.Tot.length tl));
      assert (digits_to_int_decode_go f s k a i
              == Inr (acc_digits tl a', nat_incr i + List.Tot.length tl));
      assert (acc_digits (d :: tl) a == acc_digits tl a');
      assert (i + List.Tot.length (d :: tl) == nat_incr i + List.Tot.length tl);
      ()
#pop-options


(**
[lemma_digits_stop_elim]: eliminates the top-level stopping disjunction into
the walk's stopping condition.  Where `|r| > 0` the stop byte is `r`'s first,
which IS `s`'s byte at `|ds|`; where `|r| = 0` the premise's first disjunct must
hold, i.e. `|ds| = k`.
*)
#push-options "--z3rlimit 60"
let lemma_digits_stop_elim (ds: list byte) (r: byte_seq) (n: nat) (k: nat)
  : Lemma
    (requires
      n = List.Tot.length ds /\
      n <= k /\
      (n = k \/
       Seq.length r = 0 \/
       (Seq.length r > 0 /\ not (is_digit (Seq.index r 0)))))
    (ensures
      (let s = Seq.append (seq_of_list ds) r in
       (n <= k /\ (n = k \/ n = Seq.length s)) \/
       (n < Seq.length s /\ not (is_digit (Seq.index s n)))))
  = let s = Seq.append (seq_of_list ds) r in
    lemma_seq_of_list_length ds;
    assert (Seq.length s = n + Seq.length r);
    if Seq.length r = 0 then begin
      (* `|s| = n`, so the block ends exactly at the budget boundary; the walk
         stops there and returns the index `n`. *)
      assert (Seq.length s = n)
    end
    else begin
      assert (n < Seq.length (seq_of_list ds) + Seq.length r);
      FStar.Seq.Base.lemma_index_app2 (seq_of_list ds) r n;
      assert (Seq.index s n == Seq.index r 0)
    end
#pop-options

(** lemma_digits_process_list *)
#push-options "--z3rlimit 80"
let rec lemma_digits_process_list
  (f: int -> bool) (ds: list byte) (r: byte_seq) (k: nat) (a: int)
  : Lemma
    (requires
      Cons? ds /\
      all_digits ds /\
      f (acc_digits ds a) /\
      List.Tot.length ds <= k /\
      (List.Tot.length ds = k \/
       Seq.length r = 0 \/
       (Seq.length r > 0 /\ not (is_digit (Seq.index r 0)))))
    (ensures
      digits_to_int_decode_go f (Seq.append (seq_of_list ds) r) k a 0
      == Inr (acc_digits ds a, List.Tot.length ds))
    (decreases ds)
  = let s = Seq.append (seq_of_list ds) r in
    let n = List.Tot.length ds in
    lemma_seq_of_list_length ds;
    lemma_digits_stop_elim ds r n k;
    Seq.lemma_eq_elim (Seq.slice s 0 (0 + n)) (seq_of_list ds);
    lemma_digits_walk f s 0 ds k a
#pop-options


(** lemma_digits_decode_encode_roundtrip *)
#push-options "--z3rlimit 40"
let lemma_digits_decode_encode_roundtrip
  (f: int -> bool) (max_len: nat) (n: nat) (r: byte_seq)
  : Lemma
    (requires
      f n /\
      all_digits (digits_encode n) /\
      acc_digits (digits_encode n) 0 == n /\
      List.Tot.length (digits_encode n) <= max_len /\
      (List.Tot.length (digits_encode n) = max_len \/
       Seq.length r = 0 \/
       (Seq.length r > 0 /\ not (is_digit (Seq.index r 0)))))
    (ensures
      digits_to_int_decode_go f
        (Seq.append (seq_of_list (digits_encode n)) r)
        max_len 0 0
      == Inr (n, List.Tot.length (digits_encode n)))
  = lemma_digits_process_list f (digits_encode n) r max_len 0
#pop-options


(** word32 byte-indexing helper lemmas *)


(** lemma_word32_enc_bytes: given 4 bytes and a nested-append sequence, *)
(** proves the bytes are at the expected indices. Parametric over byte values *)
(** so it can be called from roundtrip proofs without self-reference. *)
#push-options "--z3rlimit 20"
let lemma_word32_enc_bytes (b0 b1 b2 b3: byte)


  (* Refinement is a binding convenience; callers define enc_v as the append
     expression inline. No proof obligation is imposed by this refinement. *)
  (enc_v: byte_seq{
    enc_v == Seq.append
      (Seq.append (Seq.append (Seq.create 1 b0) (Seq.create 1 b1))
                  (Seq.create 1 b2))
      (Seq.create 1 b3)})
  : Lemma
  (Seq.length enc_v == 4 /\
   Seq.index enc_v 0 == b0 /\
   Seq.index enc_v 1 == b1 /\
   Seq.index enc_v 2 == b2 /\
   Seq.index enc_v 3 == b3)
  = let s0 = Seq.create 1 b0 in
    let s1 = Seq.create 1 b1 in
    let s2 = Seq.create 1 b2 in
    let s3 = Seq.create 1 b3 in
    let s01 = Seq.append s0 s1 in
    let s012 = Seq.append s01 s2 in
    // Index 0: enc_v[0] = s012[0] = s01[0] = s0[0] = b0
    lemma_index_app1 s012 s3 0;
    lemma_index_app1 s01 s2 0;
    lemma_index_app1 s0 s1 0;
    lemma_index_create 1 b0 0;
    // Index 1: enc_v[1] = s012[1] = s01[1] = s1[0] = b1
    lemma_index_app1 s012 s3 1;
    lemma_index_app1 s01 s2 1;
    lemma_index_app2 s0 s1 1;
    lemma_index_create 1 b1 0;
    // Index 2: enc_v[2] = s012[2] = s2[0] = b2
    lemma_index_app1 s012 s3 2;
    lemma_index_app2 s01 s2 2;
    lemma_index_create 1 b2 0;
    // Index 3: enc_v[3] = s3[0] = b3
    lemma_index_app2 s012 s3 3;
    lemma_index_create 1 b3 0;
    ()
#pop-options


(** 1. token *)
#push-options "--z3rlimit 10"
let token : codec byte = {
  enc       = (fun b -> Seq.create 1 b);
  dec       = (fun s -> if Seq.length s >= 1 then Inr (Seq.index s 0, 1)
                            else Inl (mk_decode_error UnexpectedEndOfInput 0));
  wfcv      = (fun _ -> true);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    lemma_create_len 1 v;
    lemma_index_app1 (Seq.create 1 v) r 0;
    lemma_index_create 1 v 0;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s -> ());
}
#pop-options


(** Combinator 2: byte_val — a specific expected byte.

    @param b The exact byte to match.
    Encodes [b] (1 byte).  Decodes one byte; succeeds if it equals [b],
    fails with [ExpectedByte b] otherwise. *)
#push-options "--z3rlimit 10"
let byte_val (b: byte) : codec unit = {
  enc       = (fun _ -> Seq.create 1 b);
  dec       = (fun s ->
    if Seq.length s >= 1 && Seq.index s 0 = b then Inr ((), 1)
    else if Seq.length s >= 1 then Inl (mk_decode_error (ExpectedByte b) 0)
    else Inl (mk_decode_error UnexpectedEndOfInput 0));
  wfcv      = (fun _ -> true);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    lemma_create_len 1 b;
    lemma_index_app1 (Seq.create 1 b) r 0;
    lemma_index_create 1 b 0;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s -> ());
}
#pop-options


(** Combinator 3: satisfy — a byte matching a predicate.

    @param f Predicate the byte must satisfy.
    Encodes as [Seq.create 1 v].  Decoder rejects bytes failing [f]
    with [ExpectedPredicate].  The wfcv guard is [f v]. *)
#push-options "--z3rlimit 10"
let satisfy (f: byte -> Tot bool) : codec byte = {
  enc       = (fun v -> Seq.create 1 v);
  dec       = (fun s ->
    if Seq.length s >= 1 then
      let b = Seq.index s 0 in
      if f b then Inr (b, 1) else Inl (mk_decode_error ExpectedPredicate 0)
    else Inl (mk_decode_error UnexpectedEndOfInput 0));
  wfcv      = (fun v -> f v);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    // wfcv v = f v ensures enc v = Seq.create 1 v
    assert (f v);
    lemma_create_len 1 v;
    lemma_index_app1 (Seq.create 1 v) r 0;
    lemma_index_create 1 v 0;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s -> ());
}
#pop-options


(** Combinator 4: pure — a constant value (zero bytes on the wire).

    @param x The constant value.
    Encodes as empty sequence.  Decoder always returns [x] with 0 bytes
    n.  wfcv_prop requires [v == x]. *)
#push-options "--z3rlimit 10"
let pure (#a:Type) (x: a) : codec a = {
  enc       = (fun _ -> Seq.empty);
  dec       = (fun _ -> Inr (x, 0));
  wfcv      = (fun _ -> true);
  wfcv_prop = (fun v -> v == x);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    // enc v = Seq.empty, so enc v ++ r == r
    // wfcv_prop v = (v == x), so dec r = Inr(v, 0) since v == x
    append_empty_l r;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s -> ());
}
#pop-options




(** Combinator 6: bytes — a fixed byte sequence.

    @param bs The expected byte list.
    Encodes as [seq_of_list bs].  Decoder uses [bytes_decode] for
    exact byte-by-byte matching.  Fails with [ExpectedByte b] on
    mismatch at the first differing position. *)
#push-options "--z3rlimit 40"
let bytes (bs: list byte) : codec unit = {
  enc       = (fun () -> seq_of_list bs);
  dec       = (fun s -> bytes_decode bs s);
  wfcv      = (fun _ -> true);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    lemma_bytes_self_prefix_spec bs r;
    ());
  dec_err_bound = (fun s -> lemma_bytes_decode_err_pos_le_input bs s);
  dec_consumed_bound = (fun s -> lemma_bytes_decode_consumed_le_input bs s);
}
#pop-options


(** Combinator 7: uint8 — unsigned 8-bit integer.

    Encodes as a single byte.  wfcv: [0 <= v < 256].
    Decoder returns [U8.v] of the byte. *)
#push-options "--z3rlimit 15"
let uint8 : codec int = {
  enc       = (fun v -> Seq.create 1 (U8.uint_to_t (nat_of_int (v % 256))));
  dec       = (fun s ->
    if Seq.length s >= 1 then Inr (U8.v (Seq.index s 0), 1)
    else Inl (mk_decode_error UnexpectedEndOfInput 0));
  wfcv      = (fun v -> 0 <= v && v < 256);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    // wfcv v ensures 0 <= v < 256, so v%256 == v and nat_of_int v == v
    let b = U8.uint_to_t (nat_of_int (v % 256)) in
    assert (U8.v b == v);
    lemma_create_len 1 b;
    lemma_index_app1 (Seq.create 1 b) r 0;
    lemma_index_create 1 b 0;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s -> ());
}
#pop-options


(** Combinator 8: word16be — big-endian 16-bit integer.

    Encodes as 2 bytes (hi, lo).  wfcv: [0 <= v < 65536].
    Decoder: [hi*256 + lo]. *)
#push-options "--z3rlimit 20"
let word16be : codec int = {
  enc       = (fun v ->
    let n' = v % 65536 in
    Seq.append (Seq.create 1 (U8.uint_to_t (nat_of_int (n'/256))))
               (Seq.create 1 (U8.uint_to_t (nat_of_int (n'%256)))));
  dec       = (fun s ->
    if Seq.length s >= 2 then
      let hi = U8.v (Seq.index s 0) in let lo = U8.v (Seq.index s 1) in
      Inr (hi*256+lo, 2)
    else Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s)));
  wfcv      = (fun v -> 0 <= v && v < 65536);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    // wfcv: 0 <= v < 65536, so v%65536 == v
    let n' = v in
    let hi = nat_of_int (n'/256) in
    let lo = nat_of_int (n'%256) in
    assert (hi < 256);
    assert (lo < 256);
    let enc_v = Seq.append (Seq.create 1 (U8.uint_to_t hi))
                           (Seq.create 1 (U8.uint_to_t lo)) in
    let combined = enc_v `Seq.append` r in
    Seq.lemma_len_append enc_v r;
    lemma_index_app1 enc_v r 0;
    lemma_index_app1 enc_v r 1;
    lemma_index_create 1 (U8.uint_to_t hi) 0;
    lemma_index_create 1 (U8.uint_to_t lo) 0;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s -> ());
}
#pop-options


(** 9. word16le *)
#push-options "--z3rlimit 20"
let word16le : codec int = {
  enc       = (fun v ->
    let n' = v % 65536 in
    Seq.append (Seq.create 1 (U8.uint_to_t (nat_of_int (n'%256))))
               (Seq.create 1 (U8.uint_to_t (nat_of_int (n'/256)))));
  dec       = (fun s ->
    if Seq.length s >= 2 then
      let lo = U8.v (Seq.index s 0) in let hi = U8.v (Seq.index s 1) in
      Inr (lo+hi*256, 2)
    else Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s)));
  wfcv      = (fun v -> 0 <= v && v < 65536);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    let n' = v in
    let lo = nat_of_int (n'%256) in
    let hi = nat_of_int (n'/256) in
    assert (hi < 256);
    assert (lo < 256);
    let enc_v = Seq.append (Seq.create 1 (U8.uint_to_t lo))
                           (Seq.create 1 (U8.uint_to_t hi)) in
    let combined = enc_v `Seq.append` r in
    Seq.lemma_len_append enc_v r;
    lemma_index_app1 enc_v r 0;
    lemma_index_app1 enc_v r 1;
    lemma_index_create 1 (U8.uint_to_t lo) 0;
    lemma_index_create 1 (U8.uint_to_t hi) 0;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s -> ());
}
#pop-options


(** 10. word32be *)
#push-options "--z3rlimit 15"
let word32be : codec int = {
  enc       = (fun v ->
    let n' = v % 4294967296 in
    Seq.append (Seq.create 1 (U8.uint_to_t (nat_of_int (n'/16777216))))
    (Seq.append (Seq.create 1 (U8.uint_to_t (nat_of_int ((n'/65536)%256))))
    (Seq.append (Seq.create 1 (U8.uint_to_t (nat_of_int ((n'/256)%256))))
                (Seq.create 1 (U8.uint_to_t (nat_of_int (n'%256)))))));
  dec       = (fun s ->
    if Seq.length s >= 4 then
      let b0 = U8.v (Seq.index s 0) in let b1 = U8.v (Seq.index s 1) in
      let b2 = U8.v (Seq.index s 2) in let b3 = U8.v (Seq.index s 3) in
      Inr (b0*16777216 + b1*65536 + b2*256 + b3, 4)
    else Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s)));
  wfcv      = (fun v -> 0 <= v && v < 4294967296);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    // wfcv: 0 <= v < 2^32, so v%4294967296 == v
    let n' = v in
    let b0 = U8.uint_to_t (nat_of_int (n'/16777216)) in
    let b1 = U8.uint_to_t (nat_of_int ((n'/65536)%256)) in
    let b2 = U8.uint_to_t (nat_of_int ((n'/256)%256)) in
    let b3 = U8.uint_to_t (nat_of_int (n'%256)) in
    let enc_v = Seq.append
                (Seq.append (Seq.append (Seq.create 1 b0) (Seq.create 1 b1))
                            (Seq.create 1 b2))
                (Seq.create 1 b3) in
    lemma_word32_enc_bytes b0 b1 b2 b3 enc_v;
    let combined = enc_v `Seq.append` r in
    Seq.lemma_len_append enc_v r;
    lemma_index_app1 enc_v r 0;
    lemma_index_app1 enc_v r 1;
    lemma_index_app1 enc_v r 2;
    lemma_index_app1 enc_v r 3;
    // Arithmetic: n' = b0*16777216 + b1*65536 + b2*256 + b3
    lemma_div_mod n' 16777216;
    lemma_div_mod (n' / 65536) 256;
    lemma_div_mod (n' / 256) 256;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s -> ());
}
#pop-options


(** 11. word32le *)
#push-options "--z3rlimit 15"
let word32le : codec int = {
  enc       = (fun v ->
    let n' = v % 4294967296 in
    Seq.append (Seq.create 1 (U8.uint_to_t (nat_of_int (n'%256))))
    (Seq.append (Seq.create 1 (U8.uint_to_t (nat_of_int ((n'/256)%256))))
    (Seq.append (Seq.create 1 (U8.uint_to_t (nat_of_int ((n'/65536)%256))))
                (Seq.create 1 (U8.uint_to_t (nat_of_int (n'/16777216)))))));
  dec       = (fun s ->
    if Seq.length s >= 4 then
      let b0 = U8.v (Seq.index s 0) in let b1 = U8.v (Seq.index s 1) in
      let b2 = U8.v (Seq.index s 2) in let b3 = U8.v (Seq.index s 3) in
      Inr (b0 + b1*256 + b2*65536 + b3*16777216, 4)
    else Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s)));
  wfcv      = (fun v -> 0 <= v && v < 4294967296);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    let n' = v in
    let b0 = U8.uint_to_t (nat_of_int (n'%256)) in
    let b1 = U8.uint_to_t (nat_of_int ((n'/256)%256)) in
    let b2 = U8.uint_to_t (nat_of_int ((n'/65536)%256)) in
    let b3 = U8.uint_to_t (nat_of_int (n'/16777216)) in
    let enc_v = Seq.append
                (Seq.append (Seq.append (Seq.create 1 b0) (Seq.create 1 b1))
                            (Seq.create 1 b2))
                (Seq.create 1 b3) in
    lemma_word32_enc_bytes b0 b1 b2 b3 enc_v;
    let combined = enc_v `Seq.append` r in
    Seq.lemma_len_append enc_v r;
    lemma_index_app1 enc_v r 0;
    lemma_index_app1 enc_v r 1;
    lemma_index_app1 enc_v r 2;
    lemma_index_app1 enc_v r 3;
    // Arithmetic: n' = b0 + b1*256 + b2*65536 + b3*16777216
    lemma_div_mod n' 256;
    lemma_div_mod (n' / 256) 256;
    lemma_div_mod (n' / 65536) 256;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s -> ());
}
#pop-options


(** varint nbytes helper *)


(** nbytes_of_varint: single source of truth for varint encoding length. *)
(** Thresholds: 2^7, 2^14, 2^21, 2^28, 2^35. *)
(** Used by varint.enc, lemma_varint_encode_decode_roundtrip, and encode_varint. *)
(**  *)
(** For values n >= 2^35, returns 6. The varint combinator's wfcv restricts *)
(** to v < 2^35, so the 6-byte case is unreachable for valid codec values. *)
(** lemma_nbytes_of_varint_bound proves this. *)
let nbytes_of_varint (n: int) : nat =
  if n < 128 then 1
  else if n < 16384 then 2
  else if n < 2097152 then 3
  else if n < 268435456 then 4
  else if n < 34359738368 then 5
  else 6


(** lemma_nbytes_of_varint_bound: for values in varint range, nbytes <= 5. *)
(** Explicit 5-range case split — no SMT-only quantifier reasoning. *)
let lemma_nbytes_of_varint_bound (n: int) : Lemma
  (requires 0 <= n /\ n < 34359738368)
  (ensures nbytes_of_varint n <= 5)
  = if n < 128 then ()
    else if n < 16384 then ()
    else if n < 2097152 then ()
    else if n < 268435456 then ()
    else ()


(** lemma_nbytes_of_varint_correct: encoded length matches nbytes_of_varint. *)
#push-options "--z3rlimit 80"
let lemma_nbytes_of_varint_correct (n: int) : Lemma
  (requires 0 <= n /\ n < 34359738368)
  (ensures
    List.Tot.length (varint_encode_go (nbytes_of_varint n) 0 (nat_of_int n) []) == nbytes_of_varint n)
  = let nb = nbytes_of_varint n in
    let v = nat_of_int n in
    lemma_nbytes_of_varint_bound n;
    assert_norm (pow2 7 = 128);
    assert_norm (pow2 14 = 16384);
    assert_norm (pow2 21 = 2097152);
    assert_norm (pow2 28 = 268435456);
    if n < 128 then ()
    else if n < 16384 then (
      assert (varint_encode_go 2 0 v [] ==
        rev (U8.uint_to_t (v / 128) :: [U8.uint_to_t (v % 128 + 128)]));
      assert (List.Tot.length (varint_encode_go 2 0 v []) == 2)
    )
    else if n < 2097152 then (
      let n1 = v / 128 in
      assert (varint_encode_go 3 0 v [] ==
        rev [U8.uint_to_t (n1 / 128); U8.uint_to_t (n1 % 128 + 128); U8.uint_to_t (v % 128 + 128)]);
      assert (List.Tot.length (varint_encode_go 3 0 v []) == 3)
    )
    else if n < 268435456 then (
      let n1 = v / 128 in
      let n2 = n1 / 128 in
      assert (varint_encode_go 4 0 v [] ==
        rev [U8.uint_to_t (n2 / 128); U8.uint_to_t (n2 % 128 + 128);
             U8.uint_to_t (n1 % 128 + 128); U8.uint_to_t (v % 128 + 128)]);
      assert (List.Tot.length (varint_encode_go 4 0 v []) == 4)
    )
    else (
      let n1 = v / 128 in
      let n2 = n1 / 128 in
      let n3 = n2 / 128 in
      assert (varint_encode_go 5 0 v [] ==
        rev [U8.uint_to_t (n3 / 128); U8.uint_to_t (n3 % 128 + 128);
             U8.uint_to_t (n2 % 128 + 128); U8.uint_to_t (n1 % 128 + 128);
             U8.uint_to_t (v % 128 + 128)]);
      assert (List.Tot.length (varint_encode_go 5 0 v []) == 5)
    )
#pop-options


(** Combinator 12: varint — variable-length integer, unsigned LEB128 encoding.

    Encodes values in [0, 2^35) as 1-5 bytes.  wfcv: [0 <= v < 34359738368].
    Decoder uses 10-byte fuel limit (well beyond the 5-byte maximum).

    Encoding length is determined by [nbytes_of_varint] — the single source
    of truth.  Per-nbytes roundtrip lemmas ([lemma_varint_enc_dec_{1..5}byte])
    prove each length case.  Five arithmetic lemmas ([lemma_varint_{2..5}byte_arithmetic])
    provide the integer decomposition identities.

    C extraction: Pulse layer provides a U32.t-bounded encoder with
    [varint_encode_pred] byte-level specification. *)


(** NOTE: digits_to_int accumulator and varint_decode_go value parameter *)
(** use unbounded F* `int`. C extraction will need bounds checks *)
(** or fixed-width accumulators to avoid overflow. *)


(** Per-nbytes encode→decode lemmas. Each characterizes the roundtrip for *)
(** a fixed encoding length. The arithmetic identities are extracted into *)
(** standalone lemmas (lemma_varint_*byte_arithmetic) so the roundtrip lemmas *)
(** only need to connect encode/decode byte values, not re-prove the *)
(** lemma_div_mod chain each time. *)


(** Arithmetic identity: n = 128*(n/128) + n%128. *)
(** Uses direct-n ensures (no intermediate bindings) for caller compatibility. *)
let lemma_varint_2byte_arithmetic (n: nat) : Lemma
  (requires 128 <= n /\ n < 16384)
  (ensures
    n / 128 < 128 /\
    n == 128 * (n / 128) + n % 128)
  = lemma_div_mod n 128;
    assert (n / 128 < 128)


(** Arithmetic identity: n = 128^2*(n/16384) + 128*((n/128)%128) + n%128. *)
(** Uses direct-n ensures (no intermediate bindings) for caller compatibility. *)
let lemma_varint_3byte_arithmetic (n: nat) : Lemma
  (requires 16384 <= n /\ n < 2097152)
  (ensures
    n / 16384 < 128 /\
    n == 128 * 128 * (n / 16384) + 128 * ((n / 128) % 128) + n % 128)
  = lemma_div_mod n 128;
    let n1 = n / 128 in
    lemma_div_mod n1 128;
    assert (n1 / 128 < 128);
    assert (n1 / 128 == n / 16384);
    assert (n == 128 * 128 * (n / 16384) + 128 * ((n / 128) % 128) + n % 128)


(** Arithmetic identity: n = 128^3*(n/2097152) + 128^2*((n/16384)%128) + 128*((n/128)%128) + n%128. *)
(** Uses direct-n ensures (no intermediate bindings) for caller compatibility. *)
let lemma_varint_4byte_arithmetic (n: nat) : Lemma
  (requires 2097152 <= n /\ n < 268435456)
  (ensures
    n / 2097152 < 128 /\
    n == 128 * 128 * 128 * (n / 2097152) + 128 * 128 * ((n / 16384) % 128) + 128 * ((n / 128) % 128) + n % 128)
  = lemma_div_mod n 128;
    let n1 = n / 128 in
    lemma_div_mod n1 128;
    let n2 = n1 / 128 in
    lemma_div_mod n2 128;
    assert (n2 / 128 < 128);
    assert (n1 == n / 128);
    assert (n2 == n / 16384);
    assert (n2 / 128 == n / 2097152);
    assert (n == 128 * 128 * 128 * (n / 2097152) + 128 * 128 * ((n / 16384) % 128) + 128 * ((n / 128) % 128) + n % 128)


(** Arithmetic identity: n = 128^4*(n/268435456) + 128^3*((n/2097152)%128) + 128^2*((n/16384)%128) + 128*((n/128)%128) + n%128. *)
(** Expressed directly in terms of n (no intermediate bindings) so callers *)
(** are not forced to replicate the n1..n4 naming scheme. *)
#push-options "--z3rlimit 40"
let lemma_varint_5byte_arithmetic (n: nat) : Lemma
  (requires 268435456 <= n /\ n < 34359738368)
  (ensures
    n / 268435456 < 128 /\
    n == 128 * 128 * 128 * 128 * (n / 268435456) + 128 * 128 * 128 * ((n / 2097152) % 128) + 128 * 128 * ((n / 16384) % 128) + 128 * ((n / 128) % 128) + n % 128)
  = lemma_div_mod n 128;
    let n1 = n / 128 in
    lemma_div_mod n1 128;
    let n2 = n1 / 128 in
    lemma_div_mod n2 128;
    let n3 = n2 / 128 in
    lemma_div_mod n3 128;
    let n4 = n3 / 128 in
    assert (n1 == n / 128);
    assert (n2 == n / 16384);
    assert (n3 == n / 2097152);
    assert (n4 == n / 268435456);
    assert (n4 < 128);
    assert (n == 128 * 128 * 128 * 128 * n4 + 128 * 128 * 128 * (n3 % 128) + 128 * 128 * (n2 % 128) + 128 * (n1 % 128) + n % 128)
#pop-options


#push-options "--z3rlimit 10"
(** [lemma_varint_enc_dec_1byte]: a 1-byte varint (n < 128) encodes and decodes back. *)
let lemma_varint_enc_dec_1byte (n: nat) (r: byte_seq) : Lemma
  (requires n < 128)
  (ensures (
    let enc_list = varint_encode_go 1 0 n [] in
    varint_decode_go (seq_of_list enc_list `Seq.append` r) 10 0 0 0
    == Inr (n, 1)))
  = lemma_nbytes_of_varint_correct n;
    assert (U8.v (U8.uint_to_t n) == n)
#pop-options


#push-options "--z3rlimit 20"
(** [lemma_varint_enc_dec_2byte]: a 2-byte varint (128 ≤ n < 16384) roundtrips. *)
let lemma_varint_enc_dec_2byte (n: nat) (r: byte_seq) : Lemma
  (requires 128 <= n /\ n < 16384)
  (ensures (
    let enc_list = varint_encode_go 2 0 n [] in
    varint_decode_go (seq_of_list enc_list `Seq.append` r) 10 0 0 0
    == Inr (n, 2)))
  = lemma_nbytes_of_varint_correct n;
    lemma_varint_2byte_arithmetic n;
    let enc_list = varint_encode_go 2 0 n [] in
    let enc_seq = seq_of_list enc_list `Seq.append` r in
    let b0 = Seq.index enc_seq 0 in
    let b1 = Seq.index enc_seq 1 in
    assert (U8.v b0 == n % 128 + 128);
    assert (U8.v b1 == n / 128);
    assert (U8.v b0 >= 128);
    assert (U8.v b0 % 128 == n % 128);
    assert (U8.v b1 < 128);
    assert (n % 128 + (n / 128) * 128 == n)
#pop-options


#push-options "--z3rlimit 20"
(** [lemma_varint_enc_dec_3byte]: a 3-byte varint (16384 ≤ n < 2097152) roundtrips. *)
let lemma_varint_enc_dec_3byte (n: nat) (r: byte_seq) : Lemma
  (requires 16384 <= n /\ n < 2097152)
  (ensures (
    let enc_list = varint_encode_go 3 0 n [] in
    varint_decode_go (seq_of_list enc_list `Seq.append` r) 10 0 0 0
    == Inr (n, 3)))
  = lemma_nbytes_of_varint_correct n;
    lemma_varint_3byte_arithmetic n;
    let n1 = n / 128 in
    let enc_list = varint_encode_go 3 0 n [] in
    let enc_seq = seq_of_list enc_list `Seq.append` r in
    let b0 = Seq.index enc_seq 0 in
    let b1 = Seq.index enc_seq 1 in
    let b2 = Seq.index enc_seq 2 in
    assert (U8.v b0 == n % 128 + 128);
    assert (U8.v b1 == n1 % 128 + 128);
    assert (U8.v b2 == n1 / 128);
    assert (U8.v b0 % 128 == n % 128);
    assert (U8.v b1 % 128 == n1 % 128);
    assert (U8.v b2 < 128)
#pop-options


#push-options "--z3rlimit 20"
(** [lemma_varint_enc_dec_4byte]: a 4-byte varint (2097152 ≤ n < 268435456) roundtrips. *)
let lemma_varint_enc_dec_4byte (n: nat) (r: byte_seq) : Lemma
  (requires 2097152 <= n /\ n < 268435456)
  (ensures (
    let enc_list = varint_encode_go 4 0 n [] in
    varint_decode_go (seq_of_list enc_list `Seq.append` r) 10 0 0 0
    == Inr (n, 4)))
  = lemma_nbytes_of_varint_correct n;
    lemma_varint_4byte_arithmetic n;
    let n1 = n / 128 in
    let n2 = n1 / 128 in
    assert (n1 == n / 128);
    assert (n2 == n / 16384);
    assert (n2 % 128 == (n / 16384) % 128);
    assert (n2 / 128 == n / 2097152);
    let enc_list = varint_encode_go 4 0 n [] in
    let enc_seq = seq_of_list enc_list `Seq.append` r in
    let b0 = Seq.index enc_seq 0 in
    let b1 = Seq.index enc_seq 1 in
    let b2 = Seq.index enc_seq 2 in
    let b3 = Seq.index enc_seq 3 in
    assert (U8.v b0 == n % 128 + 128);
    assert (U8.v b1 == n1 % 128 + 128);
    assert (U8.v b2 == n2 % 128 + 128);
    assert (U8.v b3 == n2 / 128);
    assert (U8.v b0 % 128 == n % 128);
    assert (U8.v b1 % 128 == n1 % 128);
    assert (U8.v b2 % 128 == n2 % 128);
    assert (U8.v b3 < 128)
#pop-options


#push-options "--z3rlimit 80"
(** [lemma_varint_enc_dec_5byte]: a 5-byte varint (n ≥ 268435456) roundtrips. *)
let lemma_varint_enc_dec_5byte (n: nat) (r: byte_seq) : Lemma
  (requires 268435456 <= n /\ n < 34359738368)
  (ensures (
    let enc_list = varint_encode_go 5 0 n [] in
    varint_decode_go (seq_of_list enc_list `Seq.append` r) 10 0 0 0
    == Inr (n, 5)))
  = lemma_nbytes_of_varint_correct n;
    lemma_varint_5byte_arithmetic n;
    assert_norm (pow2 7 == 128);
    assert_norm (pow2 14 == 16384);
    assert_norm (pow2 21 == 2097152);
    assert_norm (pow2 28 == 268435456);
    let enc_list = varint_encode_go 5 0 n [] in
    let enc_seq = seq_of_list enc_list `Seq.append` r in
    let b0 = Seq.index enc_seq 0 in
    let b1 = Seq.index enc_seq 1 in
    let b2 = Seq.index enc_seq 2 in
    let b3 = Seq.index enc_seq 3 in
    let b4 = Seq.index enc_seq 4 in
    // encode bytes: b0..b3 continuation (hi bit set), b4 terminal
    assert (U8.v b0 == n % 128 + 128);
    assert (U8.v b0 >= 128);
    assert (U8.v b1 == (n / 128) % 128 + 128);
    assert (U8.v b1 >= 128);
    assert (U8.v b2 == (n / 16384) % 128 + 128);
    assert (U8.v b2 >= 128);
    assert (U8.v b3 == (n / 2097152) % 128 + 128);
    assert (U8.v b3 >= 128);
    assert (U8.v b4 == n / 268435456);
    assert (U8.v b4 < 128);
    // decode trace: strip hi bits; lemma_varint_5byte_arithmetic proves
    // n decomposes to 128^4*b4 + 128^3*(b3%128) + ... + (b0%128).
    // All terms use direct-n arithmetic (no intermediate n1..n4), so no
    // bridging assert is needed.
    assert (U8.v b0 % 128 == n % 128);
    assert (U8.v b1 % 128 == (n / 128) % 128);
    assert (U8.v b2 % 128 == (n / 16384) % 128);
    assert (U8.v b3 % 128 == (n / 2097152) % 128);
    ()
#pop-options


(** Structural lemma: varint encode → decode roundtrip on [0, 2^35). *)
(** Proved by explicit 5-range case analysis, each calling a per-nbytes lemma *)
(** that uses lemma_div_mod for the arithmetic identity. *)
#push-options "--z3rlimit 40"
let lemma_varint_encode_decode_roundtrip (v: int) (r: byte_seq) : Lemma
  (requires 0 <= v /\ v < 34359738368)
  (ensures
    varint_decode_go
      (Seq.append (seq_of_list (varint_encode_go
        (nat_of_int (nbytes_of_varint v)) 0 (nat_of_int v) [])) r) 10 0 0 0
    == Inr (v, List.Tot.length (varint_encode_go
        (nat_of_int (nbytes_of_varint v)) 0 (nat_of_int v) [])))
  =
  assert_norm (pow2 0 = 1);
  assert_norm (pow2 7 = 128);
  assert_norm (pow2 14 = 16384);
  assert_norm (pow2 21 = 2097152);
  assert_norm (pow2 28 = 268435456);
  let n = nat_of_int v in
  lemma_nbytes_of_varint_correct v;
  if v < 128 then begin
    assert (v < 128);
    lemma_varint_enc_dec_1byte n r
  end else if v < 16384 then begin
    assert (128 <= v && v < 16384);
    lemma_varint_enc_dec_2byte n r
  end else if v < 2097152 then begin
    assert (16384 <= v && v < 2097152);
    lemma_varint_enc_dec_3byte n r
  end else if v < 268435456 then begin
    assert (2097152 <= v && v < 268435456);
    lemma_varint_enc_dec_4byte n r
  end else begin
    assert (268435456 <= v && v < 34359738368);
    lemma_varint_enc_dec_5byte n r
  end
#pop-options


#push-options "--z3rlimit 50"
(** [varint] — variable-length integer codec (LEB128-style, 1–5 bytes).

    wfcv range is [0, 2^35).  The Pulse bridge ([Data.Codec.Pulse]) restricts
    to U32 ([0, 2^32)`, i.e. at most 5 bytes); the headroom ([2^32, 2^35))
    ensures every valid U32 fits comfortably in a 5-byte varint. *)
let varint : codec int = {
  enc       = (fun v ->
    let n = v in
    seq_of_list (varint_encode_go (nat_of_int (nbytes_of_varint n)) 0 (nat_of_int n) []));
  dec       = (fun s -> varint_decode_go s 10 0 0 0);


  (* wfcv range: [0, 2^35).  Pulse bridge (Data.Codec.Pulse) uses U32.t values
     limited to [0, 2^32).  Pure values in [2^32, 2^35) are valid per this
     codec but have no Pulse encode/decode path.  This is intentional for
     typical protocols which only need 32-bit values over the wire; the headroom
     ensures all valid U32 values fit comfortably in a 5-byte varint. *)
  wfcv      = (fun v -> 0 <= v && v < 34359738368);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ _ -> True);
  roundtrip = (fun v r ->
    lemma_varint_encode_decode_roundtrip v r;
    ());
  dec_err_bound = (fun s ->
    match varint_decode_go s 10 0 0 0 with
    | Inl err -> lemma_varint_decode_inl_len_bound s 10 0 0 0 err
    | _ -> ());
  dec_consumed_bound = (fun s ->
    lemma_varint_decode_consumed_le_len s 10 0 0 0);
}
#pop-options


(** Combinator 13: digits_to_int — parse a digit string to integer.

    @param n Maximum number of digits to read.
    @param f Validation predicate on the parsed integer.
    Encodes as [seq_of_list (digits_encode (nat_of_int v))].
    wfcv: [pred v] and encoding length ≤ [n].
    rest_cond: suffix does not start with a digit.
    Fails with [ExpectedPredicate] if input doesn't start with a digit. *)
#push-options "--z3rlimit 80"
let digits_to_int (max_len: pos) (f: int -> bool) : codec int = {
  enc       = (fun v -> seq_of_list (digits_encode (nat_of_int v)));
  dec       = (fun s -> digits_to_int_decode max_len f s);
  wfcv      = (fun v ->
    f v && v >= 0 &&
    List.Tot.length (digits_encode (nat_of_int v)) <= max_len);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun v r ->
    let n_val = nat_of_int v in
    List.Tot.length (digits_encode n_val) = max_len \/
    Seq.length r = 0 \/
    (Seq.length r > 0 /\ not (is_digit (Seq.index r 0))));
  roundtrip = (fun v r ->
    let n_val = nat_of_int v in
    lemma_acc_digits_encode_helper n_val;
    lemma_digits_encode_all_digits_helper n_val;
    lemma_digits_decode_encode_roundtrip f max_len n_val r;
    ());
  dec_err_bound = (fun s ->
    lemma_digits_decode_go_len_bound f s max_len 0 0);


  (* dec_consumed_bound: Inr-only lemma suffices since ensures clause only
     constrains the Inr case. For a unified Inr+Inl lemma, see
     lemma_digits_decode_go_len_bound (used in dec_err_bound above).
     The split is deliberate — each field calls the narrowest sufficient lemma. *)
  dec_consumed_bound = (fun s ->
    match digits_to_int_decode max_len f s with
    | Inr (v, n) ->
        lemma_digits_decode_inr_len_bound f s max_len 0 0 v n
    | _ -> ());
}
#pop-options


(** Lemma: [digits_to_int max_len f].wfcv v expands to the conjunction.
    Definitional within this module. *)
let lemma_digits_to_int_wfcv_eq (max_len: pos) (f: int -> bool) (v: int) : Lemma
  ((digits_to_int max_len f).wfcv v ==
   (f v && v >= 0 &&
    List.Tot.length (digits_encode (nat_of_int v)) <= max_len))
  = ()


(** Lemma: [digits_to_int max_len f].rest_cond v r expands to the three-disjunct
    suffix condition.  First disjunct uses [max_len] (the digit-count parameter),
    not the value — fixed from shadowing bug in earlier versions (fstar-proofs §17).
    Definitional within this module. *)
let lemma_digits_to_int_rest_cond_eq (max_len: pos) (f: int -> bool) (v: int) (r: byte_seq) : Lemma
  ((digits_to_int max_len f).rest_cond v r ==
   (let n_val = nat_of_int v in
    List.Tot.length (digits_encode n_val) = max_len \/
    Seq.length r = 0 \/
    (Seq.length r > 0 /\ not (is_digit (Seq.index r 0)))))
  = ()


(** Combinator 14: custom — user-supplied codec with caller-provided proofs.

    @param d Decoder function.
    @param e Encoder function.
    @param wfcv_custom Well-formed-value guard.
    @param wfcv_prop_custom Well-formed-value proposition.
    @param rest_cond_custom Suffix condition.
    @param roundtrip_custom Roundtrip lemma.
    @param dec_err_bound_custom Error position bound lemma.
    @param dec_consumed_bound_custom Consumed bytes bound lemma.

    Zero admits.  The caller must supply all 6 proof functions.
    This is the verified extension point — no escape hatch.
    The decoder takes [byte_seq] (not [list byte]) to avoid
    [seq_to_list] overhead. *)
#push-options "--z3rlimit 20"
let custom (#a:Type)
  (d: byte_seq -> Tot (decode_result a))
  (e: a -> Tot byte_seq)
  (wfcv_custom: a -> Tot bool)
  (wfcv_prop_custom: a -> Tot prop)
  (rest_cond_custom: a -> byte_seq -> Tot prop)
  (roundtrip_custom: (v: a) -> (r: byte_seq) -> Lemma
    (requires wfcv_custom v /\ wfcv_prop_custom v /\ rest_cond_custom v r)
    (ensures d (e v `Seq.append` r) == Inr (v, Seq.length (e v))))
  (dec_err_bound_custom: (s: byte_seq) -> Lemma
    (ensures (match d s with
              | Inl err -> err.err_pos <= Seq.length s
              | _ -> True)))
  (dec_consumed_bound_custom: (s: byte_seq) -> Lemma
    (ensures (match d s with
              | Inr (_, n) -> n <= Seq.length s
              | _ -> True)))
  : codec a = {
  enc       = e;
  dec       = d;
  wfcv      = wfcv_custom;
  wfcv_prop = wfcv_prop_custom;
  rest_cond = rest_cond_custom;
  roundtrip = (fun v r ->
    assert (wfcv_custom v);
    assert (wfcv_prop_custom v);
    assert (rest_cond_custom v r);
    roundtrip_custom v r;
    ());
  dec_err_bound = (fun s -> dec_err_bound_custom s);
  dec_consumed_bound = (fun s -> dec_consumed_bound_custom s);
}
#pop-options


(** 15. product *)


(** Product decoder error position bound proof. *)
(** Bridges c1.dec_err_bound and c2.dec_err_bound across the slice offset. *)
(** c1.dec_consumed_bound proves that n1 <= Seq.length s when c1.dec *)
(** succeeds, so the "n1 > Seq.length s" branch is unreachable. *)
#push-options "--z3rlimit 40"
let lemma_product_dec_err_bound (#a #b:Type) (c1: codec a) (c2: codec b) (s: byte_seq) : Lemma
  (ensures (match c1.dec s with
            | Inl err -> err.err_pos <= Seq.length s
            | Inr (_, n1) ->
                if n1 <= Seq.length s then
                (match c2.dec (Seq.slice s n1 (Seq.length s)) with
                | Inl err -> err.err_pos + n1 <= Seq.length s
                | _ -> True)
                else True))
  = c1.dec_err_bound s;
    c1.dec_consumed_bound s;
    match c1.dec s with
    | Inl _ -> ()
    | Inr (_, n1) ->
        assert (n1 <= Seq.length s);
        c2.dec_err_bound (Seq.slice s n1 (Seq.length s))
#pop-options


(** Product decoder n count bound proof. *)
(** Bridges c1.dec_consumed_bound and c2.dec_consumed_bound across the slice. *)
(** c1.dec_consumed_bound proves that n1 <= Seq.length s when c1.dec *)
(** succeeds, so the "n1 > Seq.length s" branch is unreachable. *)
#push-options "--z3rlimit 40"
let lemma_product_dec_consumed_bound (#a #b:Type) (c1: codec a) (c2: codec b) (s: byte_seq) : Lemma
  (ensures (match c1.dec s with
            | Inl _ -> True
            | Inr (_, n1) ->
                if n1 <= Seq.length s then
                (match c2.dec (Seq.slice s n1 (Seq.length s)) with
                | Inr (_, n2) -> n1 + n2 <= Seq.length s
                | _ -> True)
                else True))
  = c1.dec_consumed_bound s;
    match c1.dec s with
    | Inl _ -> ()
    | Inr (_, n1) ->
        assert (n1 <= Seq.length s);
        c2.dec_consumed_bound (Seq.slice s n1 (Seq.length s))
#pop-options


(** Combinator 15: product — sequential pair.

    @param c1 First codec, decoding ['a] from the prefix.
    @param c2 Second codec, decoding ['b] from the remaining suffix.
    Encodes [(v1, v2)] as [c1.enc v1 ++ c2.enc v2].
    Decodes c1 then c2 on the suffix; errors from c2 have positions
    shifted by the bytes c1 n.
    wfcv: [c1.wfcv v1 && c2.wfcv v2].
    rest_cond: chains both sub-conditions inductively.
    Called [product] because it forms a monoidal product (not a tuple
    constructor — the F* tuple type is written [a & b]). *)
#push-options "--z3rlimit 80"
let product (#a #b:Type) (c1: codec a) (c2: codec b) : codec (a & b) = {
  enc       = (fun (v1, v2) -> Seq.append (c1.enc v1) (c2.enc v2));
  dec       = (fun s ->
    match c1.dec s with
    | Inl err -> Inl err
    | Inr (v1, n1) ->
      if n1 > Seq.length s
      then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
      else match c2.dec (Seq.slice s n1 (Seq.length s)) with
      | Inl err -> Inl ({err with err_pos = err.err_pos + n1})
      | Inr (v2, n2) -> Inr ((v1, v2), n1 + n2));
  wfcv      = (fun (v1, v2) -> c1.wfcv v1 && c2.wfcv v2);
  wfcv_prop = (fun (v1, v2) -> c1.wfcv_prop v1 /\ c2.wfcv_prop v2);


  (* rest_cond chains inductively: c1's suffix includes c2's encoding,
     so both sub-conditions hold for the nested structure.  This is
     structurally correct for arbitrary product nesting — each level
     adds its element's encoding to the prefix of remaining r. *)
  rest_cond = (fun (v1, v2) r ->
    c1.rest_cond v1 (c2.enc v2 `Seq.append` r) /\ c2.rest_cond v2 r);
  roundtrip = (fun (v1, v2) r ->
    assert (c1.wfcv v1);
    assert (c2.wfcv v2);
    assert (c1.wfcv_prop v1);
    assert (c2.wfcv_prop v2);
    let enc1 = c1.enc v1 in
    let enc2 = c2.enc v2 in
    assert (c1.rest_cond v1 (enc2 `Seq.append` r));
    assert (c2.rest_cond v2 r);
    c1.roundtrip v1 (enc2 `Seq.append` r);
    Seq.append_assoc enc1 enc2 r;
    lemma_slice_after_prefix enc1 (enc2 `Seq.append` r);
    c2.roundtrip v2 r;
    ());
  dec_err_bound = (fun s -> lemma_product_dec_err_bound c1 c2 s);
  dec_consumed_bound = (fun s -> lemma_product_dec_consumed_bound c1 c2 s);
}
#pop-options


(** 16. sum *)
#push-options "--z3rlimit 40"
(** cons-append interchange: (x :: s1) ++ s2 == x :: (s1 ++ s2) *)
let lemma_seq_cons_append (#a:Type) (x: a) (s1 s2: Seq.seq a) : Lemma
  (ensures Seq.cons x s1 `Seq.append` s2 == Seq.cons x (s1 `Seq.append` s2))
  [SMTPat (Seq.cons x s1 `Seq.append` s2)]
  = Seq.lemma_eq_intro (Seq.cons x s1 `Seq.append` s2) (Seq.cons x (s1 `Seq.append` s2))
#pop-options


(** Sum decoder error position bound proof. *)
(** Bridges c1.dec_err_bound and c2.dec_err_bound across the +1 tag offset. *)
(** Written against the inline decoder logic (not (sum c1 c2).dec) *)
(** to avoid forward-reference issues. *)
(** When s is empty: proves 0 <= Seq.length s (trivially true from nat). *)
#push-options "--z3rlimit 20"
let lemma_sum_dec_err_bound (#a #b:Type) (c1: codec a) (c2: codec b) (s: byte_seq) : Lemma
  (ensures (if Seq.length s < 1 then 0 <= Seq.length s
            else let tag = Seq.index s 0 in
              let r = Seq.slice s 1 (Seq.length s) in
              if tag = 0x00uy then
                (match c1.dec r with
                 | Inl err -> err.err_pos + 1 <= Seq.length s
                 | _ -> True)
              else if tag = 0x01uy then
                (match c2.dec r with
                 | Inl err -> err.err_pos + 1 <= Seq.length s
                 | _ -> True)
              else True))
  = if Seq.length s < 1 then ()
    else begin
      let r = Seq.slice s 1 (Seq.length s) in
      let tag = Seq.index s 0 in
      if tag = 0x00uy then c1.dec_err_bound r
      else if tag = 0x01uy then c2.dec_err_bound r
      else ()
    end
#pop-options


(** Sum decoder n count bound proof. *)
(** Bridges c1.dec_consumed_bound and c2.dec_consumed_bound across the +1 tag offset. *)
#push-options "--z3rlimit 20"
let lemma_sum_dec_consumed_bound (#a #b:Type) (c1: codec a) (c2: codec b) (s: byte_seq) : Lemma
  (ensures (if Seq.length s < 1 then True
            else let tag = Seq.index s 0 in
              let r = Seq.slice s 1 (Seq.length s) in
              if tag = 0x00uy then
                (match c1.dec r with
                 | Inr (_, n1) -> 1 + n1 <= Seq.length s
                 | _ -> True)
              else if tag = 0x01uy then
                (match c2.dec r with
                 | Inr (_, n2) -> 1 + n2 <= Seq.length s
                 | _ -> True)
              else True))
  = if Seq.length s < 1 then ()
    else begin
      let r = Seq.slice s 1 (Seq.length s) in
      let tag = Seq.index s 0 in
      if tag = 0x00uy then c1.dec_consumed_bound r
      else if tag = 0x01uy then c2.dec_consumed_bound r
      else ()
    end
#pop-options


(** Combinator 16: sum — tagged union.

    @param c1 Codec for the [Inl] (left) branch.
    @param c2 Codec for the [Inr] (right) branch.
    Encodes [Inl v1] as tag byte [0x00] followed by [c1.enc v1].
    Encodes [Inr v2] as tag byte [0x01] followed by [c2.enc v2].
    Decoder reads the first byte as a discriminator:
    [0x00] → delegate to c1, [0x01] → delegate to c2,
    anything else → [ExpectedSumTag].
    Error positions from sub-decoders are shifted by +1 (the tag byte). *)
#push-options "--z3rlimit 80"
let sum (#a #b:Type) (c1: codec a) (c2: codec b) : codec (either a b) =
  let sum_enc (v: either a b) : Tot byte_seq =
    match v with
    | Inl v1 -> Seq.cons 0x00uy (c1.enc v1)
    | Inr v2 -> Seq.cons 0x01uy (c2.enc v2)
  in
  let sum_dec (s: byte_seq) : Tot (decode_result (either a b)) =
    if Seq.length s < 1
    then Inl (mk_decode_error UnexpectedEndOfInput 0)
    else let tag = Seq.index s 0 in
      let r = Seq.slice s 1 (Seq.length s) in
      if tag = 0x00uy then
        match c1.dec r with
        | Inr (v1, n1) -> Inr (Inl v1, 1 + n1)
        | Inl err -> Inl ({err with err_pos = err.err_pos + 1})
      else if tag = 0x01uy then
        match c2.dec r with
        | Inr (v2, n2) -> Inr (Inr v2, 1 + n2)
        | Inl err -> Inl ({err with err_pos = err.err_pos + 1})
      else Inl (mk_decode_error ExpectedSumTag 0)
  in
  let sum_wfcv (v: either a b) : Tot bool =
    match v with
    | Inl v1 -> c1.wfcv v1
    | Inr v2 -> c2.wfcv v2
  in
  let sum_wfcv_prop (v: either a b) : Tot prop =
    match v with
    | Inl v1 -> c1.wfcv_prop v1
    | Inr v2 -> c2.wfcv_prop v2
  in
  let sum_rest_cond (v: either a b) (r: byte_seq) : Tot prop =
    match v with
    | Inl v1 -> c1.rest_cond v1 r
    | Inr v2 -> c2.rest_cond v2 r
  in
  {
    enc       = sum_enc;
    dec       = sum_dec;
    wfcv      = sum_wfcv;
    wfcv_prop = sum_wfcv_prop;
    rest_cond = sum_rest_cond;
    roundtrip = (fun v r -> match v with
      | Inl v1 ->
        assert (c1.wfcv v1);
        assert (c1.wfcv_prop v1);
        assert (c1.rest_cond v1 r);
        let enc1 = c1.enc v1 in
        lemma_seq_cons_append 0x00uy enc1 r;
        c1.roundtrip v1 r;
        lemma_slice_cons_spec 0x00uy (enc1 `Seq.append` r);
        ()
      | Inr v2 ->
        assert (c2.wfcv v2);
        assert (c2.wfcv_prop v2);
        assert (c2.rest_cond v2 r);
        let enc2 = c2.enc v2 in
        lemma_seq_cons_append 0x01uy enc2 r;
        c2.roundtrip v2 r;
        lemma_slice_cons_spec 0x01uy (enc2 `Seq.append` r);
        ());
    dec_err_bound = (fun s -> lemma_sum_dec_err_bound c1 c2 s);
    dec_consumed_bound = (fun s -> lemma_sum_dec_consumed_bound c1 c2 s);
  }
#pop-options


(** Combinator 17: map_ — value transformation.

    @param f Maps decoded ['a] to optional ['b].  [None] → [ExpectedPredicate].
    @param g Maps ['b] to optional ['a] for encoding.
    @param c The underlying codec.
    Encoder applies [g]; if [None], produces [Seq.empty].
    Decoder uses [c.dec], then applies [f] to the result.
    wfcv: [g v == Some a_val] and [f a_val == Some v] and [c.wfcv a_val].
    Used to build [choice], [then_drop], [drop_then], [between], [optional]. *)
#push-options "--z3rlimit 80"
let map_ (#a #b:Type) (f: a -> Tot (option b)) (g: b -> Tot (option a))
  (c: codec a) : codec b = {
  enc       = (fun v -> match g v with
    | None -> Seq.empty
    | Some a_val -> c.enc a_val);
  dec       = (fun s ->
    match c.dec s with
    | Inl err -> Inl err
    | Inr (a_val, n) -> match f a_val with
      | None -> Inl (mk_decode_error ExpectedPredicate 0)
      | Some v -> Inr (v, n));
  wfcv      = (fun v -> match g v with
    | None -> false
    | Some a_val -> Some? (f a_val) && c.wfcv a_val);
  wfcv_prop = (fun v -> match g v with
    | None -> False
    | Some a_val -> f a_val == Some v /\ c.wfcv_prop a_val);
  rest_cond = (fun v r -> match g v with
    | None -> False
    | Some a_val -> c.rest_cond a_val r);
  roundtrip = (fun v r ->
    match g v with
    | None -> (* unreachable: wfcv v ensures Some? (g v) *)
      ()
    | Some a_val ->
      assert (c.wfcv a_val);
      assert (c.wfcv_prop a_val);
      assert (c.rest_cond a_val r);
      c.roundtrip a_val r;
      ());
  dec_err_bound = (fun s -> c.dec_err_bound s);
  dec_consumed_bound = (fun s -> c.dec_consumed_bound s);
}
#pop-options


(** 18. count *)
let rec count_enc_list (#a:Type) (c: codec a) (vs: list a) : Tot byte_seq (decreases vs) =
  match vs with
  | [] -> Seq.empty
  | v :: tl -> Seq.append (c.enc v) (count_enc_list c tl)


(** Decode a fixed number of elements from a byte sequence. *)
let rec count_dec_list (#a:Type) (c: codec a) (m: nat) (s: byte_seq) : Tot (decode_result (list a)) (decreases m) =
  if m = 0 then Inr ([], 0)
  else match c.dec s with
  | Inl err -> Inl err
  | Inr (v, n1) ->


    (* n1 > Seq.length s is unreachable for well-formed decoders;
       if triggered, emit error at the sub-decoder's reported position clamped to input length. *)
    if n1 > Seq.length s
    then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
    else match count_dec_list c (m - 1) (Seq.slice s n1 (Seq.length s)) with
    | Inl err -> Inl ({err with err_pos = err.err_pos + n1})
    | Inr (tl, n2) -> Inr (v :: tl, n1 + n2)


(** Check wfcv for every element in a list. *)
let rec count_wfcv_list (#a:Type) (c: codec a) (vs: list a) : Tot bool (decreases vs) =
  match vs with | [] -> true | v :: tl -> c.wfcv v && count_wfcv_list c tl


(** Conjunction of wfcv_prop for every element. *)
let rec count_wfcv_prop_list (#a:Type) (c: codec a) (vs: list a) : Tot prop (decreases vs) =
  match vs with | [] -> True | v :: tl -> c.wfcv_prop v /\ count_wfcv_prop_list c tl


(** Chain rest_cond across list elements. *)
let rec count_rest_cond_list (#a:Type) (c: codec a) (vs: list a) (r: byte_seq) : Tot prop (decreases vs) =
  match vs with
  | [] -> True
  | v :: tl -> c.rest_cond v (count_enc_list c tl `Seq.append` r) /\ count_rest_cond_list c tl r


(** Lemma: count encode then decode roundtrip. *)
let rec count_roundtrip_list (#a:Type) (c: codec a) (m: nat) (vs: list a) (r: byte_seq) : Lemma
  (requires
    List.Tot.length vs = m /\
    count_wfcv_list c vs /\
    count_wfcv_prop_list c vs /\
    count_rest_cond_list c vs r)
  (ensures
    count_dec_list c m (count_enc_list c vs `Seq.append` r)
    == Inr (vs, Seq.length (count_enc_list c vs)))
  (decreases vs)
= match vs with
  | [] -> ()
  | v :: tl ->
    let enc_tl = count_enc_list c tl in
    c.roundtrip v (enc_tl `Seq.append` r);
    Seq.append_assoc (c.enc v) enc_tl r;
    lemma_slice_after_prefix (c.enc v) (enc_tl `Seq.append` r);
    count_roundtrip_list c (m - 1) tl r;
    ()


(** count_dec_list error position bound: when it returns Inl, err_pos <= |s| *)
#push-options "--z3rlimit 80"
let rec count_dec_list_err_bound (#a:Type) (c: codec a) (m: nat) (s: byte_seq) : Lemma
  (ensures (match count_dec_list c m s with
            | Inl err -> err.err_pos <= Seq.length s
            | _ -> True))
  (decreases m)
= if m = 0 then ()
  else begin
    c.dec_err_bound s;
    match c.dec s with
    | Inl _ -> ()
    | Inr (_, n1) ->
        if n1 <= Seq.length s then begin
          c.dec_consumed_bound s;
          count_dec_list_err_bound c (m - 1) (Seq.slice s n1 (Seq.length s));
          match count_dec_list c (m - 1) (Seq.slice s n1 (Seq.length s)) with
          | Inl err -> ()
          | _ -> ()
        end else ()
  end
#pop-options


(** count_dec_list n bound: when it returns Inr, n <= |s| *)
#push-options "--z3rlimit 80"
let rec count_dec_list_consumed_bound (#a:Type) (c: codec a) (m: nat) (s: byte_seq) : Lemma
  (ensures (match count_dec_list c m s with
            | Inr (_, n) -> n <= Seq.length s
            | _ -> True))
  (decreases m)
= if m = 0 then ()
  else begin
    c.dec_consumed_bound s;
    match c.dec s with
    | Inl _ -> ()
    | Inr (_, n1) ->
        if n1 <= Seq.length s then begin
          count_dec_list_consumed_bound c (m - 1) (Seq.slice s n1 (Seq.length s));
          match count_dec_list c (m - 1) (Seq.slice s n1 (Seq.length s)) with
          | Inr (_, n2) -> ()
          | _ -> ()
        end else ()
  end
#pop-options


(** Combinator 18: count — fixed-count repetition.

    @param n Exact number of elements to encode/decode.
    @param c Element codec.
    Encodes [n] elements sequentially.  Decoder reads exactly [n]
    elements; fails if any sub-decoder fails.  wfcv: list length = [n]
    and all elements satisfy [c.wfcv]. *)
#push-options "--z3rlimit 80"
let count (#a:Type) (n: nat) (c: codec a) : codec (list a) = {
  enc       = (fun vs -> count_enc_list c vs);
  dec       = (fun s -> count_dec_list c n s);
  wfcv      = (fun vs -> List.Tot.length vs = n && count_wfcv_list c vs);
  wfcv_prop = (fun vs -> List.Tot.length vs = n /\ count_wfcv_prop_list c vs);
  rest_cond = (fun vs r -> count_rest_cond_list c vs r);
  roundtrip = (fun vs r -> count_roundtrip_list c n vs r);
  dec_err_bound = (fun s -> count_dec_list_err_bound c n s);
  dec_consumed_bound = (fun s -> count_dec_list_consumed_bound c n s);
}
#pop-options


(** Combinator 19: label — attach a descriptive name to a codec.

    @param s Label string surfaced in [decode_error.label] on errors.
    @param c The underlying codec.
    Successful decodes pass through unchanged.  On error, the label
    is set to [Some s].  All other fields delegate to [c]. *)
#push-options "--z3rlimit 10"
let label (#a:Type) (s: string) (c: codec a) : codec a = {
  enc       = c.enc;
  dec       = (fun input ->
    match c.dec input with
    | Inl err -> Inl ({err with label = Some s})
    | Inr result -> Inr result);
  wfcv      = c.wfcv;
  wfcv_prop = c.wfcv_prop;
  rest_cond = c.rest_cond;
  roundtrip = (fun v r -> c.roundtrip v r);
  dec_err_bound = c.dec_err_bound;
  dec_consumed_bound = (fun s -> c.dec_consumed_bound s);
}
#pop-options


(** Combinator 20: alt — content-based alternation on a first-byte predicate.

    Unlike [sum] (which prepends a 0x00/0x01 discriminator byte), [alt]
    dispatches on the CONTENT of the first byte, chosen by a caller-supplied
    predicate [p1].  The encoder emits ONLY the branch bytes (no tag); the
    decoder peeks [Seq.index s 0], dispatches to [c1] when [p1] holds and to
    [c2] otherwise.

    This is the untagged choice primitive (REQ-CODEC-008) for genuinely
    prefix-disjoint branches: [char_ref] (hex [x] vs decimal digit after
    [&#]), [text_char], and [xml_node_body] all disambiguate on the byte
    after a shared structural prefix.  For terminated-literal sets that are
    NOT first-byte-disjoint (e.g. XML [entity_ref]), use [one_of].

    The disjointness is carried in [alt_wfcv], NOT a separate record field:
    a record field would be an opaque lambda across module boundaries
    (fstar-proofs §18).  [alt_wfcv (Inl v1)] requires [|c1.enc v1| > 0] and
    [p1 (Seq.index (c1.enc v1) 0)]; [alt_wfcv (Inr v2)] requires
    [not (p1 (Seq.index (c2.enc v2) 0))].

    @param c1 Codec for the [Inl] (left) branch.
    @param c2 Codec for the [Inr] (right) branch.
    @param p1 Predicate true iff the first byte belongs to the left branch.
    Encodes [Inl v1] as [c1.enc v1] (no tag).  Encodes [Inr v2] as [c2.enc v2] (no tag).
    wfcv: left requires [|c1.enc v1| > 0 /\ p1 (Seq.index (c1.enc v1) 0)];
          right requires [|c2.enc v2| > 0 /\ not (p1 (Seq.index (c2.enc v2) 0))].
    Fails with the sub-decoder's error when the branch decode fails. *)


(** [alt_enc] — encode an [either] by dispatching to [c1] ([Inl]) or [c2] ([Inr]). *)
let alt_enc (#a #b:Type) (c1: codec a) (c2: codec b) (v: either a b) : Tot byte_seq =
  match v with | Inl v1 -> c1.enc v1 | Inr v2 -> c2.enc v2


(** [alt_dec] — decode an [either]: if [p1] holds on the leading byte use [c1],
    else [c2].  Empty input gives [UnexpectedEndOfInput]. *)
let alt_dec (#a #b:Type) (c1: codec a) (c2: codec b) (p1: byte -> bool) (s: byte_seq)
  : Tot (decode_result (either a b)) =
  if Seq.length s < 1 then Inl (mk_decode_error UnexpectedEndOfInput 0)
  else let b0 = Seq.index s 0 in
    if p1 b0 then
      match c1.dec s with
      | Inr (v1, n1) -> Inr (Inl v1, n1)
      | Inl err -> Inl err
    else
      match c2.dec s with
      | Inr (v2, n2) -> Inr (Inr v2, n2)
      | Inl err -> Inl err


(** [alt_wfcv] — well-formedness for [alt]: dispatches on the [either] arm, and
    additionally asserts the disambiguating first-byte predicate separates arms. *)
let alt_wfcv (#a #b:Type) (c1: codec a) (c2: codec b) (p1: byte -> bool) (v: either a b) : Tot bool =
  match v with
  | Inl v1 -> c1.wfcv v1 && Seq.length (c1.enc v1) > 0 && p1 (Seq.index (c1.enc v1) 0)
  | Inr v2 -> c2.wfcv v2 && Seq.length (c2.enc v2) > 0 && not (p1 (Seq.index (c2.enc v2) 0))


(** [alt_wfcv_prop] — pure-prop form of [alt_wfcv]. *)
let alt_wfcv_prop (#a #b:Type) (c1: codec a) (c2: codec b) (v: either a b) : Tot prop =
  match v with | Inl v1 -> c1.wfcv_prop v1 | Inr v2 -> c2.wfcv_prop v2


(** [alt_rest_cond] — rest-condition for [alt]: dispatches on the arm. *)
let alt_rest_cond (#a #b:Type) (c1: codec a) (c2: codec b) (v: either a b) (r: byte_seq) : Tot prop =
  match v with | Inl v1 -> c1.rest_cond v1 r | Inr v2 -> c2.rest_cond v2 r


#push-options "--z3rlimit 80"
(** [alt_roundtrip] — roundtrip proof for [alt]: by case on the disambiguating
    predicate [p1].  Requires each arm's [wfcv]/[roundtrip]. *)
let alt_roundtrip (#a #b:Type) (c1: codec a) (c2: codec b) (p1: byte -> bool)
  (v: either a b) (r: byte_seq) : Lemma
  (requires alt_wfcv c1 c2 p1 v /\ alt_wfcv_prop c1 c2 v /\ alt_rest_cond c1 c2 v r)
  (ensures alt_dec c1 c2 p1 (alt_enc c1 c2 v `Seq.append` r)
           == Inr (v, Seq.length (alt_enc c1 c2 v)))
  = match v with
    | Inl v1 ->
        assert (c1.wfcv v1); assert (c1.wfcv_prop v1); assert (c1.rest_cond v1 r);
        assert (Seq.length (c1.enc v1) > 0);
        assert (p1 (Seq.index (c1.enc v1) 0));
        Seq.lemma_index_app1 (c1.enc v1) r 0;
        c1.roundtrip v1 r; ()
    | Inr v2 ->
        assert (c2.wfcv v2); assert (c2.wfcv_prop v2); assert (c2.rest_cond v2 r);
        assert (Seq.length (c2.enc v2) > 0);
        assert (not (p1 (Seq.index (c2.enc v2) 0)));
        Seq.lemma_index_app1 (c2.enc v2) r 0;
        c2.roundtrip v2 r; ()
#pop-options


(** [alt_dec_err_bound] — error-position bound for [alt_dec]. *)
let alt_dec_err_bound (#a #b:Type) (c1: codec a) (c2: codec b) (p1: byte -> bool) (s: byte_seq) : Lemma
  (ensures (match alt_dec c1 c2 p1 s with Inl err -> err.err_pos <= Seq.length s | _ -> True))
  = if Seq.length s < 1 then ()
    else begin
      let b0 = Seq.index s 0 in
      if p1 b0 then c1.dec_err_bound s else c2.dec_err_bound s
    end


(** [alt_dec_consumed_bound] — consumed-bytes bound for [alt_dec]. *)
let alt_dec_consumed_bound (#a #b:Type) (c1: codec a) (c2: codec b) (p1: byte -> bool) (s: byte_seq) : Lemma
  (ensures (match alt_dec c1 c2 p1 s with Inr (_, n) -> n <= Seq.length s | _ -> True))
  = if Seq.length s < 1 then ()
    else begin
      let b0 = Seq.index s 0 in
      if p1 b0 then c1.dec_consumed_bound s else c2.dec_consumed_bound s
    end


#push-options "--z3rlimit 20"
(** [alt] — predicate-disambiguated alternative: if [p1] matches the first byte
    decode with [c1], else [c2] (see the group doc above this block for the full
    contract, [alt_wfcv] disjointness, and examples). *)
let alt (#a #b:Type) (c1: codec a) (c2: codec b) (p1: byte -> bool) : codec (either a b) = {
  enc = (fun v -> alt_enc c1 c2 v);
  dec = (fun s -> alt_dec c1 c2 p1 s);
  wfcv = (fun v -> alt_wfcv c1 c2 p1 v);
  wfcv_prop = (fun v -> alt_wfcv_prop c1 c2 v);
  rest_cond = (fun v r -> alt_rest_cond c1 c2 v r);
  roundtrip = (fun v r -> alt_roundtrip c1 c2 p1 v r);
  dec_err_bound = (fun s -> alt_dec_err_bound c1 c2 p1 s);
  dec_consumed_bound = (fun s -> alt_dec_consumed_bound c1 c2 p1 s);
}
#pop-options



(** Combinators 21/22: satisfy_many0 / satisfy_many1 — variable-width predicate run.

    The missing "consume while a predicate holds" primitive.  [satisfy_many0 f]
    decodes a ZERO-or-more run of bytes satisfying [f]; [satisfy_many1 f] a
    ONE-or-more run.  This is the generic variable-width run that
    [digits_to_int] proves concretely for [is_digit] ([lemma_digits_process_list]);
    here the predicate is a SYMBOLIC [f : byte -> Tot bool].

    The decoder scans a maximal leading run at the LIST level (via a top-level
    [let rec] over the list — NOT a nested [let rec read], Warning 242).  The
    framing [rest_cond] is the precise stop condition:

    ```
    rest_cond xs r = Seq.length r = 0 \/ not (f (Seq.index r 0))
    ```

    i.e. the suffix is empty or begins with a byte [f] rejects, so the run does
    not over-consume into the suffix.  The generic roundtrip is proven in THIS
    module (where [lemma_seq_to_list_of_list_append] is transparent) — the
    fstar-proofs §11/§60 placement rule. *)

(** [satisfy_run_scan] — scan a maximal leading run of bytes satisfying [f].

    Top-level [let rec] (NOT nested — Warning 242).  Returns [(run, rest)] where
    [run] is the maximal prefix of [bs] whose every byte satisfies [f], and
    [rest] is the (possibly empty) remainder whose head [f] rejects. *)
let rec satisfy_run_scan (f: byte -> Tot bool) (bs: list byte)
  : Tot (list byte & list byte) (decreases bs) =
  match bs with
  | [] -> ([], [])
  | b :: tl ->
      if f b then
        let (run, rest) = satisfy_run_scan f tl in
        (b :: run, rest)
      else ([], bs)


(** Lemma: the scan is self-consistent on a [for_all f] prefix plus a rejected
    head.  When [for_all f xs] and [rest] is empty-or-head-rejected, scanning
    [xs ++ rest] yields exactly [(xs, rest)].  This is [lemma_digits_process_list]
    generalized from [is_digit] to a symbolic [f]. *)
#push-options "--z3rlimit 120"
let rec lemma_satisfy_run_scan_self
  (f: byte -> Tot bool) (xs: list byte) (rest: list byte)
  : Lemma
    (requires
      FStar.List.Tot.for_all f xs /\
      (match rest with
       | [] -> True
       | r :: _ -> not (f r)))
    (ensures satisfy_run_scan f (xs @ rest) == (xs, rest))
    (decreases xs)
  = match xs with
    | [] ->
        (match rest with
         | [] -> ()
         | r :: _ -> ())
    | x :: xsl ->
        assert (f x);
        lemma_satisfy_run_scan_self f xsl rest;
        assert (satisfy_run_scan f (xsl @ rest) == (xsl, rest));
        ()
#pop-options


(** Lemma: the head of [Seq.seq_to_list s] is [Seq.index s 0] (when non-empty). *)
#push-options "--z3rlimit 40"
let lemma_seq_to_list_head_is_index (s: byte_seq) : Lemma
  (requires Seq.length s > 0)
  (ensures (match Seq.seq_to_list s with
            | [] -> False
            | hd :: _ -> hd == Seq.index s 0))
  =
  let hd = Seq.index s 0 in
  let tl = Seq.slice s 1 (Seq.length s) in
  FStar.Seq.Properties.lemma_split s 1;
  FStar.Seq.Base.lemma_seq_to_list_cons hd tl;
  ()
#pop-options


(** Roundtrip self-scan: crossing the [byte_seq]↔[list byte] boundary leaves the
    maximal run intact.  Chained via [lemma_seq_to_list_of_list_append] (prefix)
    + [lemma_seq_to_list_head_is_index] (suffix head) so the sequence-level
    framing reaches the list-level [lemma_satisfy_run_scan_self]. *)
#push-options "--z3rlimit 120"
let lemma_satisfy_run_scan_seq_self
  (f: byte -> Tot bool) (xs: list byte) (r: byte_seq)
  : Lemma
    (requires
      FStar.List.Tot.for_all f xs /\
      (Seq.length r = 0 \/ not (f (Seq.index r 0))))
    (ensures
      satisfy_run_scan f (Seq.seq_to_list (seq_of_list xs `Seq.append` r))
      == (xs, Seq.seq_to_list r))
  = lemma_seq_to_list_of_list_append xs r;
    assert (Seq.seq_to_list (seq_of_list xs `Seq.append` r) == xs @ Seq.seq_to_list r);
    (if Seq.length r = 0 then ()
     else lemma_seq_to_list_head_is_index r);
    lemma_satisfy_run_scan_self f xs (Seq.seq_to_list r);
    ()
#pop-options


(** [satisfy_run_dec] — decoder for [satisfy_many0]/[satisfy_many1] (shared).

    Converts to a list ONCE at the boundary ([Seq.seq_to_list]), scans the
    maximal run, and returns the run plus its consumed byte count.  A run is
    always well-formed (the scanner admits any list; only [satisfy_many1]'s
    wfcv adds the non-empty guard), so the decoder never fails. *)
let satisfy_run_dec (f: byte -> Tot bool) (s: byte_seq) : Tot (decode_result (list byte)) =
  let (run, _rest) = satisfy_run_scan f (Seq.seq_to_list s) in
  Inr (run, List.Tot.length run)


(** Lemma: the run consumed by [satisfy_run_scan] is no longer than the input. *)
let rec lemma_satisfy_run_content_le_len (f: byte -> Tot bool) (bs: list byte) : Lemma
  (ensures List.Tot.length (fst (satisfy_run_scan f bs)) <= List.Tot.length bs)
  (decreases bs)
  = match bs with
    | [] -> ()
    | b :: tl ->
        if f b then begin
          lemma_satisfy_run_content_le_len f tl;
          ()
        end else ()


(** Combinator 21: [satisfy_many0] — decode a zero-or-more run of bytes satisfying [f]. *)
#push-options "--z3rlimit 120"
let satisfy_many0 (f: byte -> Tot bool) : codec (list byte) = {
  enc       = (fun xs -> seq_of_list xs);
  dec       = (fun s -> satisfy_run_dec f s);
  wfcv      = (fun xs -> FStar.List.Tot.for_all f xs);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ r -> Seq.length r = 0 \/ not (f (Seq.index r 0)));
  roundtrip = (fun xs r ->
    // wfcv xs = for_all f xs; rest_cond xs r = (|r| = 0 \/ not (f (index r 0)))
    assert (FStar.List.Tot.for_all f xs);
    assert (Seq.length r = 0 \/ not (f (Seq.index r 0)));
    lemma_satisfy_run_scan_seq_self f xs r;
    lemma_seq_of_list_length xs;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s ->
    let bs = Seq.seq_to_list s in
    lemma_satisfy_run_content_le_len f bs;
    ());
}
#pop-options


(** Combinator 22: [satisfy_many1] — decode a one-or-more run of bytes satisfying [f].

    A direct sibling of [satisfy_many0] (not [map_]-guarded) so the generic
    roundtrip discharges cleanly at ≤ rlimit 120; the non-empty guard is folded
    into [wfcv] ([Cons? xs]), matching [lemma_digits_process_list]'s [Cons? ds]. *)
#push-options "--z3rlimit 120"
let satisfy_many1 (f: byte -> Tot bool) : codec (list byte) = {
  enc       = (fun xs -> seq_of_list xs);
  dec       = (fun s -> satisfy_run_dec f s);
  wfcv      = (fun xs -> Cons? xs && FStar.List.Tot.for_all f xs);
  wfcv_prop = (fun _ -> True);
  rest_cond = (fun _ r -> Seq.length r = 0 \/ not (f (Seq.index r 0)));
  roundtrip = (fun xs r ->
    // wfcv xs = Cons? xs && for_all f xs; rest_cond xs r = (|r| = 0 \/ not (f (index r 0)))
    assert (Cons? xs);
    assert (FStar.List.Tot.for_all f xs);
    assert (Seq.length r = 0 \/ not (f (Seq.index r 0)));
    lemma_satisfy_run_scan_seq_self f xs r;
    lemma_seq_of_list_length xs;
    ());
  dec_err_bound = (fun s -> ());
  dec_consumed_bound = (fun s ->
    let bs = Seq.seq_to_list s in
    lemma_satisfy_run_content_le_len f bs;
    ());
}
#pop-options



(** Mismatch helper for [one_of]: [x] and [y] differ within [min |x| |y|]
    (neither is a prefix of the other at the first differing index).
    [one_of_mismatch_evident x y] is the precise precondition for
    [bytes_decode x (seq_of_list y ++ r) == Inl]. *)
let rec one_of_mismatch_evident (x y: list byte) : Tot bool (decreases x) =
  match x, y with
  | [], _ -> false
  | _, [] -> false
  | a :: xt, b :: yt -> if a = b then one_of_mismatch_evident xt yt else true


(** Lemma: when [x] and [y] differ within the shorter length,
    [bytes_decode x (seq_of_list y ++ r)] returns [Inl].
    This is the "wrong literal fails" fact that content-alternation needs. *)
#push-options "--z3rlimit 80"
let rec lemma_one_of_bytes_mismatch (x y: list byte) (r: byte_seq) : Lemma
  (requires one_of_mismatch_evident x y)
  (ensures (match bytes_decode x (seq_of_list y `Seq.append` r) with
            | Inl _ -> True | Inr _ -> False))
  (decreases x)
  = match x with
    | [] -> ()
    | a :: xt ->
        match y with
        | [] -> ()
        | b :: yt ->
            if a = b then begin
              Seq.lemma_seq_of_list_cons b yt;
              Seq.append_assoc (Seq.create 1 b) (seq_of_list yt) r;
              lemma_slice_cons_spec b (seq_of_list yt `Seq.append` r);
              lemma_one_of_bytes_mismatch xt yt r
            end else begin
              Seq.lemma_seq_of_list_cons b yt;
              Seq.append_assoc (Seq.create 1 b) (seq_of_list yt) r;
              ()
            end
#pop-options


(** [one_of] encoder: emit the literal of the first pair whose value equals [v].
    Requires [a: eqtype] (decidable equality for the value-keyed lookup). *)
let rec one_of_enc (#a:eqtype) (pairs: list (a & list byte)) (v: a) : Tot byte_seq (decreases pairs) =
  match pairs with
  | [] -> Seq.empty
  | (pv, lit) :: tl -> if pv = v then seq_of_list lit else one_of_enc tl v


(** [one_of] decoder: the value of the first pair whose literal matches,
    failing with the last-branch [bytes_decode] error when none match. *)
let rec one_of_dec (#a:eqtype) (pairs: list (a & list byte)) (s: byte_seq) : Tot (decode_result a) (decreases pairs) =
  match pairs with
  | [] -> Inl (mk_decode_error UnexpectedEndOfInput 0)
  | (pv, lit) :: tl ->
      match bytes_decode lit s with
      | Inr ((), n) -> Inr (pv, n)
      | Inl _ -> one_of_dec tl s


(** [one_of_mem]: true iff [v] keys some pair. *)
let rec one_of_mem (#a:eqtype) (pairs: list (a & list byte)) (v: a) : Tot bool (decreases pairs) =
  match pairs with
  | [] -> false
  | (pv, _) :: tl -> pv = v || one_of_mem tl v


(** NOTE on [one_of] roundtrip scope: the generic per-pair roundtrip
    [dec (enc v ++ r) == Inr (v, |enc v|)] requires that the literal set is
    mutually non-prefix (each literal differs from every other within the
    shorter length — [one_of_mismatch_evident] on all ordered pairs).  This
    property is a WHOLE-LIST invariant, not a per-value guard, so it does not
    fit the [codec] record's per-value [wfcv] field cleanly.  [one_of] is
    therefore exported as ENCODER/DECODER combinators plus the verified
    [lemma_one_of_bytes_mismatch]; the roundtrip for a concrete literal set
    (e.g. the five XML entity refs) is proven at the call site by explicit
    per-branch [lemma_one_of_bytes_mismatch] calls + [lemma_bytes_self_prefix_spec].
    See record-codec-xml Task 2.4/2.5.

    If a future change needs the generic [one_of] roundtrip as a [codec] field,
    add a [mutually_disjoint] predicate and carry it in [wfcv]
    (constant-in-[v], like [digits_to_int.rest_cond] compares against [max_len]).
    That induction is straightforward but hits the recursive-predicate-in-
    [requires] opacity documented in fstar-proofs §44.  The concrete per-site
    proof is the lower-risk path and is what xml/json needs first. *)


(** Helper A: one_of — ordered terminated-literal choice (encode/decode).

    @param pairs The [(value, literal)] pairs, value type [a: eqtype].
    NOT a full [codec] (roundtrip is per-instantiation; see the NOTE above).
    Use the encoder/decoder pair plus [lemma_one_of_bytes_mismatch] at the
    call site to build the [custom] roundtrip. *)
let one_of (#a:eqtype) (pairs: list (a & list byte))
  : (a -> Tot byte_seq) & (byte_seq -> Tot (decode_result a)) & (a -> Tot bool)
  = (one_of_enc pairs, one_of_dec pairs, one_of_mem pairs)


(** Field-accessor lemmas

    These lemmas export record-field equalities that are definitional
    within [Data.Codec.Types] but opaque to consumers.  Each body is
    [()] because the equality is definitional in the defining module.

    Without these lemmas, consumers of combinators like [product],
    [map_], and [byte_val] cannot evaluate [.wfcv], [.rest_cond],
    [.wfcv_prop], [.enc], or [.dec] field accesses through the SMT
    solver — the [noeq type] record fields are opaque lambdas across
    module boundaries (fstar-proofs §18). *)


(** Lemma: [product c1 c2].wfcv (x, y) == c1.wfcv x && c2.wfcv y. *)
let lemma_product_wfcv_eq (#a #b:Type) (c1: codec a) (c2: codec b) (x: a) (y: b) : Lemma
  ((product c1 c2).wfcv (x, y) == (c1.wfcv x && c2.wfcv y))
  = ()


(** Lemma: [product c1 c2].wfcv_prop (x, y) == c1.wfcv_prop x /\ c2.wfcv_prop y. *)
let lemma_product_wfcv_prop_eq (#a #b:Type) (c1: codec a) (c2: codec b) (x: a) (y: b) : Lemma
  ((product c1 c2).wfcv_prop (x, y) == (c1.wfcv_prop x /\ c2.wfcv_prop y))
  = ()


(** Lemma: [product c1 c2].rest_cond (v1, v2) r expands to conjunction
    of sub-codec rest_cond. *)
let lemma_product_rest_cond_eq (#a #b:Type) (c1: codec a) (c2: codec b) (v1: a) (v2: b) (r: byte_seq) : Lemma
  ((product c1 c2).rest_cond (v1, v2) r ==
   (c1.rest_cond v1 (c2.enc v2 `Seq.append` r) /\ c2.rest_cond v2 r))
  = ()


(** Lemma: [product c1 c2].enc (v1, v2) == c1.enc v1 ++ c2.enc v2. *)
let lemma_product_enc_eq (#a #b:Type) (c1: codec a) (c2: codec b) (v1: a) (v2: b) : Lemma
  ((product c1 c2).enc (v1, v2) == Seq.append (c1.enc v1) (c2.enc v2))
  = ()


(** Lemma: [product c1 c2].dec s expands to the inline decoder. *)
let lemma_product_dec_eq (#a #b:Type) (c1: codec a) (c2: codec b) (s: byte_seq) : Lemma
  ((product c1 c2).dec s ==
   (match c1.dec s with
    | Inl err -> Inl err
    | Inr (v1, n1) ->
      if n1 > Seq.length s then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
      else match c2.dec (Seq.slice s n1 (Seq.length s)) with
      | Inl err -> Inl ({err with err_pos = err.err_pos + n1})
      | Inr (v2, n2) -> Inr ((v1, v2), n1 + n2)))
  = ()


(** Lemma: [map_ f g c].wfcv v == match g v with ... *)
let lemma_map_wfcv_eq (#a #b:Type) (f: a -> Tot (option b)) (g: b -> Tot (option a))
  (c: codec a) (v: b) : Lemma
  ((map_ f g c).wfcv v ==
   (match g v with
    | None -> false
    | Some a_val -> Some? (f a_val) && c.wfcv a_val))
  = ()


(** Lemma: [map_ f g c].wfcv_prop v == match g v with ... *)
let lemma_map_wfcv_prop_eq (#a #b:Type) (f: a -> Tot (option b)) (g: b -> Tot (option a))
  (c: codec a) (v: b) : Lemma
  ((map_ f g c).wfcv_prop v ==
   (match g v with
    | None -> False
    | Some a_val -> f a_val == Some v /\ c.wfcv_prop a_val))
  = ()


(** Lemma: [map_ f g c].rest_cond v r == match g v with ... *)
let lemma_map_rest_cond_eq (#a #b:Type) (f: a -> Tot (option b)) (g: b -> Tot (option a))
  (c: codec a) (v: b) (r: byte_seq) : Lemma
  ((map_ f g c).rest_cond v r ==
   (match g v with
    | None -> False
    | Some a_val -> c.rest_cond a_val r))
  = ()


(** Lemma: [map_ f g c].enc v == match g v with ... *)
let lemma_map_enc_eq (#a #b:Type) (f: a -> Tot (option b)) (g: b -> Tot (option a))
  (c: codec a) (v: b) : Lemma
  ((map_ f g c).enc v ==
   (match g v with
    | None -> Seq.empty
    | Some a_val -> c.enc a_val))
  = ()


(** Lemma: [map_ f g c].dec s expands to the inline decoder. *)
let lemma_map_dec_eq (#a #b:Type) (f: a -> Tot (option b)) (g: b -> Tot (option a))
  (c: codec a) (s: byte_seq) : Lemma
  ((map_ f g c).dec s ==
   (match c.dec s with
    | Inl err -> Inl err
    | Inr (a_val, n) -> match f a_val with
      | None -> Inl (mk_decode_error ExpectedPredicate 0)
      | Some v -> Inr (v, n)))
  = ()


(** Lemma: [byte_val b].wfcv () == true. *)
let lemma_byte_val_wfcv_eq (b: byte) : Lemma ((byte_val b).wfcv () == true) = ()


(** Lemma: [byte_val b].wfcv_prop () == True. *)
let lemma_byte_val_wfcv_prop_eq (b: byte) : Lemma ((byte_val b).wfcv_prop () == True) = ()


(** Lemma: [byte_val b].rest_cond () r == True. *)
let lemma_byte_val_rest_cond_eq (b: byte) (r: byte_seq) : Lemma
  ((byte_val b).rest_cond () r == True)
  = ()


(** Helper B: take_until — delimiter-terminated content run.

    Scans a LIST-level content run that stops exactly at a multi-byte
    delimiter.  This is the verified primitive for delimiter-aware content
    (XML comment [-->], CDATA []]>], PI [?>]) that Mandate 22 requires as a
    [Data.Codec] combinator rather than a bespoke scanner.

    The decoder converts the input to a list ONCE at the boundary
    ([Seq.seq_to_list]) and scans at the LIST level, where the multi-byte
    delimiter lookahead reduces cleanly (fstar-proofs §60); the roundtrip
    bridges back with [lemma_seq_list_bij_rev].  The encoder emits
    [content @ delim].

    @param delim The close-marker byte list (non-empty, e.g. [-->]).
    @param content_ok A content-validity predicate (e.g. [comment_ok]
                      rejects [--]).  Applied to the scanned content and
                      carried by [wfcv].
    @param max The maximum content length.
    A genuine [codec (list byte)] whose [wfcv] requires the content to be
    delimiter-overlap-free (see [no_overlap_delim]); the generic roundtrip
    is proven in this module (0-admit). *)


(** [is_prefix_of] — is [p] a prefix of [l]? *)
let rec is_prefix_of (#a:eqtype) (p l: list a) : Tot bool (decreases p) =
  match p, l with
  | [], _ -> true
  | _, [] -> false
  | ph :: pt, lh :: lt -> ph = lh && is_prefix_of pt lt


(** Lemma: a prefix is no longer than the list it prefixes. *)
let rec lemma_is_prefix_len (#a:eqtype) (p l: list a) : Lemma
  (ensures is_prefix_of p l ==> List.Tot.length p <= List.Tot.length l)
  (decreases p)
  = match p, l with
    | [], _ -> ()
    | _, [] -> ()
    | ph :: pt, lh :: lt ->
        if ph = lh then lemma_is_prefix_len pt lt
        else ()


(** Lemma: if [l] is long enough (≥ |p|), appending [m] does not change
    whether [p] is a prefix.  [is_prefix_of p (l @ m) == is_prefix_of p l]. *)
let rec lemma_is_prefix_of_app_ignores_tail (#a:eqtype) (p l m: list a) : Lemma
  (requires List.Tot.length l >= List.Tot.length p)
  (ensures is_prefix_of p (l @ m) == is_prefix_of p l)
  (decreases p)
  = match p with
    | [] -> ()
    | ph :: pt ->
        (match l with
         | lh :: lt -> lemma_is_prefix_of_app_ignores_tail pt lt m)


(** Lemma: [p] is a prefix of [p @ m] (append at the end cannot hide [p]). *)
let rec lemma_is_prefix_of_self_append (#a:eqtype) (p m: list a) : Lemma
  (ensures is_prefix_of p (p @ m))
  (decreases p)
  = match p with
    | [] -> ()
    | ph :: pt -> lemma_is_prefix_of_self_append pt m


(** [no_overlap_delim delim content] — the delimiter-overlap-free condition
    required for [take_until]'s [wfcv] and thus its generic roundtrip.

    Holds iff NO non-empty suffix [s] of [content] satisfies
    [is_prefix_of delim (s @ delim)].  This rules out both (a) the delimiter
    occurring as a substring of [content], and (b) a trailing border of
    [content] that would combine with the appended delimiter to form a
    premature [delim] match (the self-overlap case, e.g. [delim = [A;B;A]]
    with [content] ending in [[A;B]]).

    It is exactly the condition [scan_until_split delim (content @ delim @ r)]
    needs to stop at the boundary rather than early. *)
let rec no_overlap_delim (delim: list byte) (content: list byte) : Tot bool (decreases content) =
  match content with
  | [] -> true
  | _ :: tl -> no_overlap_delim delim tl && not (is_prefix_of delim (content @ delim))


(** Lemma: unfold [no_overlap_delim] on a cons cell. *)
let lemma_no_overlap_cons (delim: list byte) (b: byte) (tl: list byte) : Lemma
  (ensures no_overlap_delim delim (b::tl) ==
           (no_overlap_delim delim tl && not (is_prefix_of delim ((b::tl) @ delim))))
  = ()


(** Scan the content up to (not including) the first occurrence of [delim].

    Returns [(content, rest)] where [rest] begins with [delim] when the
    delimiter is present (otherwise [rest] is [] and [content] is the whole
    input). *)
let rec scan_until_split (delim: list byte) (bs: list byte)
  : Tot (list byte & list byte) (decreases bs) =
  if is_prefix_of delim bs then ([], bs)
  else match bs with
       | b :: tl -> let (c, r) = scan_until_split delim tl in (b :: c, r)
       | [] -> ([], [])


(** Scan the content only (the [fst] projection of [scan_until_split]). *)
let scan_until_content (delim: list byte) (bs: list byte) : Tot (list byte) =
  fst (scan_until_split delim bs)


(** The remainder after the content (the [snd] projection of
    [scan_until_split]). *)
let scan_until_rest (delim: list byte) (bs: list byte) : Tot (list byte) =
  snd (scan_until_split delim bs)


(** Lemma: [scan_until_split] stops immediately when the head is already a
    [delim] prefix. *)
let lemma_scan_prefix (delim: list byte) (bs: list byte) : Lemma
  (requires is_prefix_of delim bs)
  (ensures scan_until_split delim bs == ([], bs))
  = ()


(** Lemma: [scan_until_split] on a cons whose head is NOT a [delim] prefix
    reduces to consing the head onto the recursive scan of the tail. *)
let lemma_scan_cons_no_prefix (delim: list byte) (b: byte) (tl: list byte) : Lemma
  (requires not (is_prefix_of delim (b :: tl)))
  (ensures scan_until_split delim (b :: tl) ==
           (b :: fst (scan_until_split delim tl), snd (scan_until_split delim tl)))
  = ()


(** The generic delimiter scan exactness lemma — THE 2D-induction result
    (§60 wall cracked).  When [content] is overlap-free ([no_overlap_delim]),
    scanning [content @ delim @ rest] stops exactly at the delimiter, yielding
    [(content, delim @ rest)].

    Induction on [content]; the step chains [lemma_no_overlap_cons] (the
    head is not a delimiter prefix), [List.Tot.append_assoc] (re-associate
    the appended suffix), and [lemma_is_prefix_of_app_ignores_tail] (the
    trailing [rest] cannot turn a non-prefix into a prefix). *)
#push-options "--z3rlimit 400 --fuel 8 --ifuel 8"
let rec lemma_scan_until_split_general (delim: list byte) (content: list byte) (rest: list byte) : Lemma
  (requires no_overlap_delim delim content)
  (ensures scan_until_split delim (content @ (delim @ rest)) == (content, delim @ rest))
  (decreases content)
  = match content with
    | [] ->
        lemma_is_prefix_of_self_append delim rest;
        lemma_scan_prefix delim (delim @ rest);
        ()
    | b :: tl ->
        lemma_scan_until_split_general delim tl rest;
        lemma_no_overlap_cons delim b tl;
        assert (no_overlap_delim delim (b::tl));
        assert (not (is_prefix_of delim ((b::tl) @ delim)));
        List.Tot.append_assoc (b::tl) delim rest;
        lemma_is_prefix_of_app_ignores_tail delim ((b::tl) @ delim) rest;
        assert (is_prefix_of delim ((b::tl) @ (delim @ rest)) == false);
        lemma_scan_cons_no_prefix delim b (tl @ (delim @ rest));
        ()
#pop-options


(** [take_until] decoder: [Seq.seq_to_list] at the boundary, then the list-level
    scan, then [content_ok] + length validation.  Rejects when the delimiter
    is absent, the content violates [content_ok], or it exceeds [max]. *)
let take_until_dec (delim: list byte) (content_ok: list byte -> Tot bool)
  (max: nat) (s: byte_seq) : Tot (decode_result (list byte)) =
  let bs = Seq.seq_to_list s in
  let (content, rest) = scan_until_split delim bs in
  if is_prefix_of delim rest then
    if List.Tot.length content <= max && content_ok content then
      Inr (content, List.Tot.length content + List.Tot.length delim)
    else Inl (mk_decode_error ExpectedPredicate (List.Tot.length content))
  else Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))


(** [take_until] encoder: [seq_of_list (content @ delim)]. *)
let take_until_enc (delim: list byte) (content: list byte) : Tot byte_seq =
  seq_of_list (content @ delim)


(** [take_until] well-formedness guard: the content obeys [content_ok],
    is within [max], and is delimiter-overlap-free ([no_overlap_delim delim]).
    The overlap-freedom is what makes the generic roundtrip hold. *)
let take_until_wfcv (delim: list byte) (content_ok: list byte -> Tot bool) (max: nat) (content: list byte) : bool =
  List.Tot.length content <= max && content_ok content && no_overlap_delim delim content


(** [take_until] well-formed proposition — [True]; the boolean [wfcv] carries
    the check (fstar-proofs §18). *)
let take_until_wfcv_prop (content: list byte) : prop = True


(** [take_until] suffix condition — [True].  The delimiter is part of the
    encoding ([content @ delim]); the trailing suffix [r] is unconstrained. *)
let take_until_rest_cond (content: list byte) (r: byte_seq) : prop = True


(** The generic [take_until] roundtrip — 0-admit (the §60 2D induction, now
    cracked via [no_overlap_delim] + [lemma_scan_until_split_general]). *)
#push-options "--z3rlimit 400 --fuel 8 --ifuel 8"
let take_until_roundtrip (delim: list byte) (content_ok: list byte -> Tot bool) (max: nat)
  (content: list byte) (r: byte_seq) : Lemma
  (requires take_until_wfcv delim content_ok max content)
  (ensures take_until_dec delim content_ok max (take_until_enc delim content `Seq.append` r)
           == Inr (content, List.Tot.length content + List.Tot.length delim))
  =
  lemma_seq_to_list_of_list_append (content @ delim) r;
  assert (Seq.seq_to_list (seq_of_list (content @ delim) `Seq.append` r) == (content @ delim) @ Seq.seq_to_list r);
  List.Tot.append_assoc content delim (Seq.seq_to_list r);
  assert ((content @ delim) @ Seq.seq_to_list r == content @ (delim @ Seq.seq_to_list r));
  assert (take_until_wfcv delim content_ok max content);
  assert (no_overlap_delim delim content);
  lemma_scan_until_split_general delim content (Seq.seq_to_list r);
  assert (scan_until_split delim (content @ (delim @ Seq.seq_to_list r)) == (content, delim @ Seq.seq_to_list r));
  lemma_is_prefix_of_self_append delim (Seq.seq_to_list r);
  lemma_seq_of_list_length (content @ delim);
  ()
#pop-options


(** The content scan consumes at most [|bs|] bytes. *)
let rec lemma_scan_until_content_le_len (delim: list byte) (bs: list byte) : Lemma
  (ensures List.Tot.length (scan_until_content delim bs) <= List.Tot.length bs)
  (decreases bs)
  = if is_prefix_of delim bs then ()
    else match bs with
         | [] -> ()
         | b :: tl ->
             lemma_scan_until_content_le_len delim tl;
             ()


(** The split is exact: content @ rest == bs. *)
let rec lemma_scan_until_split_exact (delim: list byte) (bs: list byte) : Lemma
  (ensures (let (c, r) = scan_until_split delim bs in c @ r == bs))
  (decreases bs)
  = if is_prefix_of delim bs then ()
    else match bs with
         | [] -> ()
         | b :: tl ->
             lemma_scan_until_split_exact delim tl;
             ()


(** When the delimiter is found, the content length plus the delimiter length
    is at most the input length. *)
let lemma_scan_until_found_bound (delim: list byte) (bs: list byte) : Lemma
  (ensures is_prefix_of delim (scan_until_rest delim bs) ==>
            List.Tot.length (scan_until_content delim bs) + List.Tot.length delim
            <= List.Tot.length bs)
  = let (content, rest) = scan_until_split delim bs in
    lemma_scan_until_split_exact delim bs;
    assert (content @ rest == bs);
    lemma_is_prefix_len delim rest;
    List.Tot.append_length content rest;
    assert (List.Tot.length content + List.Tot.length rest == List.Tot.length bs);
    ()


(** Error-position bound for [take_until_dec]. *)
(** rlimit 400: the bound chains [scan_until] length monotonicity through
    [take_until_dec]'s [Inl] branch, which the default 120 does not close.) *)
#push-options "--z3rlimit 400"
let lemma_take_until_dec_err_bound (delim: list byte)
  (content_ok: list byte -> Tot bool) (max: nat) (s: byte_seq) : Lemma
  (ensures (match take_until_dec delim content_ok max s with
            | Inl err -> err.err_pos <= Seq.length s
            | _ -> True))
  =
  let bs = Seq.seq_to_list s in
  lemma_scan_until_content_le_len delim bs;
  ()
#pop-options


(** Consumed-count bound for [take_until_dec]. *)
(** rlimit 400: same as [lemma_take_until_dec_err_bound] — the [Inr] branch
    chains [scan_until] length monotonicity past the default 120. *)
#push-options "--z3rlimit 400"
let lemma_take_until_dec_consumed_bound (delim: list byte)
  (content_ok: list byte -> Tot bool) (max: nat) (s: byte_seq) : Lemma
  (ensures (match take_until_dec delim content_ok max s with
            | Inr (_, n) -> n <= Seq.length s
            | _ -> True))
  =
  let bs = Seq.seq_to_list s in
  lemma_scan_until_found_bound delim bs;
  ()
#pop-options


(** [take_until] — delimiter-terminated content run, as a genuine [codec
    (list byte)].  Encodes [content @ delim]; decodes by scanning up to the
    first [delim].  [wfcv] requires [content_ok], [|content| ≤ max], and
    [no_overlap_delim delim content] (which makes the roundtrip hold). *)
let take_until (delim: list byte) (content_ok: list byte -> Tot bool) (max: nat)
  : codec (list byte)
  = {
    enc       = take_until_enc delim;
    dec       = take_until_dec delim content_ok max;
    wfcv      = take_until_wfcv delim content_ok max;
    wfcv_prop = take_until_wfcv_prop;
    rest_cond = take_until_rest_cond;
    roundtrip = (fun v r ->
      take_until_roundtrip delim content_ok max v r;
      ());
    dec_err_bound = (fun s -> lemma_take_until_dec_err_bound delim content_ok max s);
    dec_consumed_bound = (fun s -> lemma_take_until_dec_consumed_bound delim content_ok max s);
  }


(** NOTE on [take_until] roundtrip scope.

    [take_until] is now a genuine [codec (list byte)] with a 0-admit generic
    roundtrip.  The §60 2D-induction wall was cracked by making the delimiter-
    overlap-freedom ([no_overlap_delim]) an EXPLICIT part of [wfcv]: for a
    non-empty suffix [s] of [content], [is_prefix_of delim (s @ delim)] must be
    false.  This rules out both an in-content [delim] occurrence and a trailing
    border that would combine with the appended delimiter (the self-overlap
    case).  The generic exactness lemma [lemma_scan_until_split_general] then
    discharges by induction on [content], chaining [lemma_no_overlap_cons],
    [List.Tot.append_assoc], and [lemma_is_prefix_of_app_ignores_tail].

    The old per-instantiation NOTE is superseded; no [custom] roundtrip or
    [assert_norm] is required at call sites — callers use [take_until]'s
    [.roundtrip] directly, proving only that their content satisfies the
    [no_overlap_delim] guard (definitional for a concrete [delim]). *)


(* ========================================================================
   Combinator 23: sep_by1 — one-or-more elements separated by a literal.
   ======================================================================== *)


(** [sep_by1_enc] — encode a NON-EMPTY list [v1; …; vn] as
    [c.enc v1 ++ sep.enc () ++ c.enc v2 ++ … ++ c.enc vn] (the separator goes
    BETWEEN elements, not after the last).  A lone element encodes as [c.enc v].
    Defined by recursion on the list. *)
let rec sep_by1_enc (#a:Type) (c: codec a) (sep: codec unit) (vs: list a)
  : Tot byte_seq (decreases vs) =
  match vs with
  | [] -> Seq.empty
  | v :: tl ->
      (match tl with
       | [] -> c.enc v
       | _ -> Seq.append (c.enc v)
                 (Seq.append (sep.enc ()) (sep_by1_enc c sep tl)))


(** [sep_by1_dec_aux] — decode up to [fuel] more elements separated by [sep].

    Fuel-based termination (fstar-proofs §85 Wall 1): the recursion counter is
    [fuel : nat] ([decreases fuel]), NOT [Seq.length s] — an arbitrary element
    codec may consume 0 bytes, so a length decrease is not syntactically
    guaranteed.  [fuel] is threaded from the [max] bound folded into [wfcv].

    Reads one element [v]; if the remaining input is empty, stops with [v].
    Otherwise it tries to read the separator [sep]: on success it recurses with
    [fuel−1]; on failure (no separator) it stops with [v] as a single-element
    list.  This is the greedy `(element sep)* element` scan. *)
let rec sep_by1_dec_aux (#a:Type) (c: codec a) (sep: codec unit) (fuel: nat)
  (s: byte_seq) : Tot (decode_result (list a)) (decreases fuel) =
  if fuel = 0
  then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
  else match c.dec s with
  | Inl err -> Inl err
  | Inr (v, n1) ->
      if n1 > Seq.length s
      then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
      else
        let rest = Seq.slice s n1 (Seq.length s) in
        if Seq.length rest = 0
        then Inr ([v], n1)
        else match sep.dec rest with
        | Inl _ -> Inr ([v], n1)          (* no separator: single element, stop *)
        | Inr ((), ns) ->
            if ns > Seq.length rest
            then Inr ([v], n1)
            else
              let rest2 = Seq.slice rest ns (Seq.length rest) in
              match sep_by1_dec_aux c sep (fuel - 1) rest2 with
              | Inl err -> Inl ({ err with err_pos = err.err_pos + n1 + ns })
              | Inr (tl, n2) -> Inr (v :: tl, n1 + ns + n2)


(** [sep_by1_dec] — decode a non-empty separator-interleaved sequence from [s]. *)
let sep_by1_dec (#a:Type) (c: codec a) (sep: codec unit) (max: nat)
  (s: byte_seq) : Tot (decode_result (list a)) =
  sep_by1_dec_aux c sep max s


(** [sep_by1_wfcv] — well-formed non-empty list: at most [max] elements, each
    [c.wfcv], and the separator is well-formed ([sep.wfcv ()]).  The separator's
    well-formedness is carried here (not in the per-element [c.wfcv]) so the
    generic roundtrip can discharge [sep.roundtrip]. *)
let sep_by1_wfcv (#a:Type) (c: codec a) (sep: codec unit) (max: nat) (vs: list a) : bool =
  Cons? vs && List.Tot.length vs <= max && count_wfcv_list c vs && sep.wfcv () &&
  Seq.length (sep.enc ()) > 0


(** [sep_by1_wfcv_prop] — conjunction of [c.wfcv_prop] over the elements plus
    the separator's [sep.wfcv_prop ()]. *)
let sep_by1_wfcv_prop (#a:Type) (c: codec a) (sep: codec unit) (vs: list a) : prop =
  count_wfcv_prop_list c vs /\ sep.wfcv_prop ()


(** [sep_by1_rest_cond] — the encoding of a non-empty list plus a trailing
    suffix [r] must leave [r] unambiguous: the last element's own [c.rest_cond]
    holds against [r], and each non-final element's [c.rest_cond] holds against
    [sep.enc () ++ (rest of the encoding) ++ r].  At each non-final position the
    separator's own [wfcv]/[wfcv_prop]/[rest_cond] also hold (so the separated
    step's [sep.roundtrip] discharges). *)
let rec sep_by1_rest_cond (#a:Type) (c: codec a) (sep: codec unit)
  (vs: list a) (r: byte_seq) : Tot prop (decreases vs) =
  match vs with
  | [] -> True
  | v :: tl ->
      (match tl with
       | [] -> c.rest_cond v r /\ Seq.length r = 0
       | _ -> c.rest_cond v (sep.enc () `Seq.append` sep_by1_enc c sep tl `Seq.append` r)
              /\ sep.wfcv () /\ sep.wfcv_prop ()
              /\ sep.rest_cond () (sep_by1_enc c sep tl `Seq.append` r)
              /\ sep_by1_rest_cond c sep tl r)


(** [sep_by1_roundtrip] — generic 0-admit roundtrip: decoding the encoding of a
    non-empty, ≤ [max]-element list recovers the list.  Induction on the list,
    mirroring [count_roundtrip_list]. *)
#push-options "--z3rlimit 600 --fuel 8 --ifuel 8"
let rec sep_by1_roundtrip (#a:Type) (c: codec a) (sep: codec unit) (max: nat)
  (vs: list a) (r: byte_seq) : Lemma
  (requires
    sep_by1_wfcv c sep max vs /\
    sep_by1_wfcv_prop c sep vs /\
    sep_by1_rest_cond c sep vs r)
  (ensures
    sep_by1_dec c sep max (sep_by1_enc c sep vs `Seq.append` r)
    == Inr (vs, Seq.length (sep_by1_enc c sep vs)))
  (decreases vs)
  = match vs with
    | [] -> ()
    | v :: tl ->
        (match tl with
         | [] ->
             c.roundtrip v r;
             lemma_slice_after_prefix (c.enc v) r;
             ()
         | _ ->
             let enc_tl = sep_by1_enc c sep tl in
             let enc_rest = sep.enc () `Seq.append` enc_tl in
             c.roundtrip v (enc_rest `Seq.append` r);
             Seq.append_assoc (c.enc v) enc_rest r;
             lemma_slice_after_prefix (c.enc v) (enc_rest `Seq.append` r);
             sep.roundtrip () (enc_tl `Seq.append` r);
             Seq.append_assoc (sep.enc ()) enc_tl r;
             lemma_slice_after_prefix (sep.enc ()) (enc_tl `Seq.append` r);
             assert (Seq.slice (sep.enc () `Seq.append` (enc_tl `Seq.append` r))
                               (Seq.length (sep.enc ()))
                               (Seq.length (sep.enc () `Seq.append` (enc_tl `Seq.append` r)))
                     == enc_tl `Seq.append` r);
             sep_by1_roundtrip c sep (max - 1) tl r;
             Seq.lemma_len_append (c.enc v) enc_rest;
             Seq.lemma_len_append (sep.enc ()) enc_tl;
             Seq.lemma_len_append (c.enc v) (sep.enc () `Seq.append` enc_tl);
             ())
#pop-options


(** [sep_by1_dec_consumed_bound] — the decoder consumes at most the input. *)
#push-options "--z3rlimit 120"
let rec sep_by1_dec_consumed_bound (#a:Type) (c: codec a) (sep: codec unit)
  (fuel: nat) (s: byte_seq) : Lemma
  (ensures (match sep_by1_dec_aux c sep fuel s with
            | Inr (_, n) -> n <= Seq.length s
            | _ -> True))
  (decreases fuel)
  = if fuel = 0 then ()
    else begin
      c.dec_consumed_bound s;
      match c.dec s with
      | Inl _ -> ()
      | Inr (_, n1) ->
          if n1 <= Seq.length s then begin
            let rest = Seq.slice s n1 (Seq.length s) in
            if Seq.length rest > 0 then begin
              sep.dec_consumed_bound rest;
              match sep.dec rest with
              | Inl _ -> ()
              | Inr ((), ns) ->
                  if ns <= Seq.length rest then begin
                    let rest2 = Seq.slice rest ns (Seq.length rest) in
                    sep_by1_dec_consumed_bound c sep (fuel - 1) rest2;
                    ()
                  end else ()
            end else ()
          end else ()
    end
#pop-options


(** [sep_by1_dec_err_bound] — error positions are bounded by the input length. *)
#push-options "--z3rlimit 120"
let rec sep_by1_dec_err_bound (#a:Type) (c: codec a) (sep: codec unit)
  (fuel: nat) (s: byte_seq) : Lemma
  (ensures (match sep_by1_dec_aux c sep fuel s with
            | Inl err -> err.err_pos <= Seq.length s
            | _ -> True))
  (decreases fuel)
  = if fuel = 0 then ()
    else begin
      c.dec_err_bound s;
      match c.dec s with
      | Inl _ -> ()
      | Inr (_, n1) ->
          if n1 <= Seq.length s then begin
            let rest = Seq.slice s n1 (Seq.length s) in
            if Seq.length rest > 0 then begin
              sep.dec_err_bound rest;
              match sep.dec rest with
              | Inl _ -> ()
              | Inr ((), ns) ->
                  if ns <= Seq.length rest then begin
                    let rest2 = Seq.slice rest ns (Seq.length rest) in
                    sep_by1_dec_err_bound c sep (fuel - 1) rest2;
                    ()
                  end else ()
            end else ()
          end else ()
    end
#pop-options


(** [sep_by1] — combinator 23: one-or-more elements separated by a fixed literal
    separator.  The separator goes BETWEEN elements (NOT after the last).  [max]
    bounds the element count (fuel for the decoder, carried into [wfcv]). *)
#push-options "--z3rlimit 120"
let sep_by1 (#a:Type) (c: codec a) (sep: codec unit) (max: nat) : codec (list a) = {
  enc       = (fun vs -> sep_by1_enc c sep vs);
  dec       = (fun s -> sep_by1_dec c sep max s);
  wfcv      = (fun vs -> sep_by1_wfcv c sep max vs);
  wfcv_prop = (fun vs -> sep_by1_wfcv_prop c sep vs);
  rest_cond = (fun vs r -> sep_by1_rest_cond c sep vs r);
  roundtrip = (fun vs r -> sep_by1_roundtrip c sep max vs r);
  dec_err_bound = (fun s -> sep_by1_dec_err_bound c sep max s);
  dec_consumed_bound = (fun s -> sep_by1_dec_consumed_bound c sep max s);
}
#pop-options


(** NOTE on [sep_by1] roundtrip scope.

    [sep_by1] is a genuine 0-admit [codec (list a)] for the `(element sep)*
    element` interleave (DNS dotted names, PATH, CSV, and MIME-style runs).
    Wall 1 (fuel termination, §85) is handled by threading [max] as a
    [decreases fuel] counter in [sep_by1_dec_aux].  Wall 2 (Seq-reduction
    opacity of `product`/`map_`, §85) is avoided because [sep_by1] is built
    DIRECTLY on the element codec's fields (not composed through `product`/
    `map_`), so `.roundtrip` is a plain induction over the list.  Callers use
    [sep_by1]'s [.roundtrip] directly. *)


(* ========================================================================
   Combinator 24: sep_by1_trailing — one-or-more elements, EVERY element
   (including the last) followed by a literal separator.
   ======================================================================== *)


(** [sep_by1_trailing_enc] — encode a NON-EMPTY list [v1; …; vn] as
    [c.enc v1 ++ sep ++ c.enc v2 ++ … ++ c.enc vn ++ sep] (the separator goes
    BETWEEN elements AND after the last).  This is the trailing-dot FQ form
    (DNS `example.com.`): every label, including the final one, is followed by
    the separator.  A lone element encodes as [c.enc v ++ sep]. *)
let rec sep_by1_trailing_enc (#a:Type) (c: codec a) (sep: codec unit) (vs: list a)
  : Tot byte_seq (decreases vs) =
  match vs with
  | [] -> Seq.empty
  | v :: tl ->
      (match tl with
       | [] -> Seq.append (c.enc v) (sep.enc ())
       | _ -> Seq.append (c.enc v)
                 (Seq.append (sep.enc ()) (sep_by1_trailing_enc c sep tl)))


(** [sep_by1_trailing_dec_aux] — greedy `(element sep)* sep` decoder: read an
    element, then REQUIRE a separator; if nothing follows, stop with [v];
    else recurse.  Fuel-based termination (fstar-proofs §85 Wall 1). *)
let rec sep_by1_trailing_dec_aux (#a:Type) (c: codec a) (sep: codec unit) (fuel: nat)
  (s: byte_seq) : Tot (decode_result (list a)) (decreases fuel) =
  if fuel = 0
  then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
  else match c.dec s with
  | Inl err -> Inl err
  | Inr (v, n1) ->
      if n1 > Seq.length s
      then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
      else
        let rest = Seq.slice s n1 (Seq.length s) in
        match sep.dec rest with
        | Inl err -> Inl ({err with err_pos = err.err_pos + n1})
        | Inr ((), ns) ->
            if ns > Seq.length rest
            then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
            else
              let rest2 = Seq.slice rest ns (Seq.length rest) in
              if Seq.length rest2 = 0
              then Inr ([v], n1 + ns)
              else match sep_by1_trailing_dec_aux c sep (fuel - 1) rest2 with
              | Inl err -> Inl ({ err with err_pos = err.err_pos + n1 + ns })
              | Inr (tl, n2) -> Inr (v :: tl, n1 + ns + n2)


(** [sep_by1_trailing_dec] — decode a non-empty trailing-separator sequence. *)
let sep_by1_trailing_dec (#a:Type) (c: codec a) (sep: codec unit) (max: nat)
  (s: byte_seq) : Tot (decode_result (list a)) =
  sep_by1_trailing_dec_aux c sep max s


(** [sep_by1_trailing_wfcv] — well-formed non-empty list: ≤ [max] elements, each
    [c.wfcv], the separator well-formed and non-empty (so the trailing step's
    [sep.roundtrip] discharges and the greedy stop branch is reachable). *)
let sep_by1_trailing_wfcv (#a:Type) (c: codec a) (sep: codec unit) (max: nat) (vs: list a) : bool =
  Cons? vs && List.Tot.length vs <= max && count_wfcv_list c vs && sep.wfcv () &&
  Seq.length (sep.enc ()) > 0


(** [sep_by1_trailing_wfcv_prop] — conjunction of [c.wfcv_prop] + [sep.wfcv_prop]. *)
let sep_by1_trailing_wfcv_prop (#a:Type) (c: codec a) (sep: codec unit) (vs: list a) : prop =
  count_wfcv_prop_list c vs /\ sep.wfcv_prop ()


(** [sep_by1_trailing_rest_cond] — after the trailing separator, the suffix [r]
    must be EMPTY (the decoder's stop branch for the final element reads the
    trailing separator then requires nothing to follow).  Every element's own
    [c.rest_cond] holds against the separator + (rest of encoding) + r, and at
    each separator step [sep.wfcv]/[sep.wfcv_prop]/[sep.rest_cond] hold. *)
let rec sep_by1_trailing_rest_cond (#a:Type) (c: codec a) (sep: codec unit)
  (vs: list a) (r: byte_seq) : Tot prop (decreases vs) =
  match vs with
  | [] -> True
  | v :: tl ->
      (match tl with
       | [] -> c.rest_cond v (sep.enc () `Seq.append` r)
                /\ sep.wfcv () /\ sep.wfcv_prop ()
                /\ sep.rest_cond () r /\ Seq.length r = 0
       | _ -> c.rest_cond v (sep.enc () `Seq.append` sep_by1_trailing_enc c sep tl `Seq.append` r)
              /\ sep.wfcv () /\ sep.wfcv_prop ()
              /\ sep.rest_cond () (sep_by1_trailing_enc c sep tl `Seq.append` r)
              /\ sep_by1_trailing_rest_cond c sep tl r)


(** [sep_by1_trailing_roundtrip] — generic 0-admit roundtrip for the trailing-
    separator form: decoding the encoding of a non-empty ≤ [max]-element list
    recovers the list.  Induction on the list, mirroring [sep_by1_roundtrip]. *)
#push-options "--z3rlimit 400 --fuel 8 --ifuel 8"
let rec sep_by1_trailing_roundtrip (#a:Type) (c: codec a) (sep: codec unit) (max: nat)
  (vs: list a) (r: byte_seq) : Lemma
  (requires
    sep_by1_trailing_wfcv c sep max vs /\
    sep_by1_trailing_wfcv_prop c sep vs /\
    sep_by1_trailing_rest_cond c sep vs r)
  (ensures
    sep_by1_trailing_dec c sep max (sep_by1_trailing_enc c sep vs `Seq.append` r)
    == Inr (vs, Seq.length (sep_by1_trailing_enc c sep vs)))
  (decreases vs)
  = match vs with
    | [] -> ()
    | v :: tl ->
        (match tl with
         | [] ->
             c.roundtrip v (sep.enc () `Seq.append` r);
             Seq.append_assoc (c.enc v) (sep.enc ()) r;
             lemma_slice_after_prefix (c.enc v) (sep.enc () `Seq.append` r);
             sep.roundtrip () r;
             lemma_slice_after_prefix (sep.enc ()) r;
             assert (Seq.slice (sep.enc () `Seq.append` r) (Seq.length (sep.enc ()))
                               (Seq.length (sep.enc () `Seq.append` r)) == r);
             Seq.lemma_len_append (c.enc v) (sep.enc ());
             ()
         | _ ->
             let enc_tl = sep_by1_trailing_enc c sep tl in
             let enc_rest = sep.enc () `Seq.append` enc_tl in
             c.roundtrip v (enc_rest `Seq.append` r);
             Seq.append_assoc (c.enc v) enc_rest r;
             lemma_slice_after_prefix (c.enc v) (enc_rest `Seq.append` r);
             sep.roundtrip () (enc_tl `Seq.append` r);
             Seq.append_assoc (sep.enc ()) enc_tl r;
             lemma_slice_after_prefix (sep.enc ()) (enc_tl `Seq.append` r);
             assert (Seq.slice (sep.enc () `Seq.append` (enc_tl `Seq.append` r))
                               (Seq.length (sep.enc ()))
                               (Seq.length (sep.enc () `Seq.append` (enc_tl `Seq.append` r)))
                     == enc_tl `Seq.append` r);
             sep_by1_trailing_roundtrip c sep (max - 1) tl r;
             Seq.lemma_len_append (c.enc v) enc_rest;
             Seq.lemma_len_append (sep.enc ()) enc_tl;
             Seq.lemma_len_append (c.enc v) (sep.enc () `Seq.append` enc_tl);
             ())
#pop-options


(** [sep_by1_trailing_dec_consumed_bound] — the decoder consumes at most the input. *)
#push-options "--z3rlimit 120"
let rec sep_by1_trailing_dec_consumed_bound (#a:Type) (c: codec a) (sep: codec unit)
  (fuel: nat) (s: byte_seq) : Lemma
  (ensures (match sep_by1_trailing_dec_aux c sep fuel s with
            | Inr (_, n) -> n <= Seq.length s
            | _ -> True))
  (decreases fuel)
  = if fuel = 0 then ()
    else begin
      c.dec_consumed_bound s;
      match c.dec s with
      | Inl _ -> ()
      | Inr (_, n1) ->
          if n1 <= Seq.length s then begin
            let rest = Seq.slice s n1 (Seq.length s) in
            sep.dec_consumed_bound rest;
            match sep.dec rest with
            | Inl _ -> ()
            | Inr ((), ns) ->
                if ns <= Seq.length rest then begin
                  let rest2 = Seq.slice rest ns (Seq.length rest) in
                  sep_by1_trailing_dec_consumed_bound c sep (fuel - 1) rest2;
                  ()
                end else ()
          end else ()
    end
#pop-options


(** [sep_by1_trailing_dec_err_bound] — error positions are bounded by input length. *)
#push-options "--z3rlimit 120"
let rec sep_by1_trailing_dec_err_bound (#a:Type) (c: codec a) (sep: codec unit)
  (fuel: nat) (s: byte_seq) : Lemma
  (ensures (match sep_by1_trailing_dec_aux c sep fuel s with
            | Inl err -> err.err_pos <= Seq.length s
            | _ -> True))
  (decreases fuel)
  = if fuel = 0 then ()
    else begin
      c.dec_err_bound s;
      match c.dec s with
      | Inl _ -> ()
      | Inr (_, n1) ->
          if n1 <= Seq.length s then begin
            let rest = Seq.slice s n1 (Seq.length s) in
            sep.dec_err_bound rest;
            match sep.dec rest with
            | Inl _ -> ()
            | Inr ((), ns) ->
                if ns <= Seq.length rest then begin
                  let rest2 = Seq.slice rest ns (Seq.length rest) in
                  sep_by1_trailing_dec_err_bound c sep (fuel - 1) rest2;
                  ()
                end else ()
          end else ()
    end
#pop-options


(** [sep_by1_trailing] — combinator 24: one-or-more elements, EVERY element
    (including the last) followed by a fixed literal separator.  This is the
    trailing-dot FQ form (`example.com.`).  [max] bounds the element count. *)
#push-options "--z3rlimit 120"
let sep_by1_trailing (#a:Type) (c: codec a) (sep: codec unit) (max: nat) : codec (list a) = {
  enc       = (fun vs -> sep_by1_trailing_enc c sep vs);
  dec       = (fun s -> sep_by1_trailing_dec c sep max s);
  wfcv      = (fun vs -> sep_by1_trailing_wfcv c sep max vs);
  wfcv_prop = (fun vs -> sep_by1_trailing_wfcv_prop c sep vs);
  rest_cond = (fun vs r -> sep_by1_trailing_rest_cond c sep vs r);
  roundtrip = (fun vs r -> sep_by1_trailing_roundtrip c sep max vs r);
  dec_err_bound = (fun s -> sep_by1_trailing_dec_err_bound c sep max s);
  dec_consumed_bound = (fun s -> sep_by1_trailing_dec_consumed_bound c sep max s);
}
#pop-options



(* ========================================================================
   Combinator 25: sep_by1_opt_trailing — a name with an OPTIONAL trailing
   separator (the FQ/non-FQ form in ONE codec).
   ======================================================================== *)


(** [sep_by1_opt_trailing_enc] — encode [vs] with an optional trailing
    separator: [sep_by1_enc c sep vs] when [trailing = false], or
    [sep_by1_enc c sep vs ++ sep.enc ()] when [trailing = true]. *)
let sep_by1_opt_trailing_enc (#a:Type) (c: codec a) (sep: codec unit)
  (vs: list a) (trailing: bool) : Tot byte_seq =
  if trailing
  then sep_by1_trailing_enc c sep vs
  else sep_by1_enc c sep vs


(** [sep_by1_opt_trailing_dec_aux] — greedy `(element sep)* element (sep)?`
    decoder: read an element, then look for a separator.  If none follows,
    stop with [trailing = false]; if one follows and then nothing, stop with
    [trailing = true]; else recurse.  Fuel-based (§85 Wall 1). *)
let rec sep_by1_opt_trailing_dec_aux (#a:Type) (c: codec a) (sep: codec unit) (fuel: nat)
  (s: byte_seq) : Tot (decode_result (list a & bool)) (decreases fuel) =
  if fuel = 0
  then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
  else match c.dec s with
  | Inl err -> Inl err
  | Inr (v, n1) ->
      if n1 > Seq.length s
      then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
      else
        let rest = Seq.slice s n1 (Seq.length s) in
        if Seq.length rest = 0
        then Inr (([v], false), n1)
        else match sep.dec rest with
        | Inl _ -> Inr (([v], false), n1)
        | Inr ((), ns) ->
            if ns > Seq.length rest
            then Inr (([v], false), n1)
            else
              let rest2 = Seq.slice rest ns (Seq.length rest) in
              if Seq.length rest2 = 0
              then Inr (([v], true), n1 + ns)
              else match sep_by1_opt_trailing_dec_aux c sep (fuel - 1) rest2 with
              | Inl err -> Inl ({ err with err_pos = err.err_pos + n1 + ns })
              | Inr ((tl_list, tl_trailing), n2) -> Inr ((v :: tl_list, tl_trailing), n1 + ns + n2)


(** [count_nonempty_enc] — every element's encoding is non-empty (needed for
    the optional-trailing decoder's terminal check). *)
let rec count_nonempty_enc (#a:Type) (c: codec a) (vs: list a) : bool =
  match vs with
  | [] -> true
  | v :: tl -> Seq.length (c.enc v) > 0 && count_nonempty_enc c tl


(** [lemma_sep_by1_enc_nonempty] — the encoding of a non-empty list with a
    non-empty separator AND non-empty elements has positive length. *)
#push-options "--z3rlimit 80"
let rec lemma_sep_by1_enc_nonempty (#a:Type) (c: codec a) (sep: codec unit) (vs: list a) : Lemma
  (requires Cons? vs /\ Seq.length (sep.enc ()) > 0 /\ count_nonempty_enc c vs)
  (ensures Seq.length (sep_by1_enc c sep vs) > 0)
  (decreases vs)
  = match vs with
    | [] -> ()
    | v :: tl ->
        (match tl with
         | [] -> ()
         | _ ->
             Seq.lemma_len_append (c.enc v) (Seq.append (sep.enc ()) (sep_by1_enc c sep tl));
             Seq.lemma_len_append (sep.enc ()) (sep_by1_enc c sep tl);
             ())
#pop-options


(** [sep_by1_opt_trailing_dec] — decode a name with an optional trailing separator. *)
let sep_by1_opt_trailing_dec (#a:Type) (c: codec a) (sep: codec unit) (max: nat)
  (s: byte_seq) : Tot (decode_result (list a & bool)) =
  sep_by1_opt_trailing_dec_aux c sep max s


(** [sep_by1_opt_trailing_wfcv] — well-formed non-empty list (≤ [max] elements,
    each [c.wfcv], separator well-formed and non-empty).  The trailing flag is
    part of the value, so [wfcv] is independent of it. *)
let sep_by1_opt_trailing_wfcv (#a:Type) (c: codec a) (sep: codec unit) (max: nat) (x: list a & bool) : bool =
  let vs, _ = x in
  Cons? vs && List.Tot.length vs <= max && count_wfcv_list c vs && sep.wfcv () &&
  Seq.length (sep.enc ()) > 0 && count_nonempty_enc c vs


(** [sep_by1_opt_trailing_wfcv_prop] — conjunction of [c.wfcv_prop] + [sep.wfcv_prop]. *)
let sep_by1_opt_trailing_wfcv_prop (#a:Type) (c: codec a) (sep: codec unit) (x: list a & bool) : prop =
  let vs, _ = x in
  count_wfcv_prop_list c vs /\ sep.wfcv_prop ()


(** [sep_by1_opt_trailing_rest_cond] — the suffix [r] must be consistent with
    the trailing flag: for [trailing = true] the trailing separator is consumed
    and [r] must be EMPTY (terminal); for [trailing = false] the next byte is
    NOT a separator, so [r] must not begin with the separator (here enforced by
    requiring [sep.dec r] to fail). *)
let rec sep_by1_opt_trailing_rest_cond (#a:Type) (c: codec a) (sep: codec unit)
  (x: list a & bool) (r: byte_seq) : Tot prop (decreases (fst x)) =
  let vs, trailing = x in
  match vs with
  | [] -> True
  | v :: tl ->
      (match tl with
       | [] ->
           if trailing
           then c.rest_cond v (sep.enc () `Seq.append` r)
                /\ sep.wfcv () /\ sep.wfcv_prop ()
                /\ sep.rest_cond () r /\ Seq.length r = 0
           else c.rest_cond v r /\ Seq.length r = 0
       | _ ->
           c.rest_cond v (sep.enc () `Seq.append` sep_by1_opt_trailing_enc c sep tl trailing `Seq.append` r)
           /\ sep.wfcv () /\ sep.wfcv_prop ()
           /\ sep.rest_cond () (sep_by1_opt_trailing_enc c sep tl trailing `Seq.append` r)
           /\ sep_by1_opt_trailing_rest_cond c sep (tl, trailing) r)


(** [sep_by1_opt_trailing_wfcv_false] — [sep_by1_opt_trailing_wfcv (vs, false)]
    equals [sep_by1_wfcv]. *)
let sep_by1_opt_trailing_wfcv_false (#a:Type) (c: codec a) (sep: codec unit) (max: nat) (vs: list a) : Lemma
  (requires sep_by1_opt_trailing_wfcv c sep max (vs, false))
  (ensures sep_by1_wfcv c sep max vs)
  = ()
let sep_by1_opt_trailing_wfcv_true (#a:Type) (c: codec a) (sep: codec unit) (max: nat) (vs: list a) : Lemma
  (requires sep_by1_opt_trailing_wfcv c sep max (vs, true))
  (ensures sep_by1_trailing_wfcv c sep max vs)
  = ()


(** [sep_by1_opt_trailing_rest_cond_false] — [sep_by1_opt_trailing_rest_cond
    (vs, false) r] implies [sep_by1_rest_cond vs r] (the trailing flag is false,
    so the tail encoding is the non-trailing [sep_by1_enc]).  Induction on [vs]. *)
#push-options "--z3rlimit 400 --fuel 8 --ifuel 8"
let rec sep_by1_opt_trailing_rest_cond_false (#a:Type) (c: codec a) (sep: codec unit)
  (vs: list a) (r: byte_seq) : Lemma
  (requires sep_by1_opt_trailing_rest_cond c sep (vs, false) r)
  (ensures sep_by1_rest_cond c sep vs r)
  (decreases vs)
  = match vs with
    | [] -> ()
    | v :: tl ->
        (match tl with
         | [] -> ()
         | _ ->
             sep_by1_opt_trailing_rest_cond_false c sep tl r;
             ())
#pop-options


(** [sep_by1_opt_trailing_rest_cond_true] — [sep_by1_opt_trailing_rest_cond
    (vs, true) r] implies [sep_by1_trailing_rest_cond vs r]. *)
#push-options "--z3rlimit 400 --fuel 8 --ifuel 8"
let rec sep_by1_opt_trailing_rest_cond_true (#a:Type) (c: codec a) (sep: codec unit)
  (vs: list a) (r: byte_seq) : Lemma
  (requires sep_by1_opt_trailing_rest_cond c sep (vs, true) r)
  (ensures sep_by1_trailing_rest_cond c sep vs r)
  (decreases vs)
  = match vs with
    | [] -> ()
    | v :: tl ->
        (match tl with
         | [] -> ()
         | _ ->
             sep_by1_opt_trailing_rest_cond_true c sep tl r;
             ())
#pop-options


(** [sep_by1_opt_trailing_roundtrip] — generic 0-admit roundtrip for the
    optional-trailing form, by case-splitting [trailing] at the top so the
    `if trailing` in the encoder reduces to a CONCRETE [sep_by1_enc] /
    [sep_by1_trailing_enc] in each branch (mirroring the two proven positive
    inductions), then recursing on [vs]. *)
#push-options "--z3rlimit 800 --fuel 16 --ifuel 8"
let rec sep_by1_opt_trailing_roundtrip (#a:Type) (c: codec a) (sep: codec unit) (max: nat)
  (x: list a & bool) (r: byte_seq) : Lemma
  (requires
    sep_by1_opt_trailing_wfcv c sep max x /\
    sep_by1_opt_trailing_wfcv_prop c sep x /\
    sep_by1_opt_trailing_rest_cond c sep x r)
  (ensures
    sep_by1_opt_trailing_dec c sep max (sep_by1_opt_trailing_enc c sep (fst x) (snd x) `Seq.append` r)
    == Inr (x, Seq.length (sep_by1_opt_trailing_enc c sep (fst x) (snd x))))
  (decreases (fst x))
  = let vs, trailing = x in
    match vs with
    | [] -> ()
    | v :: tl ->
        if trailing
        then
          (match tl with
           | [] ->
               c.roundtrip v (sep.enc () `Seq.append` r);
               Seq.append_assoc (c.enc v) (sep.enc ()) r;
               lemma_slice_after_prefix (c.enc v) (sep.enc () `Seq.append` r);
               sep.roundtrip () r;
               lemma_slice_after_prefix (sep.enc ()) r;
               Seq.lemma_len_append (c.enc v) (sep.enc ());
               ()
           | _ ->
               let enc_tl = sep_by1_trailing_enc c sep tl in
               let enc_rest = sep.enc () `Seq.append` enc_tl in
               c.roundtrip v (enc_rest `Seq.append` r);
               Seq.append_assoc (c.enc v) enc_rest r;
               lemma_slice_after_prefix (c.enc v) (enc_rest `Seq.append` r);
               sep.roundtrip () (enc_tl `Seq.append` r);
               Seq.append_assoc (sep.enc ()) enc_tl r;
               lemma_slice_after_prefix (sep.enc ()) (enc_tl `Seq.append` r);
               assert (Seq.slice (sep.enc () `Seq.append` (enc_tl `Seq.append` r))
                                 (Seq.length (sep.enc ()))
                                 (Seq.length (sep.enc () `Seq.append` (enc_tl `Seq.append` r)))
                       == enc_tl `Seq.append` r);
               sep_by1_opt_trailing_roundtrip c sep (max - 1) (tl, true) r;
               Seq.lemma_len_append (c.enc v) enc_rest;
               Seq.lemma_len_append (sep.enc ()) enc_tl;
               Seq.lemma_len_append (c.enc v) (sep.enc () `Seq.append` enc_tl);
               ())
        else
          (match tl with
           | [] ->
               c.roundtrip v r;
               lemma_slice_after_prefix (c.enc v) r;
               ()
           | _ ->
               assert (sep_by1_opt_trailing_enc c sep (v :: tl) false
                       == c.enc v `Seq.append` (sep.enc () `Seq.append` (sep_by1_enc c sep tl)));
               let enc_tl = sep_by1_enc c sep tl in
               let enc_rest = sep.enc () `Seq.append` enc_tl in
               c.roundtrip v (enc_rest `Seq.append` r);
               Seq.append_assoc (c.enc v) enc_rest r;
               lemma_slice_after_prefix (c.enc v) (enc_rest `Seq.append` r);
               sep.roundtrip () (enc_tl `Seq.append` r);
               Seq.append_assoc (sep.enc ()) enc_tl r;
               lemma_slice_after_prefix (sep.enc ()) (enc_tl `Seq.append` r);
               assert (Seq.slice (sep.enc () `Seq.append` (enc_tl `Seq.append` r))
                                 (Seq.length (sep.enc ()))
                                 (Seq.length (sep.enc () `Seq.append` (enc_tl `Seq.append` r)))
                       == enc_tl `Seq.append` r);
               sep_by1_opt_trailing_roundtrip c sep (max - 1) (tl, false) r;
               Seq.lemma_len_append (c.enc v) enc_rest;
               Seq.lemma_len_append (sep.enc ()) enc_tl;
               Seq.lemma_len_append (c.enc v) (sep.enc () `Seq.append` enc_tl);
               assert (Seq.length (sep_by1_opt_trailing_enc c sep (v :: tl) false)
                       == Seq.length (c.enc v) + Seq.length (sep.enc ()) + Seq.length enc_tl);
               assert ((v :: tl, false) == x);
               lemma_sep_by1_enc_nonempty c sep tl;
               assert (Seq.length enc_tl > 0);
               Seq.lemma_len_append enc_tl r;
               assert (Seq.length (enc_tl `Seq.append` r) > 0);
               ())
#pop-options


(** [sep_by1_opt_trailing_dec_consumed_bound] — the decoder consumes at most the input. *)
#push-options "--z3rlimit 120"
let rec sep_by1_opt_trailing_dec_consumed_bound (#a:Type) (c: codec a) (sep: codec unit)
  (fuel: nat) (s: byte_seq) : Lemma
  (ensures (match sep_by1_opt_trailing_dec_aux c sep fuel s with
            | Inr (_, n) -> n <= Seq.length s
            | _ -> True))
  (decreases fuel)
  = if fuel = 0 then ()
    else begin
      c.dec_consumed_bound s;
      match c.dec s with
      | Inl _ -> ()
      | Inr (_, n1) ->
          if n1 <= Seq.length s then begin
            let rest = Seq.slice s n1 (Seq.length s) in
            if Seq.length rest > 0 then begin
              sep.dec_consumed_bound rest;
              match sep.dec rest with
              | Inl _ -> ()
              | Inr ((), ns) ->
                  if ns <= Seq.length rest then begin
                    let rest2 = Seq.slice rest ns (Seq.length rest) in
                    sep_by1_opt_trailing_dec_consumed_bound c sep (fuel - 1) rest2;
                    ()
                  end else ()
            end else ()
          end else ()
    end
#pop-options


(** [sep_by1_opt_trailing_dec_err_bound] — error positions are bounded by input length. *)
#push-options "--z3rlimit 120"
let rec sep_by1_opt_trailing_dec_err_bound (#a:Type) (c: codec a) (sep: codec unit)
  (fuel: nat) (s: byte_seq) : Lemma
  (ensures (match sep_by1_opt_trailing_dec_aux c sep fuel s with
            | Inl err -> err.err_pos <= Seq.length s
            | _ -> True))
  (decreases fuel)
  = if fuel = 0 then ()
    else begin
      c.dec_err_bound s;
      match c.dec s with
      | Inl _ -> ()
      | Inr (_, n1) ->
          if n1 <= Seq.length s then begin
            let rest = Seq.slice s n1 (Seq.length s) in
            if Seq.length rest > 0 then begin
              sep.dec_err_bound rest;
              match sep.dec rest with
              | Inl _ -> ()
              | Inr ((), ns) ->
                  if ns <= Seq.length rest then begin
                    let rest2 = Seq.slice rest ns (Seq.length rest) in
                    sep_by1_opt_trailing_dec_err_bound c sep (fuel - 1) rest2;
                    ()
                  end else ()
            end else ()
          end else ()
    end
#pop-options


(** [sep_by1_opt_trailing] — combinator 25: a name with an OPTIONAL trailing
    separator, carrying the trailing flag in the value ([list a & bool]).
    [trailing = true] is the FQ form (trailing dot); [false] the non-FQ form.
    ONE decoder, so its roundtrip is a single positive induction — no
    cross-codec disambiguation needed. *)
#push-options "--z3rlimit 120"
let sep_by1_opt_trailing (#a:Type) (c: codec a) (sep: codec unit) (max: nat) : codec (list a & bool) = {
  enc       = (fun x -> sep_by1_opt_trailing_enc c sep (fst x) (snd x));
  dec       = (fun s -> sep_by1_opt_trailing_dec c sep max s);
  wfcv      = (fun x -> sep_by1_opt_trailing_wfcv c sep max x);
  wfcv_prop = (fun x -> sep_by1_opt_trailing_wfcv_prop c sep x);
  rest_cond = (fun x r -> sep_by1_opt_trailing_rest_cond c sep x r);
  roundtrip = (fun x r -> sep_by1_opt_trailing_roundtrip c sep max x r);
  dec_err_bound = (fun s -> sep_by1_opt_trailing_dec_err_bound c sep max s);
  dec_consumed_bound = (fun s -> sep_by1_opt_trailing_dec_consumed_bound c sep max s);
}
#pop-options


(** Combinator 26: opt_prefixed — a DELIMITER-PREFIXED optional.

    The missing "present iff a delimiter byte leads, absent = zero bytes"
    primitive.  RFC 3986-style optional components ([#]fragment, [?]query,
    [//]authority) are present exactly when their leading delimiter byte
    appears; an ABSENT component encodes to the EMPTY sequence (no tag byte,
    unlike [optional]'s [sum]).

    [p] is the first-byte predicate of the delimiter (e.g. [is_hash_byte]),
    [delim] the delimiter codec (e.g. [byte_val 0x23uy]), and [c] the payload.

      enc (Some x) = delim.enc () ++ c.enc x
      enc None     = empty

    The decoder PEEKS the first byte: if [p] holds it parses [delim] then [c]
    (returning [Some]); otherwise it returns [None] consuming ZERO bytes.
    [wfcv (Some x)] requires [p (Seq.index (delim.enc ()) 0)] so the encoder's
    leading byte dispatches correctly; [rest_cond None r] requires [r] to be
    empty or NOT start with a [p] byte (else the decoder would mis-parse the
    suffix as a present delimiter). *)


(** [opt_prefixed_enc] — encode an optional delimiter-prefixed value. *)
let opt_prefixed_enc (#a:Type) (delim: codec unit) (c: codec a) (v: option a) : Tot byte_seq =
  match v with
  | None -> Seq.empty
  | Some x -> delim.enc () `Seq.append` c.enc x


(** [opt_prefixed_dec_aux] — decode [delim] then [c], returning [Some x]. *)
let opt_prefixed_dec_some (#a:Type) (delim: codec unit) (c: codec a) (s: byte_seq)
  : Tot (decode_result (option a)) =
  match delim.dec s with
  | Inl err -> Inl err
  | Inr ((), nd) ->
      if nd > Seq.length s
      then Inl (mk_decode_error UnexpectedEndOfInput (Seq.length s))
      else
        let rest = Seq.slice s nd (Seq.length s) in
        (match c.dec rest with
         | Inl err -> Inl ({ err with err_pos = err.err_pos + nd })
         | Inr (x, nc) -> Inr (Some x, nd + nc))


(** [opt_prefixed_dec] — peek-dispatched optional decoder. *)
let opt_prefixed_dec (#a:Type) (p: byte -> bool) (delim: codec unit) (c: codec a) (s: byte_seq)
  : Tot (decode_result (option a)) =
  if Seq.length s < 1
  then Inr (None, 0)
  else
    let b0 = Seq.index s 0 in
    if p b0
    then opt_prefixed_dec_some delim c s
    else Inr (None, 0)


(** [opt_prefixed_wfcv] — well-formedness for the optional. *)
let opt_prefixed_wfcv (#a:Type) (p: byte -> bool) (delim: codec unit) (c: codec a) (v: option a) : Tot bool =
  match v with
  | None -> true
  | Some x ->
      let de = delim.enc () in
      c.wfcv x && delim.wfcv () &&
      Seq.length de > 0 && p (Seq.index de 0)


(** [opt_prefixed_wfcv_prop] — propositional well-formedness. *)
let opt_prefixed_wfcv_prop (#a:Type) (delim: codec unit) (c: codec a) (v: option a) : prop =
  match v with None -> True | Some x -> c.wfcv_prop x /\ delim.wfcv_prop ()


(** [opt_prefixed_rest_cond] — suffix condition.  [Some x]: the payload's own
    rest condition.  [None]: the suffix must be empty or begin with a byte [p]
    REJECTS (so the decoder returns [None] rather than mis-reading a present
    delimiter). *)
let opt_prefixed_rest_cond (#a:Type) (p: byte -> bool) (delim: codec unit) (c: codec a) (v: option a) (r: byte_seq) : prop =
  match v with
  | Some x ->
      c.rest_cond x r /\
      delim.rest_cond () (c.enc x `Seq.append` r)
  | None -> Seq.length r = 0 \/ (Seq.length r > 0 /\ not (p (Seq.index r 0)))


(** [opt_prefixed_roundtrip] — roundtrip proof for [opt_prefixed]. *)
#push-options "--z3rlimit 200"
let opt_prefixed_roundtrip (#a:Type) (p: byte -> bool) (delim: codec unit) (c: codec a)
  (v: option a) (r: byte_seq) : Lemma
  (requires
    opt_prefixed_wfcv p delim c v /\
    opt_prefixed_wfcv_prop delim c v /\
    opt_prefixed_rest_cond p delim c v r)
  (ensures
    opt_prefixed_dec p delim c (opt_prefixed_enc delim c v `Seq.append` r)
      == Inr (v, Seq.length (opt_prefixed_enc delim c v)))
  = match v with
    | None ->
        if Seq.length r = 0 then ()
        else (assert (Seq.length r > 0 /\ not (p (Seq.index r 0))))
    | Some x ->
        assert (c.wfcv x);
        assert (c.wfcv_prop x);
        assert (delim.wfcv ());
        assert (delim.wfcv_prop ());
        assert (Seq.length (delim.enc ()) > 0);
        assert (p (Seq.index (delim.enc ()) 0));
        assert (c.rest_cond x r);
        assert (delim.rest_cond () (c.enc x `Seq.append` r));
        let payload = c.enc x `Seq.append` r in
        let full = delim.enc () `Seq.append` payload in
        Seq.lemma_len_append (delim.enc ()) payload;
        Seq.lemma_index_app1 (delim.enc ()) payload 0;
        assert (Seq.index full 0 == Seq.index (delim.enc ()) 0);
        assert (p (Seq.index full 0));
        delim.roundtrip () payload;
        assert (delim.dec full == Inr ((), Seq.length (delim.enc ())));
        let rest = Seq.slice full (Seq.length (delim.enc ())) (Seq.length full) in
        lemma_slice_after_prefix (delim.enc ()) payload;
        assert (rest == payload);
        c.roundtrip x r;
        assert (c.dec payload == Inr (x, Seq.length (c.enc x)));
        assert (opt_prefixed_dec_some delim c full == Inr (Some x, Seq.length (delim.enc ()) + Seq.length (c.enc x)));
        Seq.lemma_len_append (delim.enc ()) (c.enc x);
        assert (opt_prefixed_dec p delim c full == Inr (Some x, Seq.length (opt_prefixed_enc delim c v)));
        Seq.append_assoc (delim.enc ()) (c.enc x) r;
        ()
#pop-options


(** [opt_prefixed_dec_err_bound] — error-position bound for the optional decoder. *)
#push-options "--z3rlimit 120"
let opt_prefixed_dec_err_bound (#a:Type) (p: byte -> bool) (delim: codec unit) (c: codec a) (s: byte_seq) : Lemma
  (ensures (match opt_prefixed_dec p delim c s with Inl err -> err.err_pos <= Seq.length s | _ -> True))
  = if Seq.length s < 1 then ()
    else if p (Seq.index s 0) then begin
      (match delim.dec s with
       | Inl err -> delim.dec_err_bound s
       | Inr ((), nd) ->
           if nd > Seq.length s then ()
           else begin
             let rest = Seq.slice s nd (Seq.length s) in
             (match c.dec rest with
              | Inl err -> c.dec_err_bound rest
              | Inr _ -> ())
           end)
    end else ()
#pop-options


(** [opt_prefixed_dec_consumed_bound] — consumed-bytes bound for the optional. *)
#push-options "--z3rlimit 120"
let opt_prefixed_dec_consumed_bound (#a:Type) (p: byte -> bool) (delim: codec unit) (c: codec a) (s: byte_seq) : Lemma
  (ensures (match opt_prefixed_dec p delim c s with Inr (_, n) -> n <= Seq.length s | _ -> True))
  = if Seq.length s < 1 then ()
    else if p (Seq.index s 0) then begin
      (match delim.dec s with
       | Inl _ -> ()
       | Inr ((), nd) ->
           if nd > Seq.length s then ()
           else begin
             let rest = Seq.slice s nd (Seq.length s) in
             delim.dec_consumed_bound s;
             (match c.dec rest with
              | Inl _ -> ()
              | Inr (_, nc) -> c.dec_consumed_bound rest)
           end)
    end else ()
#pop-options


(** [opt_prefixed] — combinator 26: the delimiter-prefixed optional. *)
#push-options "--z3rlimit 200"
let opt_prefixed (#a:Type) (p: byte -> bool) (delim: codec unit) (c: codec a) : codec (option a) = {
  enc       = (fun v -> opt_prefixed_enc delim c v);
  dec       = (fun s -> opt_prefixed_dec p delim c s);
  wfcv      = (fun v -> opt_prefixed_wfcv p delim c v);
  wfcv_prop = (fun v -> opt_prefixed_wfcv_prop delim c v);
  rest_cond = (fun v r -> opt_prefixed_rest_cond p delim c v r);
  roundtrip = (fun v r -> opt_prefixed_roundtrip p delim c v r);
  dec_err_bound = (fun s -> opt_prefixed_dec_err_bound p delim c s);
  dec_consumed_bound = (fun s -> opt_prefixed_dec_consumed_bound p delim c s);
}
#pop-options


(* NOTE — there used to be five [lemma_opt_prefixed_*_eq] record-field
   accessor lemmas here ([wfcv] / [wfcv_prop] / [rest_cond] / [enc] / [dec]).
   They were DELETED (not merely unanchored): each was referenced exactly once
   in the whole tree — its own definition — so they were dead code with no
   coverage anchor either.  Nothing in [src/] or [test/] imported them, so the
   deletion is behaviour-preserving by construction.  The [opt_prefixed]
   COMBINATOR is untouched; it lives just above.

   If a downstream consumer does need a field equality, the bodies were all
   [()] (the equality is definitional in this module), so re-adding one is
   mechanical.  See [W7] in README.md. *)


(* ⚠️ PLACEMENT CONSTRAINT — do not move this block earlier in the file.

   [codec_v2] MUST be declared after [sep_by1_opt_trailing_roundtrip] (~line
   3803).  That lemma runs at [--z3rlimit 800 --fuel 16 --ifuel 8] and is
   SMT-fragile: declaring [codec_v2] — specifically its [law_bwd], which
   introduces an `exists` binder — BEFORE it makes the roundtrip obligation
   unprovable (Error 19: "Subtyping check failed" on the
   [sep_by1_opt_trailing_dec] goal), and raising the rlimit to 1600 does NOT
   help.

   This was bisected, not guessed:
     * a trivial definition, or a simple 3-field record, inserted at the same
       spot: PASSES  -> it is not mere line-shifting;
     * [remainder] alone, or [codec_v2] with [law_bwd] deleted: PASSES
       -> the trigger is [law_bwd]'s existential;
     * [codec_v2] with [law_bwd], before that lemma: FAILS; after it: PASSES.
   Consistent with AGENTS.md's note that this region is position-sensitive in
   ways SMTPat reasoning does not explain.  Re-verify if you move anything here. *)

(** [remainder] — the bytes left over after a strict decode.  The refinement
    [Seq.length r <= Seq.length s] is what makes [law_bwd] stateable: a decoder
    cannot invent bytes it did not consume. *)
let remainder (s: byte_seq) = r:byte_seq{ Seq.length r <= Seq.length s }


(** [codec_v2 a] — the STRICT PARTIAL ISOMORPHISM type ("Amendment 6").

    ⚠️ **`_v2` IS A TEMPORARY COEXISTENCE NAME, NOT THE PERMANENT ONE.**
    This type is intended to *become* [codec].  The end state (Phase 5 of
    `openspec/changes/codec-strict-isomorphism`) is:

        T5.1  delete the legacy [codec] record above
        T5.2  rename [codec_v2] -> [codec]      <-- the suffix disappears
        T5.3  drop [of_codec_v2] (or keep it as a deprecated no-op)
        T5.4  make check green, 0 admit, 27 derivations intact

    So do NOT build anything that depends on this type being called
    `codec_v2`, and do not introduce *another* versioned name; there is no
    `codec_v3` planned and the migration is a collapse, not a VCS history.
    The suffix exists purely so the two records can coexist while combinators
    migrate one at a time (`codec` and `codec_v2` cannot be the same name
    during that window).

    It currently coexists with [codec] above (M2/T3.x); no combinator uses it
    yet.

    Why a second type rather than changing [codec] in place:
    - [codec] states only `dec (enc v ++ r) == Inr (v, |enc v|)` — the
      forward direction — with a one-way *conditional* guard
      ([wfcv] / [wfcv_prop] / [rest_cond]).  Nothing relates [enc] to a [dec]
      result in the converse direction (`research.md` F0 / T0.1).
    - [codec_v2] constrains BOTH directions.  [law_bwd] says: if the decoder
      succeeds, the consumed prefix IS the encoding of the value it recovered.
      Together the two laws make a codec a partial isomorphism.

    Three deliberate design points, each machine-justified in the change's
    spike suite (`spike-run.sh` — 28 modules + 3 asserted refutations, 0 admit;
    the count lives in the runner, not here, because a carried total drifts):

    1. **Partiality is [option], both ways.**  [enc] may fail and [dec] may
       fail; neither is total.  This is why the record is a *partial*
       isomorphism rather than a bijection.

    2. **The laws carry NO side condition (F94).**  Both [law_fwd] and
       [law_bwd] are stated on [enc]'s image / [dec]'s result alone, which is
       the paper's own shape (PAPER §3.1: no hypothesis on the `Iso` law).
       [wfcv] and [rest_cond_v] remain FIELDS — [wfcv] is the C caller's
       runtime [bool] and [rest_cond] a reader's stopping condition (README
       `[D9]`, `[W1]`) — but they are extraction concerns, not law hypotheses,
       so the pure laws no longer mention them (`research.md` F94).  A value
       that a law must pin is supplied to the *combinator* as a parameter
       (e.g. `map_` takes an `iso`, not arbitrary `f`/`g`), per F94 /
       `fstar-proofs` §92.

    3. **[remainder]-returning [dec].**  A prefix codec must report HOW MUCH it
       consumed; returning a bare value cannot express that, and Design A
       (option-valued [unapply]) is provably impossible for byte codecs
       (`research.md` F3).

    Quantified over [eqtype] (F5/F10): every downstream value type is a
    record/list/option of [string]/[int]/[byte], so the restriction is free.

    ⚠ Migration status (2026-11-21, `codec-strict-isomorphism` F94/F95):
    the minimal ABI is LANDED and the structural combinators are IN `src/`.
    Instances present at this record: the five leaves `token_v`, `byte_val_v`,
    `satisfy_v`, `pure_v`, `text_v`, the five combinators `product_v`,
    `sum_v`, `map_v` (the paper's IsoFunctor `$`, takes an `iso`), `count_v`,
    `label_v`, and `bytes_v` (the paper's §6.1 `text` over bytes, T4.12).
    Each is transcribed from a 0-admit spike on THIS record
    (`spike-f94-paper-iso.fst`, `spike-sum.fst`, `spike-f95-t42.fst`).  A leaf
    whose value guard matters (`satisfy`, `pure`, `count`) carries it in
    `enc`'s image, not in the laws — that is F94's rule and why the laws need
    no side condition.

    Not yet ported to this record (future tasks):
      - `alt` (T4.3), `satisfy_many0/1`/`one_of` (T4.4), `take_until` (T4.5),
        `sep_by1*` (T4.6), `opt_prefixed` (T4.7), the binary leaves
        (`uint8`, `word16*/word32*`, `varint`, `digits_to_int`, T4.8).
      - `varint`/`digits_to_int`'s backward law is TRUE only over the
        CANONICAL readers (`VarintNonCanonical.fst`; `probe-f41`/`probe-f42`);
        the legacy decoders accept overlong LEB128 / non-padded forms.
      Each remaining combinator needs its own spike before its instance is
      claimed — do not assume the laws transfer (F90). *)
noeq
type codec_v2 (a: eqtype) = {
  enc         : a -> Tot (option byte_seq);

  dec         : (s: byte_seq) -> Tot (option (a & remainder s));

  wfcv        : a -> Tot bool;

  rest_cond   : byte_seq -> Tot prop;

  rest_cond_v : a -> byte_seq -> Tot prop;

  (** FORWARD: encode then decode recovers the value, and the trailing
      suffix is returned untouched.  **The domain is exactly [enc]'s image
      — by type, no side condition.**  This is the paper's own law
      (PAPER §3.1: `Iso α β = Iso (α -> Maybe β) (β -> Maybe α)`, with no
      hypothesis); [wfcv] and [rest_cond_v] are extraction artefacts
      (README `[D9]`, `[W1]`) and are no longer consumed here.  `research.md`
      F94 measured the whole stack (product, map_iso, bytes, leaves) under
      this law, 0 admit, with a deletion test proving the witnesses are
      load-bearing. *)
  law_fwd : (x: a) -> (e: byte_seq) -> (r: byte_seq) -> Lemma
    (requires enc x = Some e)
    (ensures dec (Seq.append e r) = Some (x, r));

  (** BACKWARD: whatever the decoder consumed IS the encoding of the value it
      recovered.  Consumes NO side condition — the value is the unknown here,
      which is exactly why it must not be value-indexed. *)
  law_bwd : (s: byte_seq) -> (v: a) -> (r: remainder s) -> Lemma
    (requires dec s = Some (v, r))
    (ensures (exists (e: byte_seq). enc v = Some e /\ s == Seq.append e r));
}


(** [lemma_split_head] — [s] as its head byte followed by the rest.
    Needed by every [law_bwd] that decodes a single leading byte (e.g.
    [token]): the law must witness the encoding as the consumed prefix, which
    means splitting the input at the point the decoder stopped. *)
let lemma_split_head (s: byte_seq) : Lemma
  (requires Seq.length s >= 1)
  (ensures s == Seq.cons (Seq.index s 0) (Seq.slice s 1 (Seq.length s)))
  = Seq.lemma_eq_intro s
      (Seq.cons (Seq.index s 0) (Seq.slice s 1 (Seq.length s)))


(* ── The first [codec_v2] instance: M3 opens here (T4.0b, F90) ──────── *)

(** [unit_pair] — collapse the nested pair [product_v] produces for a
    right-nested run of leaves.  A pure helper, not a proof: [bytes_v]'s
    value type is [unit], so the pair is discarded (§6.1 `text`).

    @returns The unit value, whatever the pair. *)
let unit_pair_v (_: unit & unit) : Tot unit = ()


(** [token_v] — the first inhabitant of [codec_v2] in [src/].

    Until this exists the strict type is unexercised in the shipping build, and
    a defect in the *type* would surface 27 times instead of once (`F90`).
    [token] is the smallest codec, and it is proved in three spike files.

    [wfcv] is [true] because every byte is encodable; [rest_cond_v] is [true]
    for the same reason — a fixed-width leaf has nothing to over-consume, which
    is exactly the shape `[W9]`'s contrast case distinguishes from the greedy
    ones.  Both laws are the spike's proofs, transcribed.

    @returns A [codec_v2 byte] whose decoder reads one byte and returns the
    remainder. *)
let token_v : codec_v2 byte = {
  enc         = (fun x -> Some (Seq.create 1 x));
  dec         = (fun s -> if Seq.length s >= 1
                          then Some (Seq.index s 0, Seq.slice s 1 (Seq.length s))
                          else None);
  wfcv        = (fun _ -> true);
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun _ _ -> True);
  law_fwd     = (fun x e r ->
    Seq.lemma_create_len 1 x;
    Seq.lemma_len_append (Seq.create 1 x) r;
    Seq.lemma_index_app1 (Seq.create 1 x) r 0;
    Seq.lemma_index_create 1 x 0;
    Seq.lemma_eq_intro
      (Seq.slice (Seq.append (Seq.create 1 x) r) 1 (Seq.length r + 1)) r);
  law_bwd     = (fun s v r -> lemma_split_head s);
}

(** [byte_val_v] — M3 leaf: an expected byte (T4.1).

    The strict counterpart of [byte_val].  Fixed width, so [rest_cond_v] is
    [True] and [law_fwd] is the same `create`/`append` algebra as [token_v].
    [law_bwd] is [lemma_split_head] again: a one-byte decode pins the head. *)
let byte_val_v (b: byte) : codec_v2 unit = {
  enc         = (fun _ -> Some (Seq.create 1 b));
  dec         = (fun s -> if Seq.length s >= 1 && Seq.index s 0 = b
                          then Some ((), Seq.slice s 1 (Seq.length s))
                          else None);
  wfcv        = (fun _ -> true);
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun _ _ -> True);
  law_fwd     = (fun x e r ->
    Seq.lemma_create_len 1 b;
    Seq.lemma_len_append (Seq.create 1 b) r;
    Seq.lemma_index_app1 (Seq.create 1 b) r 0;
    Seq.lemma_index_create 1 b 0;
    Seq.lemma_eq_intro
      (Seq.slice (Seq.append (Seq.create 1 b) r) 1 (Seq.length r + 1)) r);
  law_bwd     = (fun s v r -> lemma_split_head s);
}


(** [satisfy_v] — M3 leaf: a byte matching a predicate (T4.1).

    The predicate guards [enc], not the law: on the minimal ABI the domain is
    exactly [enc]'s image, and the paper's §5.1 `subset p` is
    `f x | p x = Just x | otherwise = Nothing` — partial in BOTH directions.
    So [enc v] is `Some` only when `f v` holds; then `dec` re-checks `f` on the
    very byte `enc` produced, and the law closes with no side condition.
    Fixed width, so [rest_cond_v] is [True]. *)
let satisfy_v (f: byte -> Tot bool) : codec_v2 byte = {
  enc         = (fun v -> if f v then Some (Seq.create 1 v) else None);
  dec         = (fun s -> if Seq.length s >= 1
                          then (let b = Seq.index s 0 in
                                if f b
                                then Some (b, Seq.slice s 1 (Seq.length s))
                                else None)
                          else None);
  wfcv        = (fun v -> f v);
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun _ _ -> True);
  law_fwd     = (fun x e r ->
    Seq.lemma_create_len 1 x;
    Seq.lemma_len_append (Seq.create 1 x) r;
    Seq.lemma_index_app1 (Seq.create 1 x) r 0;
    Seq.lemma_index_create 1 x 0;
    Seq.lemma_eq_intro
      (Seq.slice (Seq.append (Seq.create 1 x) r) 1 (Seq.length r + 1)) r);
  law_bwd     = (fun s v r -> lemma_split_head s);
}


(** [pure_v] — M3 leaf: the constant codec (T4.1).

    The value guard is folded into [enc], not the law.  On the minimal ABI
    [law_fwd] is `requires enc x = Some e`; a constant `enc _ = Some []` would
    make it **false** (the decoder returns the captured [x] regardless of the
    value [v] `enc` was applied to), which `codec-strict-isomorphism` F94
    measures (`f93-pure-minabi.fst`).  The guarded [enc]
    `if v = x then Some [] else None` supplies `v = x` from the hypothesis, so
    `dec ([] ++ r) = Some (x, r) = Some (v, r)`.  [wfcv] keeps the same
    predicate for the C tier.  Consumes no bytes, so [law_bwd] is `[] ++ r = r`. *)
let pure_v (#a: eqtype) (x: a) : codec_v2 a = {
  enc         = (fun (v: a) -> if v = x then Some Seq.empty else None);
  dec         = (fun s -> Some (x, s));
  wfcv        = (fun v -> v = x);
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun _ _ -> True);
  law_fwd     = (fun (v: a) (e: byte_seq) (r: byte_seq) ->
    Seq.lemma_eq_intro r (Seq.append Seq.empty r));
  law_bwd     = (fun s v r ->
    Seq.lemma_eq_intro s (Seq.append Seq.empty r));
}


(* ── T4.2: structural combinators on the strict minimal ABI (F94/F95) ───────
   Every combinator below is transcribed from a 0-admit spike on this exact
   `codec_v2` record (minimal ABI: `law_fwd` = `requires enc x = Some e`):
     `product` — F94 (`spike-f94-paper-iso.fst`)
     `sum`     — `spike-sum.fst` (already on the minimal ABI)
     `map_`    — F94, as the paper's IsoFunctor `$` (takes an `iso`)
     `count`   — F95 (`spike-f95-t42.fst`), re-proved on the minimal ABI
     `label`   — F95, the identity on the laws
   A value guard a leaf needs (e.g. `count`'s "exactly m elements") lives in
   `enc`'s image, not in the laws (F94's rule; cf. `satisfy_v`, `pure_v`). *)


(** [encf_v] — the encoding of [v], or [Seq.empty] if [enc] fails.  Only used
    inside witness lemmas, where a failing [enc] is already excluded by a
    hypothesis (F94). *)
let encf_v (#a: eqtype) (c: codec_v2 a) (v: a) : Tot byte_seq =
  match c.enc v with Some e -> e | None -> Seq.empty


(** [product_v] — PAPER §5.1's bifunctor `(×)`: run `c1` then `c2`.

    [enc] is `append (enc v1) (enc v2)`; [dec] decodes `c1`, then `c2` on the
    remainder.  Both laws are F94's, 0 admit. *)
let product_enc_v (#a #b: eqtype) (c1: codec_v2 a) (c2: codec_v2 b) (x: a & b)
  : Tot (option byte_seq)
  = match c1.enc (fst x), c2.enc (snd x) with
    | Some e1, Some e2 -> Some (Seq.append e1 e2)
    | _ -> None

let product_dec_v (#a #b: eqtype) (c1: codec_v2 a) (c2: codec_v2 b) (s: byte_seq)
  : Tot (option ((a & b) & remainder s))
  = match c1.dec s with
    | None -> None
    | Some (v1, r1) ->
      (match c2.dec r1 with
       | None -> None
       | Some (v2, r) -> Some ((v1, v2), r))

(** Helper for [product_v]'s [law_bwd]: once both components' witnesses are
    named, the composite's is their concatenation. *)
let lemma_product_v_witness (#a #b: eqtype) (c1: codec_v2 a) (c2: codec_v2 b)
  (s: byte_seq) (v: a & b) (r: remainder s)
  (v1: a) (r1: remainder s) (v2: b) (r2: remainder r1)
  : Lemma (requires c1.dec s = Some (v1, r1) /\ c2.dec r1 = Some (v2, r2) /\
                     product_dec_v c1 c2 s = Some (v, r) /\
                     product_enc_v c1 c2 v = Some (Seq.append (encf_v c1 v1) (encf_v c2 v2)) /\
                     s == Seq.append (encf_v c1 v1) r1 /\
                     r1 == Seq.append (encf_v c2 v2) r2 /\ r == r2)
          (ensures (exists (e: byte_seq). product_enc_v c1 c2 v = Some e /\ s == Seq.append e r))
  = Seq.append_assoc (encf_v c1 v1) (encf_v c2 v2) r2;
    Classical.exists_intro
      (fun (e: byte_seq) -> product_enc_v c1 c2 v = Some e /\ s == Seq.append e r)
      (Seq.append (encf_v c1 v1) (encf_v c2 v2))

let product_v (#a #b: eqtype) (c1: codec_v2 a) (c2: codec_v2 b) : codec_v2 (a & b) = {
  enc     = product_enc_v c1 c2;
  dec     = product_dec_v c1 c2;
  wfcv    = (fun x -> c1.wfcv (fst x) && c2.wfcv (snd x));
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun x r -> c1.rest_cond_v (fst x) (Seq.append (encf_v c2 (snd x)) r) /\
                            c2.rest_cond_v (snd x) r);
  law_fwd = (fun x e r ->
    let v1 = fst x in let v2 = snd x in
    match c1.enc v1, c2.enc v2 with
    | Some e1, Some e2 ->
      c1.law_fwd v1 e1 (Seq.append e2 r);
      c2.law_fwd v2 e2 r;
      Seq.append_assoc e1 e2 r
    | _ -> ());
  law_bwd = (fun s v r ->
    let v1 = fst v in let v2 = snd v in
    match c1.dec s with
    | None -> ()
    | Some (v1', r1) ->
      c1.law_bwd s v1' r1;
      (match c2.dec r1 with
       | None -> ()
       | Some (v2', r') ->
         c2.law_bwd r1 v2' r';
         lemma_product_v_witness c1 c2 s v r v1' r1 v2' r'));
}


(** [iso] — PAPER §3.1's partial isomorphism `Iso α β`, with the inverse law
    as a pair of lemmas.  Used by [map_v] (the IsoFunctor `$`): the retract is
    the `iso`'s own law, which is why [map_v] needs no side condition on the
    laws (F94; cf. the legacy [map_] and `[W5]`). *)
noeq
type iso (a: eqtype) (b: eqtype) = {
  i_f    : a -> Tot (option b);
  i_g    : b -> Tot (option a);
  iso_fg : (x: a) -> (y: b) -> Lemma (requires i_f x = Some y) (ensures i_g y = Some x);
  iso_gf : (y: b) -> (x: a) -> Lemma (requires i_g y = Some x) (ensures i_f x = Some y);
}


(** [map_enc_v] / [map_dec_v] — [map_v]'s encoding goes through [i_g], the
    decoding through [i_f].  ([i_g] first on the way out is the paper's
    contravariance for a printer; here it is just "encode the source value".) *)
let map_enc_v (#a #b: eqtype) (i: iso a b) (c: codec_v2 a) (v: b) : Tot (option byte_seq)
  = match i.i_g v with None -> None | Some av -> c.enc av

let map_dec_v (#a #b: eqtype) (i: iso a b) (c: codec_v2 a) (s: byte_seq)
  : Tot (option (b & remainder s))
  = match c.dec s with
    | None -> None
    | Some (av, r) -> (match i.i_f av with None -> None | Some v -> Some (v, r))

let lemma_map_v_witness (#a #b: eqtype) (i: iso a b) (c: codec_v2 a)
  (s: byte_seq) (v: b) (r: remainder s) (av: a)
  : Lemma (requires c.dec s = Some (av, r) /\ i.i_f av = Some v /\ i.i_g v = Some av)
          (ensures (exists (e: byte_seq). map_enc_v i c v = Some e /\ s == Seq.append e r))
  = c.law_bwd s av r;
    Classical.exists_intro
      (fun (e: byte_seq) -> map_enc_v i c v = Some e /\ s == Seq.append e r)
      (encf_v c av)

(** [map_v] — PAPER §3.1's IsoFunctor `$`: apply a partial isomorphism [i] to a
    codec's value type.  The retract [i_gf] is what makes [law_fwd] close with
    no `wfcv` (F94).  Not to be confused with the legacy [map_], which took
    arbitrary `f`/`g` plus a retract side condition (`[W5]`, now closed). *)
let map_v (#a #b: eqtype) (i: iso a b) (c: codec_v2 a) : codec_v2 b = {
  enc     = map_enc_v i c;
  dec     = map_dec_v i c;
  wfcv    = (fun v -> match i.i_g v with None -> false | Some av -> c.wfcv av);
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun v r -> match i.i_g v with None -> False | Some av -> c.rest_cond_v av r);
  law_fwd = (fun v e r ->
    match i.i_g v with
    | None -> ()
    | Some av -> c.law_fwd av e r; i.iso_gf v av);
  law_bwd = (fun s v r ->
    match c.dec s with
    | None -> ()
    | Some (av, r1) -> i.iso_fg av v; lemma_map_v_witness i c s v r av);
}


(** [label_v] — attach a descriptive name.  The strict record carries no
    error/label channel, so [label_v] is the identity on [enc]/[dec] and passes
    both laws straight through.  Kept so the 27-codec surface is complete. *)
let label_v (#a: eqtype) (c: codec_v2 a) : codec_v2 a = {
  enc     = c.enc;
  dec     = c.dec;
  wfcv    = c.wfcv;
  rest_cond   = c.rest_cond;
  rest_cond_v = c.rest_cond_v;
  law_fwd = (fun x e r -> c.law_fwd x e r);
  law_bwd = (fun s v r -> c.law_bwd s v r);
}


(* ── sum (PAPER §5.1 `+`/`|`; tag-first per `[D3]`) — `spike-sum.fst` ───── *)

(** cons-append interchange: `(x :: s1) ++ s2 == x :: (s1 ++ s2)`. *)
let lemma_cons_assoc_v (tag: byte) (e r: byte_seq)
  : Lemma (Seq.append (Seq.cons tag e) r == Seq.append (Seq.create 1 tag) (Seq.append e r))
  = Seq.append_assoc (Seq.create 1 tag) e r

let lemma_slice_recompose_v (s: byte_seq)
  : Lemma (requires Seq.length s >= 1)
          (ensures s == Seq.append (Seq.create 1 (Seq.index s 0))
                                   (Seq.slice s 1 (Seq.length s)))
  = Seq.lemma_len_append (Seq.create 1 (Seq.index s 0)) (Seq.slice s 1 (Seq.length s));
    Seq.lemma_eq_intro s
      (Seq.append (Seq.create 1 (Seq.index s 0)) (Seq.slice s 1 (Seq.length s)))

let lemma_head_of_cons_append_v (tag: byte) (e r: byte_seq)
  : Lemma (Seq.index (Seq.append (Seq.cons tag e) r) 0 = tag)
  = lemma_cons_assoc_v tag e r;
    Seq.lemma_create_len 1 tag;
    Seq.lemma_index_app1 (Seq.create 1 tag) (Seq.append e r) 0;
    Seq.lemma_index_create 1 tag 0

let lemma_tail_of_cons_append_v (tag: byte) (e r: byte_seq)
  : Lemma (Seq.slice (Seq.append (Seq.cons tag e) r) 1
                     (Seq.length (Seq.append (Seq.cons tag e) r)) == Seq.append e r)
  = lemma_cons_assoc_v tag e r;
    Seq.lemma_create_len 1 tag;
    Seq.lemma_len_append (Seq.create 1 tag) (Seq.append e r);
    Seq.lemma_eq_intro
      (Seq.slice (Seq.append (Seq.cons tag e) r) 1
                 (Seq.length (Seq.append (Seq.cons tag e) r)))
      (Seq.append e r)

let sum_enc_v (#a #b: eqtype) (c1: codec_v2 a) (c2: codec_v2 b) (v: either a b)
  : Tot (option byte_seq)
  = match v with
    | Inl v1 -> (match c1.enc v1 with Some e -> Some (Seq.cons 0x00uy e) | None -> None)
    | Inr v2 -> (match c2.enc v2 with Some e -> Some (Seq.cons 0x01uy e) | None -> None)

let sum_dec_v (#a #b: eqtype) (c1: codec_v2 a) (c2: codec_v2 b) (s: byte_seq)
  : Tot (option (either a b & remainder s))
  = if Seq.length s < 1 then None
    else
      let tag = Seq.index s 0 in
      let rest = Seq.slice s 1 (Seq.length s) in
      if tag = 0x00uy then
        (match c1.dec rest with Some (v1, r1) -> Some (Inl v1, r1) | None -> None)
      else if tag = 0x01uy then
        (match c2.dec rest with Some (v2, r2) -> Some (Inr v2, r2) | None -> None)
      else None

let lemma_recompose_v (s rest: byte_seq)
  : Lemma (requires Seq.length s >= 1 /\ rest == Seq.slice s 1 (Seq.length s))
          (ensures s == Seq.cons (Seq.index s 0) rest)
  = Seq.lemma_eq_intro s (Seq.cons (Seq.index s 0) rest)

let sum_law_fwd_v (#a #b: eqtype) (c1: codec_v2 a) (c2: codec_v2 b)
  (x: either a b) (e: byte_seq) (r: byte_seq)
  : Lemma (requires sum_enc_v c1 c2 x = Some e)
          (ensures sum_dec_v c1 c2 (Seq.append e r) = Some (x, r))
  = match x with
    | Inl v1 ->
      (match c1.enc v1 with
       | Some e1 -> c1.law_fwd v1 e1 r;
                    lemma_head_of_cons_append_v 0x00uy e1 r;
                    lemma_tail_of_cons_append_v 0x00uy e1 r
       | None -> ())
    | Inr v2 ->
      (match c2.enc v2 with
       | Some e2 -> c2.law_fwd v2 e2 r;
                    lemma_head_of_cons_append_v 0x01uy e2 r;
                    lemma_tail_of_cons_append_v 0x01uy e2 r
       | None -> ())

let sum_law_bwd_v (#a #b: eqtype) (c1: codec_v2 a) (c2: codec_v2 b)
  (x: either a b) (s: byte_seq) (r: remainder s)
  : Lemma (requires sum_dec_v c1 c2 s = Some (x, r))
          (ensures (exists (e: byte_seq). sum_enc_v c1 c2 x = Some e /\ s == Seq.append e r))
  = if Seq.length s < 1 then ()
    else
      let tag = Seq.index s 0 in
      let rest = Seq.slice s 1 (Seq.length s) in
      if tag = 0x00uy then
        (match c1.dec rest with
         | Some (v1, r1) ->
           c1.law_bwd rest v1 r1;
           lemma_recompose_v s rest;
           (match c1.enc v1 with
            | Some e1 -> Seq.append_assoc (Seq.create 1 0x00uy) e1 r
            | None -> ())
         | None -> ())
      else if tag = 0x01uy then
        (match c2.dec rest with
         | Some (v2, r2) ->
           c2.law_bwd rest v2 r2;
           lemma_recompose_v s rest;
           (match c2.enc v2 with
            | Some e2 -> Seq.append_assoc (Seq.create 1 0x01uy) e2 r
            | None -> ())
         | None -> ())
      else ()

(** [sum_v] — a tagged union: tag `0x00` selects `c1`, `0x01` selects `c2`,
    any other byte fails (`[D3]` tag-first).  Both laws are `spike-sum.fst`. *)
let sum_v (#a #b: eqtype) (c1: codec_v2 a) (c2: codec_v2 b) : codec_v2 (either a b) = {
  enc     = sum_enc_v c1 c2;
  dec     = sum_dec_v c1 c2;
  wfcv    = (fun v -> match v with
                      | Inl v1 -> c1.wfcv v1
                      | Inr v2 -> c2.wfcv v2);
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun _ _ -> True);
  law_fwd = (fun x e r -> sum_law_fwd_v c1 c2 x e r);
  law_bwd = (fun s x r -> sum_law_bwd_v c1 c2 x s r);
}


(* ── count (PAPER §6.1 `count`; positional) — F95 ──────────────────────────
   The "exactly m elements" guard lives in `enc`'s image ([count_enc_m]), not
   in the laws (F94's rule; the legacy `wfcv = |vs| = m` was carrying it). *)

let rec count_enc_v (#a: eqtype) (c: codec_v2 a) (vs: list a)
  : Tot (option byte_seq) (decreases vs)
  = match vs with
    | [] -> Some Seq.empty
    | v :: tl -> (match c.enc v, count_enc_v c tl with
                  | Some e, Some etl -> Some (Seq.append e etl)
                  | _ -> None)

(** [count_enc_m] — the encoding, guarded by "exactly [m] elements", so that
    [enc]'s image is exactly the domain [count_dec] accepts. *)
let count_enc_m_v (#a: eqtype) (c: codec_v2 a) (m: nat) (vs: list a) : Tot (option byte_seq)
  = if List.Tot.length vs = m then count_enc_v c vs else None

let rec count_dec_v (#a: eqtype) (c: codec_v2 a) (m: nat) (s: byte_seq)
  : Tot (option (list a & remainder s)) (decreases m)
  = if m = 0 then Some ([], s)
    else match c.dec s with
         | None -> None
         | Some (v, r1) ->
           (match count_dec_v c (m - 1) r1 with
            | None -> None
            | Some (tl, r) -> Some (v :: tl, r))

(** [count_dec_v] always returns a list of length [m], so [count_enc_m_v]
    reduces to [count_enc_v] under [law_bwd]'s hypothesis. *)
let rec lemma_count_dec_v_len (#a: eqtype) (c: codec_v2 a) (m: nat) (s: byte_seq) (vs: list a)
  (r: remainder s)
  : Lemma (requires count_dec_v c m s = Some (vs, r))
          (ensures List.Tot.length vs = m)
          (decreases m)
  = if m = 0 then ()
    else match c.dec s with
         | None -> ()
         | Some (v, r1) -> (match count_dec_v c (m - 1) r1 with
                            | None -> ()
                            | Some (tl, r2) -> lemma_count_dec_v_len c (m - 1) r1 tl r2)

(** [count_dec_v] unrolls one step on a decomposed input. *)
let count_dec_v_unroll (#a: eqtype) (c: codec_v2 a) (m: nat) (vs: list a) (v: a) (tl: list a)
  (ev etl r: byte_seq)
  : Lemma (requires m > 0 /\ List.Tot.length vs = m /\ vs == v :: tl /\
                     c.dec (Seq.append ev (Seq.append etl r)) = Some (v, Seq.append etl r) /\
                     count_dec_v c (m - 1) (Seq.append etl r) = Some (tl, r))
          (ensures count_dec_v c m (Seq.append (Seq.append ev etl) r) = Some (v :: tl, r))
  = Seq.append_assoc ev etl r

let rec count_law_fwd_v (#a: eqtype) (c: codec_v2 a) (m: nat) (vs: list a)
  (e_top: byte_seq) (r: byte_seq)
  : Lemma (requires List.Tot.length vs = m /\ count_enc_v c vs = Some e_top)
          (ensures count_dec_v c m (Seq.append e_top r) = Some (vs, r))
          (decreases vs)
  = match vs with
    | [] -> Seq.append_empty_l r
    | v :: tl ->
      match c.enc v, count_enc_v c tl with
      | Some ev, Some etl ->
        c.law_fwd v ev (Seq.append etl r);
        Seq.append_assoc ev etl r;
        count_law_fwd_v c (m - 1) tl etl r;
        count_dec_v_unroll c m vs v tl ev etl r
      | _ -> ()

let rec count_law_bwd_v (#a: eqtype) (c: codec_v2 a) (m: nat) (s: byte_seq) (vs: list a)
  (r: remainder s)
  : Lemma (requires count_dec_v c m s = Some (vs, r))
          (ensures (exists (e: byte_seq). count_enc_m_v c m vs = Some e /\ s == Seq.append e r))
          (decreases m)
  = if m = 0 then begin
      lemma_count_dec_v_len c 0 s vs r;
      Seq.append_empty_l r;
      Classical.exists_intro
        (fun (e: byte_seq) -> count_enc_m_v c 0 vs = Some e /\ s == Seq.append e r)
        Seq.empty
    end
    else match c.dec s with
         | None -> ()
         | Some (v, r1) ->
           (match count_dec_v c (m - 1) r1 with
            | None -> ()
            | Some (tl, r) ->
              lemma_count_dec_v_len c m s vs r;
              c.law_bwd s v r1;
              count_law_bwd_v c (m - 1) r1 tl r;
              eliminate exists (e0: byte_seq). c.enc v = Some e0 /\ s == Seq.append e0 r1
              with
                eliminate exists (etl: byte_seq).
                          count_enc_m_v c (m - 1) tl = Some etl /\ r1 == Seq.append etl r
                with
                  let w = Seq.append e0 etl in
                  Seq.append_assoc e0 etl r;
                  introduce exists (e: byte_seq).
                            count_enc_m_v c m (v :: tl) = Some e /\ s == Seq.append e r
                  with w and ())

(** [count_all_wfcv] — every element's [wfcv] holds (used only by [count_v]'s
    [wfcv] field, which the laws no longer consult). *)
let rec count_all_wfcv (#a: eqtype) (c: codec_v2 a) (vs: list a) : Tot bool (decreases vs)
  = match vs with | [] -> true | v :: tl -> c.wfcv v && count_all_wfcv c tl

(** [count_v] — PAPER §6.1's `count n p`: exactly [m] elements of [c]. *)
let count_v (#a: eqtype) (m: nat) (c: codec_v2 a) : codec_v2 (list a) = {
  enc     = (fun vs -> count_enc_m_v c m vs);
  dec     = (fun s -> count_dec_v c m s);
  wfcv    = (fun vs -> List.Tot.length vs = m && count_all_wfcv c vs);
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun _ _ -> True);
  law_fwd = (fun vs e r -> count_law_fwd_v c m vs e r);
  law_bwd = (fun s vs r -> count_law_bwd_v c m s vs r);
}


(* ── bytes (PAPER §6.1 `text` / §3.4 `many'`, on bytes) — T4.12, Route 4 ── *)

(** [bytes_v] — a fixed list of bytes, as a [codec_v2 unit].

    **Route 4, the paper's own construction** (`PAPER.md` §6.1: `text` is a
    `many'` over the byte alphabet).  Nil is [pure_v ()]; a cons is
    `product (byte_val b) (bytes_v tl)` read through the constant collapse
    [unit_pair_v]:

      bytes_v []      = pure ()
      bytes_v (b::tl) = product_v (byte_val b) (bytes_v tl) |> ((_,_),()) -> ()

    It is *transcription*, not proof work: the composite's [enc]/[dec] are the
    product's, the value being [()] on both sides, so both laws are
    `product_v`'s applied at the pair `((), ())` — the same values its own
    fields produce ([unit] has one inhabitant).  `research.md` F94 measured
    this 0 admit on the minimal ABI (`spike-f94-paper-iso.fst`); F95 landed
    [product_v] in this module, which is what it rests on.

    **Why not routes 1 and 2** (T4.12's original options, and F91's
    suggested `seq_of_list_v`): both are ⛔ *measured* dead.  Route 1 needs
    `seq_of_list_v l == Seq.seq_of_list l` provable from outside
    `FStar.Seq.Base`, which it is not
    (`spike-bytes-v2-route1-bridge.fst`) — the "one equality lemma" would be
    an [assume]; Route 2 ⛔ (`spike-bytes-v2-route2.fst`).  Route 4 needs
    neither: it never mentions [seq_of_list].

    [wfcv] is [true] — every byte is encodable and a list's encoding is
    fixed-width.  [rest_cond_v] is [True] for the same reason; the laws no
    longer consume either (F94).

    Decreases on [bs]: each step hands a strictly shorter list to
    [bytes_v].

    @param bs The bytes this codec is the identity on ([enc] on [()] emits
      exactly these).
    @returns A [codec_v2 unit] whose decoder consumes exactly [List.Tot.length
      bs] bytes. *)
let rec bytes_v (bs: list byte) : Tot (codec_v2 unit) (decreases bs) =
  match bs with
  | [] -> pure_v ()
  | b :: tl ->
    (let p = product_v (byte_val_v b) (bytes_v tl) in
     {
       enc         = (fun (_: unit) -> p.enc ((), ()));
       dec         = (fun s -> match p.dec s with
                               | None -> None
                               | Some ((u1, u2), r) -> Some (unit_pair_v (u1, u2), r));
       wfcv        = (fun (_: unit) -> true);
       rest_cond   = (fun _ -> True);
       rest_cond_v = (fun _ _ -> True);
       law_fwd     = (fun (_: unit) e r -> p.law_fwd ((), ()) e r);
       law_bwd     = (fun s (_: unit) r -> p.law_bwd s ((), ()) r);
     })


(* ── T4.2b: the six STRUCTURAL FACETS (F98, F101) ─────────────────────────
   `between` / `then_drop` / `drop_then` / `optional` / `take` / `choice`.

   F95 expected all six to be "one `map_v`-with-`iso` step"; F98 measured that
   this holds for exactly ONE (`optional`).  Two are DEFINITIONS or lenses over
   `product_v`'s components, one is a composition of two of those, one is a
   plain definition, and one needed a design decision (F101).  Each is
   transcribed from its spike, not derived. *)


(* ══ 1. `take` — a DEFINITION (`count n token`), no obligation ══════════ *)

(** [take_v] — PAPER §6.1's `take n`: a fixed [n]-byte prefix, as a
    [list byte].  This is a *definition* over the shipped [count_v]/[token_v],
    not a derivation, so it carries no proof obligation of its own (F98).  It
    is the one facet where F95's uniform "one `map_v`-with-`iso` step"
    expectation is simply inapplicable — there is no iso to apply.

    @param n The exact number of bytes consumed.
    @returns A [codec_v2 (list byte)] that reads exactly [n] bytes. *)
let take_v (n: nat) : codec_v2 (list byte) = count_v n token_v


(* ══ 2. `then_drop` / 3. `drop_then` — LENSES over product_v ════════════ *)

(** [then_drop_v] — run [c1] then [c2], dropping [c1]'s [unit] value.

    **A lens over [product_v]'s components.  It adds no new lemmas and no
    [iso] scaffolding: it reuses [product_v]'s laws.**

    Measured, not argued (`codec-paper-fidelity` task 2.1, artifact
    `probe-facet-routes/`, finding G11): both routes were built and verified,
    and the `map_v (iso (unit & a) a)` route **also works**.  The measurement
    **corrected an earlier statement here**: that draft said the `map_v` route
    "costs **+28 lines** (69 vs 41)" and that the lens "costs **+0**".  Both
    halves were wrong.  On comment-free source lines the two routes are
    **61 (this lens) vs 39 (`map_v`) — the `map_v` route is 22 lines
    SMALLER**, and three other like-for-like comparisons (-10, -2, -22)
    reproduce the same sign; none reproduces +28.

    **Why, structurally** — so the number is not mistaken for a coincidence.
    The lens route writes **every field of the record by hand** ([enc],
    [dec], [wfcv], [rest_cond], [rest_cond_v], [law_fwd], [law_bwd]), and both
    laws are [match] ladders that call the components' laws and finish with
    [Seq.append_assoc].  The `map_v` route states
    `map_v iso_unit_l (product_v c1 c2)` in **one line**, and [product_v]'s
    laws are already proved.  Its [iso] scaffolding is paid once, and it
    replaces two hand-written law ladders per combinator.

    **What the lens does buy, and it is not measured in lines:** it adds no
    new *type*.  The `map_v` route adds an [iso] instance ([iso_unit_l] plus
    its two inverse lemmas).  That is a property of the declaration set, and
    it is the only advantage left to the shipped route.  This function is kept
    for it, not for its line count.

    Do **not** read the lens's [law_bwd] as "[Seq.append_assoc] alone": it is a
    [match] ladder that calls `c1.law_bwd` / `c2.law_bwd` and inverts two
    decoder results, and `Seq.append_assoc` is only its last line.  The reuse
    claim is about [product_v]'s laws, not about one lemma.

    The same relationship the legacy [then_drop] had to [product], one level
    down.

    [wfcv]/[rest_cond_v] are the components': the sequencing consumes nothing
    itself, so [rest_cond] stays [True].

    @param c1 The first codec; its value (a [unit]) is discarded.
    @param c2 The second codec; its value is the result.
    @returns A [codec_v2 a] that runs [c1] then [c2]. *)
let then_drop_v (#a: eqtype) (c1: codec_v2 unit) (c2: codec_v2 a) : codec_v2 a = {
  enc     = (fun (v: a) -> product_enc_v c1 c2 ((), v));
  dec     = (fun s -> match product_dec_v c1 c2 s with
                      | None -> None
                      | Some (((), v), r) -> Some (v, r));
  wfcv    = (fun v -> c1.wfcv () && c2.wfcv v);
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun (v: a) r -> c1.rest_cond_v () (Seq.append (encf_v c1 ()) r) \/
                                 c2.rest_cond_v v r);
  law_fwd = (fun (v: a) e r ->
    match c1.enc (), c2.enc v with
    | Some e1, Some e2 ->
      c1.law_fwd () e1 (Seq.append e2 r);
      c2.law_fwd v e2 r;
      Seq.append_assoc e1 e2 r
    | _ -> ());
  law_bwd = (fun s (v: a) r ->
    match c1.dec s with
    | None -> ()
    | Some ((), r1) ->
      c1.law_bwd s () r1;
      (match c2.dec r1 with
       | None -> ()
       | Some (v', r') ->
         c2.law_bwd r1 v' r';
         (match c1.enc (), c2.enc v' with
          | Some e1, Some e2 -> Seq.append_assoc e1 e2 r
          | _ -> ())));
}

(** [drop_then_v] — run [c1] then [c2], dropping [c2]'s [unit] value.

    The mirror image of [then_drop_v]: a lens over [product_v]'s *second*
    component rather than its first.  **Same reuse, same measurement** (task
    2.1, `probe-facet-routes/`, finding G11): no new lemmas and no [iso]
    scaffolding — it reuses [product_v]'s laws.  The `map_v` route also works
    and, measured on comment-free source lines, is **22 lines smaller**
    (39 vs 61 for both combinators); the earlier "costs +28 lines" here was
    wrong and is retracted.  See [then_drop_v] for why, and for the one
    advantage the lens keeps (it adds no new type).  Its [law_bwd] is likewise
    a [match] ladder, not `Seq.append_assoc` alone.

    @param c1 The first codec; its value is the result.
    @param c2 The second codec; its value (a [unit]) is discarded.
    @returns A [codec_v2 a] that runs [c1] then [c2]. *)
let drop_then_v (#a: eqtype) (c1: codec_v2 a) (c2: codec_v2 unit) : codec_v2 a = {
  enc     = (fun (v: a) -> product_enc_v c1 c2 (v, ()));
  dec     = (fun s -> match product_dec_v c1 c2 s with
                      | None -> None
                      | Some ((v, ()), r) -> Some (v, r));
  wfcv    = (fun v -> c1.wfcv v && c2.wfcv ());
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun (v: a) r -> c1.rest_cond_v v r \/
                                 c2.rest_cond_v () (Seq.append (encf_v c1 v) r));
  law_fwd = (fun (v: a) e r ->
    match c1.enc v, c2.enc () with
    | Some e1, Some e2 ->
      c1.law_fwd v e1 (Seq.append e2 r);
      c2.law_fwd () e2 r;
      Seq.append_assoc e1 e2 r
    | _ -> ());
  law_bwd = (fun s (v: a) r ->
    match c1.dec s with
    | None -> ()
    | Some (v', r1) ->
      c1.law_bwd s v' r1;
      (match c2.dec r1 with
       | None -> ()
       | Some ((), r') ->
         c2.law_bwd r1 () r';
         (match c1.enc v', c2.enc () with
          | Some e1, Some e2 -> Seq.append_assoc e1 e2 r
          | _ -> ())));
}


(* ══ 4. `between` — the CODE_GUIDELINES definition, verbatim ════════════ *)

(** [between_v] — run [open_], then [c], then [close], keeping only [c]'s
    value: `drop_then (then_drop open_ c) close`.  Two instances and no proof
    (F98).  This is the combinator `CODE_GUIDELINES.md` names, unchanged.

    @param open_ The prefix codec; its [unit] value is discarded.
    @param close The suffix codec; its [unit] value is discarded.
    @param c The codec whose value survives.
    @returns A [codec_v2 a] delimited by [open_] and [close]. *)
let between_v (#a: eqtype) (open_ close: codec_v2 unit) (c: codec_v2 a) : codec_v2 a =
  drop_then_v (then_drop_v open_ c) close


(* ══ 5. `optional` — the genuine map_v-with-iso step ════════════════════ *)

(** [either_unit_opt] — `either a unit -> option a`: [Inl x |-> Some x],
    [Inr () |-> None].  Total, and (with [opt_either] below) a bijection —
    which is why [optional_v] *can* be a [map_v], unlike [choice_v] whose
    collapse `either a a -> a` has no inverse (F98). *)
let either_unit_opt (#a: eqtype) (e: either a unit) : Tot (option a)
  = match e with | Inl x -> Some x | Inr () -> None

(** [opt_either] — the inverse of [either_unit_opt]: `option a -> either a unit`. *)
let opt_either (#a: eqtype) (o: option a) : Tot (either a unit)
  = match o with | Some x -> Inl x | None -> Inr ()

(** [lemma_opt_either_fg] — `opt_either` undoes `either_unit_opt`.  Reflexivity
    on both branches: the collapse is a bijection, so the [iso]'s forward law
    costs nothing. *)
let lemma_opt_either_fg (#a: eqtype) (x: either a unit) (y: option a)
  : Lemma (requires either_unit_opt x = y)
          (ensures opt_either y = x)
  = ()

(** [lemma_either_opt_gf] — and the reverse direction. *)
let lemma_either_opt_gf (#a: eqtype) (y: option a) (x: either a unit)
  : Lemma (requires opt_either y = x)
          (ensures either_unit_opt x = y)
  = ()

(** [iso_either_unit_opt] — `either a unit ≅ option a`, with the inverse law as
    the [iso]'s own two lemmas.  This is the whole of [optional]'s work: the
    collapse is a bijection, so [map_v] consumes it with no side condition. *)
let iso_either_unit_opt (#a: eqtype) : iso (either a unit) (option a) = {
  i_f    = (fun (e: either a unit) -> Some (either_unit_opt #a e));
  i_g    = (fun (o: option a) -> Some (opt_either #a o));
  iso_fg = (fun (x: either a unit) (y: option a) -> lemma_opt_either_fg #a x y);
  iso_gf = (fun (y: option a) (x: either a unit) -> lemma_either_opt_gf #a y x);
}

(** [optional_v] — PAPER §5.1's `optional`: `c` or nothing, tagged [0x00] /
    [0x01] exactly as [sum_v] tags.

    **This is the one facet of the six that IS the `map_v`-with-`iso` step**
    F95 expected of all of them (F98, `spike-f98-optional.fst`):
    `optional c = map_ (sum c (pure ()))` collapsing [either a unit] to
    [option a].  Because that collapse has an inverse, the [iso]'s laws are
    reflexivity and no side condition survives — contrast [choice_v].

    @param c The codec for the present case.
    @returns A [codec_v2 (option a)]: [Some x] as `0x00 ++ enc x`, [None] as
      the single byte `0x01`. *)
let optional_v (#a: eqtype) (c: codec_v2 a) : codec_v2 (option a)
  = map_v (iso_either_unit_opt #a) (sum_v c (pure_v ()))


(* ══ 6. `choice` — disjointness as a `squash` PARAMETER (F101) ══════════ *)

(** [disjoint_v] — at most one arm encodes [x].

    **This replaces F98's [choice_ok], which was the WRONG condition.**  F98
    wrote `choice_ok c1 c2 = forall x. Some? (c1.enc x) \/ ~(Some? (c2.enc x))`,
    which is *disjunctive*: the left disjunct alone makes it true, so it holds
    when **both** codecs encode the same value — precisely the case [choice]
    cannot resolve.  (Measured model: `c1 = c2 = fun _ -> Some []`.)  Requiring
    it made the proof depend on an "absurdity" that is, in fact, false, so it
    never closed at any rlimit.

    @param c1 The first (dominating) arm.
    @param c2 The second arm.
    @param x The value to test.
    @returns The proposition "not both arms encode [x]". *)
let disjoint_v (#a: eqtype) (c1 c2: codec_v2 a) (x: a) : Tot prop
  = ~(Some? (c1.enc x) /\ Some? (c2.enc x))

(** [disjoint_all_v] — [disjoint_v] at every value: the [choice_v] precondition. *)
let disjoint_all_v (#a: eqtype) (c1 c2: codec_v2 a) : Tot prop
  = forall (y: a). disjoint_v c1 c2 y

(** [disjoint_right_v] — from the disjointness parameter and "the right arm
    encodes [x]", conclude "the left arm does not".

    The parameter is `squash`-ed on purpose: **a `prop` that NAMES a fact is
    opaque to SMT when it arrives as a hypothesis** (F101, six probes).  A
    `squash` is what makes it usable.  Do not "simplify" it to a plain `prop`. *)
let disjoint_right_v (#a: eqtype) (c1 c2: codec_v2 a) (x: a)
  (pf: squash (disjoint_all_v c1 c2))
  : Lemma (requires Some? (c2.enc x)) (ensures ~(Some? (c1.enc x)))
  = ()

(** [disjoint_left_v] — the mirror: from "the left arm encodes [x]", conclude
    "the right arm does not". *)
let disjoint_left_v (#a: eqtype) (c1 c2: codec_v2 a) (x: a)
  (pf: squash (disjoint_all_v c1 c2))
  : Lemma (requires Some? (c1.enc x)) (ensures ~(Some? (c2.enc x)))
  = ()

(** [choice_enc_v] — [c1] dominates: tag [0x00] when it encodes, else [0x01]
    through [c2], else nothing.  Matches the legacy [choice]'s dominance. *)
let choice_enc_v (#a: eqtype) (c1 c2: codec_v2 a) (x: a) : Tot (option byte_seq)
  = match c1.enc x with
    | Some e -> Some (Seq.cons 0x00uy e)
    | None -> (match c2.enc x with
               | Some e -> Some (Seq.cons 0x01uy e)
               | None -> None)

(** [choice_dec_v] — decode a tagged [sum_v] and forget the arm. *)
let choice_dec_v (#a: eqtype) (c1 c2: codec_v2 a) (s: byte_seq)
  : Tot (option (a & remainder s))
  = match sum_dec_v c1 c2 s with
    | None -> None
    | Some (Inl x, r) -> Some (x, r)
    | Some (Inr x, r) -> Some (x, r)

(** [choice_enc_v_01] — when only [c2] encodes [x], the encoder takes the
    [0x01] branch.  Trivial on its own; the *load-bearing* step
    ([lemma_choice_auto_01_v]) is the one that uses disjointness to show the
    [0x00] branch cannot have been taken. *)
let choice_enc_v_01 (#a: eqtype) (c1 c2: codec_v2 a) (x: a) (e: byte_seq)
  : Lemma (requires c1.enc x = None /\ c2.enc x = Some e)
          (ensures choice_enc_v c1 c2 x = Some (Seq.cons 0x01uy e))
  = ()

(** [lemma_choice_auto_01_v] — with disjointness, "the right arm encodes [x]"
    determines the tag: it must be [0x01].  This is exactly where F98's
    [choice_ok] failed and F101's [disjoint_all] succeeds. *)
let lemma_choice_auto_01_v (#a: eqtype) (c1 c2: codec_v2 a) (x: a) (e2: byte_seq)
  (pf: squash (disjoint_all_v c1 c2))
  : Lemma (requires c2.enc x = Some e2)
          (ensures choice_enc_v c1 c2 x = Some (Seq.cons 0x01uy e2))
  = match c1.enc x with
    | Some e1 -> disjoint_right_v c1 c2 x pf
    | None -> choice_enc_v_01 c1 c2 x e2

(** [choice_law_fwd_v] — forward law.  Needs no side condition: whichever arm
    produced [e], its own [law_fwd] recovers [x] under the matching tag. *)
let choice_law_fwd_v (#a: eqtype) (c1 c2: codec_v2 a) (x: a) (e: byte_seq) (r: byte_seq)
  : Lemma (requires choice_enc_v c1 c2 x = Some e)
          (ensures choice_dec_v c1 c2 (Seq.append e r) = Some (x, r))
  = match c1.enc x with
    | Some e1 ->
      c1.law_fwd x e1 r;
      lemma_head_of_cons_append_v 0x00uy e1 r;
      lemma_tail_of_cons_append_v 0x00uy e1 r
    | None ->
      (match c2.enc x with
       | Some e2 ->
         c2.law_fwd x e2 r;
         lemma_head_of_cons_append_v 0x01uy e2 r;
         lemma_tail_of_cons_append_v 0x01uy e2 r
       | None -> ())

(** [choice_law_bwd_v] — backward law.  The [0x00] branch follows whoever's
    decoder ran; the [0x01] branch needs [disjointness] to rule out the
    dominating arm, which is where the F98 attempt stalled. *)
let choice_law_bwd_v (#a: eqtype) (c1 c2: codec_v2 a)
  (pf: squash (disjoint_all_v c1 c2)) (s: byte_seq) (x: a) (r: remainder s)
  : Lemma (requires choice_dec_v c1 c2 s = Some (x, r))
          (ensures (exists (e: byte_seq). choice_enc_v c1 c2 x = Some e /\
                                         s == Seq.append e r))
  = if Seq.length s < 1 then ()
    else
      let tag = Seq.index s 0 in
      let rest = Seq.slice s 1 (Seq.length s) in
      if tag = 0x00uy then
        (match c1.dec rest with
         | Some (v1, r1) ->
           c1.law_bwd rest v1 r1;
           lemma_slice_recompose_v s;
           (match c1.enc v1 with
            | Some e1 ->
              Seq.append_assoc (Seq.create 1 0x00uy) e1 r;
              Classical.exists_intro
                (fun (e: byte_seq) -> choice_enc_v c1 c2 x = Some e /\
                                      s == Seq.append e r)
                (Seq.cons 0x00uy e1)
            | None -> ())
         | None -> ())
      else if tag = 0x01uy then
        (match c2.dec rest with
         | Some (v2, r2) ->
           c2.law_bwd rest v2 r2;
           lemma_choice_auto_01_v c1 c2 v2 (encf_v c2 v2) pf;
           lemma_slice_recompose_v s;
           (match c2.enc v2 with
            | Some e2 ->
              Seq.append_assoc (Seq.create 1 0x01uy) e2 r;
              Classical.exists_intro
                (fun (e: byte_seq) -> choice_enc_v c1 c2 x = Some e /\
                                      s == Seq.append e r)
                (Seq.cons 0x01uy e2)
            | None -> ())
         | None -> ())
      else ()

(** [choice_v] — PAPER §5.1's `<|>`: first-success alternative over a single
    type [a], where [c1] dominates.

    **The shape is F101's, decided and measured** (`spike-f100-choice-shape.fst`,
    0 admit, no [--z3rlimit]).  Disjointness arrives as a `squash` PARAMETER,
    so **no law carries a side condition** and `REQ-ISO-COMPOSES` is met, not
    bent — per F94's rule that a value-dependent property travels as a
    parameter.

    > **Cost, recorded:** every caller of [choice_v] now owes a
    > `disjoint_all_v` proof.  For disjoint pairs (`satisfy p` / `token`) that
    > is trivial; for overlapping ones it is impossible, and such a pair needs
    > a different combinator.  Do not assume it away.

    @param c1 The dominating arm.
    @param c2 The fallback arm.
    @param pf Squashed disjointness: no value is encoded by both arms.
    @returns A [codec_v2 a] that encodes with whichever arm can and decodes by
      tag. *)
let choice_v (#a: eqtype) (c1 c2: codec_v2 a) (pf: squash (disjoint_all_v c1 c2))
  : codec_v2 a = {
  enc     = choice_enc_v c1 c2;
  dec     = choice_dec_v c1 c2;
  wfcv    = (fun x -> c1.wfcv x || c2.wfcv x);
  rest_cond   = (fun _ -> True);
  rest_cond_v = (fun x r -> c1.rest_cond_v x r \/ c2.rest_cond_v x r);
  law_fwd = (fun x e r -> choice_law_fwd_v c1 c2 x e r);
  law_bwd = (fun s x r -> choice_law_bwd_v c1 c2 pf s x r);
}
