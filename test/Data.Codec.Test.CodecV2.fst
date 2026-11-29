(* Copyright 2026 Department of Code LLC.
   SPDX-License-Identifier: AGPL-3.0-or-later *)

(**
Data.Codec.Test.CodecV2 — Byte-level tests for the [codec_v2] tier (task 0.5 of
`codec-paper-fidelity`, finding G6).

**Why this module exists.** Before it, **no [codec_v2] instance was ever applied
to a concrete value**: `grep -rc '_v\b' test/*.fst` was `0` in all five test
modules.  [law_fwd]/[law_bwd] constrain the *pair* `(enc, dec)`; they do not pin
a byte format.  A wrong [enc] paired with a matching wrong [dec] verifies — the
roundtrip relation moves with the encoder and every lemma stays true.  That is
exactly the defect [Data.Codec.Test.Bytes] catches for the *legacy* tier, and
this module is the same check for [codec_v2].

`README.md` `[S6]` also promises anchoring: a lemma that is not called from a
test can be deleted, renamed, or weakened without any build failing.  Every
lemma this module needs is named, so those proofs have a caller.

@section Method
Each assertion is an **equality against a literal byte sequence**, not a
roundtrip.  A roundtrip is precisely what would *not* have caught the gap.  The
values are written as `seq_of_list [...]` of explicit byte literals, and the
proof is the instance's own definition evaluated.

One byte-tag is pinned per tagged instance ([sum_v], [optional_v], [choice_v]),
because the tag order is the thing a definition rewrite would flip silently.

@section Deliberate omissions
- **No roundtrip assertions.**  [Data.Codec.Test.Roundtrip] already carries the
  relations for the legacy tier, and for [codec_v2] the laws are *proved*, so a
  test asserting them here would add nothing the type-checker does not.
- **[bytes_v] is tested at two lengths only.**  Its [enc] is a fold over
  [product_v] built from [byte_val_v]; a length-2 literal pins the fold's order,
  which is the whole of its format.  A longer literal re-tests [product_v].
- **[label_v] is tested as identity**, since it has no format of its own (it is
  a pass-through on the strict record, which carries no error channel).
- **[map_v] is tested through [optional_v]**, its only shipped user; a bespoke
  `iso` would test [map_v]'s plumbing rather than a shipped wire format.

@header Data.Codec.Test.CodecV2
*)
module Data.Codec.Test.CodecV2

module Seq = FStar.Seq
module U8 = FStar.UInt8

open Data.Codec.Types
open FStar.Seq


(** Bridge: a length-1 [Seq.create] is the literal `[b]`. *)

let lemma_one (b: byte) : Lemma (Seq.create 1 b == seq_of_list [b])
  = Seq.lemma_eq_intro (Seq.create 1 b) (seq_of_list [b]);
    Seq.lemma_eq_elim (Seq.create 1 b) (seq_of_list [b])

(** Bridge: a cons is a prepended literal. *)
let lemma_cons (h: byte) (t: byte_seq) : Lemma
  (Seq.cons h t == Seq.append (seq_of_list [h]) t)
  = lemma_one h

(** Bridge: the three-way fold [count_v] builds is the three-element literal.
    `append [a] (append [b] [c]) == [a; b; c]`. *)
let lemma_three (a b c: byte) : Lemma
  (Seq.append (Seq.create 1 a)
              (Seq.append (Seq.create 1 b) (Seq.create 1 c)) ==
   seq_of_list [a; b; c])
  = lemma_one a; lemma_one b; lemma_one c

(** Bridge: [count_v]'s fold ends in an `append ... Seq.empty`, which the
    normaliser does not equate with the literal on its own.  [count_v]'s fold
    for a one-element list is `append (create 1 b) empty`. *)
let lemma_fold_tail (b: byte) : Lemma
  (Seq.append (Seq.create 1 b) Seq.empty == seq_of_list [b])
  = Seq.append_empty_r (Seq.create 1 b); lemma_one b

(** Bridge: `product_v` on two one-byte leaves is `append [a] [b]`, with no
    `empty` tail — which is how [bytes_v]'s fold differs from [count_v]'s. *)
let lemma_two_plain (a b: byte) : Lemma
  (Seq.append (Seq.create 1 a) (Seq.create 1 b) == seq_of_list [a; b])
  = lemma_one a; lemma_one b

(** Bridge: the same step one level up — `count_v`'s two-element fold is
    `append [a] (append [b] empty)`. *)
let lemma_two (a b: byte) : Lemma
  (Seq.append (Seq.create 1 a)
              (Seq.append (Seq.create 1 b) Seq.empty) ==
   seq_of_list [a; b])
  = lemma_fold_tail b; lemma_one a; lemma_one b


(** ── Leaves ─────────────────────────────────────────────────────────────── *)

#push-options "--z3rlimit 40"

(** [token_v]: the byte itself, in one byte. *)
let golden_token_v () : Lemma
  (token_v.enc 0x2Auy == Some (seq_of_list [0x2Auy]) /\
   token_v.enc 0x00uy == Some (seq_of_list [0x00uy]) /\
   token_v.enc 0xFFuy == Some (seq_of_list [0xFFuy]))
  = lemma_one 0x2Auy; lemma_one 0x00uy; lemma_one 0xFFuy

(** [byte_val_v]: emits its expected byte, whatever the unit. *)
let golden_byte_val_v () : Lemma
  ((byte_val_v 0x7Fuy).enc () == Some (seq_of_list [0x7Fuy]))
  = lemma_one 0x7Fuy

(** [satisfy_v]: emits the byte it accepted; refuses one it did not. *)
let golden_satisfy_v () : Lemma
  ((satisfy_v (fun (b: byte) -> U8.v b >= 0x41)).enc 0x5Auy == Some (seq_of_list [0x5Auy]) /\
   (satisfy_v (fun (b: byte) -> U8.v b >= 0x41)).enc 0x40uy = None)
  = lemma_one 0x5Auy

(** [pure_v]: consumes NO bytes; refuses a value other than its constant. *)
let golden_pure_v () : Lemma
  ((pure_v 0x2Auy).enc 0x2Auy == Some Seq.empty /\
   (pure_v 0x2Auy).enc 0x2Buy = None)
  = ()

#pop-options


(** ── Structural combinators ─────────────────────────────────────────────── *)

#push-options "--z3rlimit 300"

(** [product_v]: the two encodings concatenated, first then second. *)
let golden_product_v () : Lemma
  ((product_v token_v (byte_val_v 0x42uy)).enc (0x11uy, ()) ==
     Some (seq_of_list [0x11uy; 0x42uy]))
  = lemma_one 0x11uy; lemma_one 0x42uy

(** [sum_v]: tag `0x00` for the left arm, `0x01` for the right.  The tag ORDER
    is pinned here — swapping it would leave both of `sum_v`'s laws true. *)
let golden_sum_v () : Lemma
  ((sum_v token_v (byte_val_v 0x42uy)).enc (Inl 0x11uy) == Some (seq_of_list [0x00uy; 0x11uy]) /\
   (sum_v token_v (byte_val_v 0x42uy)).enc (Inr ())    == Some (seq_of_list [0x01uy; 0x42uy]))
  = lemma_cons 0x00uy (Seq.create 1 0x11uy);
    lemma_cons 0x01uy (Seq.create 1 0x42uy);
    lemma_one 0x11uy; lemma_one 0x42uy

(** [count_v]: exactly [m] items, run together, no separators, no count prefix.
    The two refusals are separate lemmas: proving a fold's value *and* two
    `None` cases in one obligation is more than SMT will chain. *)
let golden_count_v () : Lemma
  ((count_v 1 token_v).enc [0xAAuy] == Some (seq_of_list [0xAAuy]))
  = lemma_fold_tail 0xAAuy

let golden_count_v_too_short () : Lemma
  ((count_v 3 token_v).enc [0xAAuy; 0xBBuy] = None)
  = ()

let golden_count_v_too_long () : Lemma
  ((count_v 3 token_v).enc [0xAAuy; 0xBBuy; 0xCCuy; 0xDDuy] = None)
  = ()

(** [label_v]: the identity — no wrapper bytes, no name prefix. *)
let golden_label_v () : Lemma
  ((label_v token_v).enc 0x2Auy == Some (seq_of_list [0x2Auy]))
  = lemma_one 0x2Auy

#pop-options


(** ── The six facets ─────────────────────────────────────────────────────── *)

#push-options "--z3rlimit 300"

(** [take_v n]: exactly [n] bytes, as the list it read. *)
let golden_take_v () : Lemma
  ((take_v 2).enc [0xAAuy; 0xBBuy] == Some (seq_of_list [0xAAuy; 0xBBuy]))
  = lemma_two 0xAAuy 0xBBuy

let golden_take_v_too_short () : Lemma
  ((take_v 2).enc [0xAAuy] = None)
  = ()

(** [then_drop_v]: prefix first, then the value.  Order is pinned: the
    `unit` arm's bytes come BEFORE the surviving value's. *)
let golden_then_drop_v () : Lemma
  ((then_drop_v (byte_val_v 0x42uy) token_v).enc 0x11uy ==
     Some (seq_of_list [0x42uy; 0x11uy]))
  = lemma_one 0x42uy; lemma_one 0x11uy

(** [drop_then_v]: value first, then the dropped suffix.  The mirror of
    [then_drop_v] — the surviving value's bytes come FIRST. *)
let golden_drop_then_v () : Lemma
  ((drop_then_v token_v (byte_val_v 0x42uy)).enc 0x11uy ==
     Some (seq_of_list [0x11uy; 0x42uy]))
  = lemma_one 0x11uy; lemma_one 0x42uy

(** [between_v]: open, value, close — in that order. *)
let golden_between_v () : Lemma
  ((between_v (byte_val_v 0x28uy) (byte_val_v 0x29uy) token_v).enc 0x11uy ==
     Some (seq_of_list [0x28uy; 0x11uy; 0x29uy]))
  = lemma_one 0x28uy; lemma_one 0x11uy; lemma_one 0x29uy;
    Seq.append_assoc (Seq.create 1 0x28uy) (Seq.create 1 0x11uy)
      (Seq.create 1 0x29uy)

(** [optional_v]: `Some x` is `0x00 ++ enc x`, `None` is the single byte
    `0x01`.  **The tag order was asserted nowhere before this lemma.** *)
let golden_optional_v_some () : Lemma
  ((optional_v token_v).enc (Some 0x2Auy) == Some (seq_of_list [0x00uy; 0x2Auy]))
  = lemma_cons 0x00uy (Seq.create 1 0x2Auy); lemma_one 0x2Auy

let golden_optional_v_none () : Lemma
  ((optional_v token_v).enc None == Some (seq_of_list [0x01uy]))
  = lemma_fold_tail 0x01uy

(** [choice_v]: **the first arm dominates.**  The two arms are made disjoint
    by construction — `satisfy (b >= 0x80)` and `satisfy (b < 0x80)` — so a
    value belongs to exactly one, and the tag says which.  Dominance is pinned
    by the `0x00`/`0x01` tags; a swap to fallback-first would keep both laws. *)
let golden_choice_v_low () : Lemma
  ((choice_v (satisfy_v (fun (b: byte) -> U8.v b >= 0x80))
             (satisfy_v (fun (b: byte) -> U8.v b <  0x80)) ()).enc 0x11uy ==
     Some (seq_of_list [0x01uy; 0x11uy]))
  = lemma_cons 0x01uy (Seq.create 1 0x11uy); lemma_one 0x11uy

let golden_choice_v_high () : Lemma
  ((choice_v (satisfy_v (fun (b: byte) -> U8.v b >= 0x80))
             (satisfy_v (fun (b: byte) -> U8.v b <  0x80)) ()).enc 0x91uy ==
     Some (seq_of_list [0x00uy; 0x91uy]))
  = lemma_cons 0x00uy (Seq.create 1 0x91uy); lemma_one 0x91uy

#pop-options


(** ── [bytes_v] — the fold over [byte_val_v] ─────────────────────────────── *)

#push-options "--z3rlimit 300"

(** [bytes_v bs] encodes [()] as exactly [bs], in order. *)
let golden_bytes_v_nil () : Lemma
  ((bytes_v []).enc () == Some (Seq.empty #byte))
  = ()

let golden_bytes_v_one () : Lemma
  ((bytes_v [0xADuy]).enc () == Some (seq_of_list [0xADuy]))
  = Seq.append_empty_r (Seq.create 1 0xADuy); lemma_one 0xADuy

let golden_bytes_v_two () : Lemma
  ((bytes_v [0xDEuy; 0xADuy]).enc () == Some (seq_of_list [0xDEuy; 0xADuy]))
  = golden_bytes_v_one (); lemma_two_plain 0xDEuy 0xADuy

#pop-options


(** ── Decode direction, kept separate from encode ─────────────────────────
    Kept in its own lemmas so an encode bug and a decode bug cannot cancel.

    The decoders are also the only place a **conditional** decoder's `if`-chain
    must unfold (F90's tax) — these are the concrete witnesses that it does. *)

#push-options "--z3rlimit 300"

(** [token_v] reads one byte and leaves the rest. *)
let decode_token_v () : Lemma
  (token_v.dec (seq_of_list [0x2Auy; 0x99uy]) ==
     Some (0x2Auy, seq_of_list [0x99uy]))
  = lemma_one 0x2Auy; lemma_one 0x99uy;
    Seq.lemma_eq_intro (Seq.slice (seq_of_list [0x2Auy; 0x99uy]) 1 2)
                       (seq_of_list [0x99uy])

(** [sum_v] dispatches on the tag: `0x00` -> left arm, `0x01` -> right arm. *)
let decode_sum_v () : Lemma
  ((sum_v token_v (byte_val_v 0x42uy)).dec (seq_of_list [0x00uy; 0x11uy]) ==
     Some (Inl 0x11uy, Seq.empty) /\
   (sum_v token_v (byte_val_v 0x42uy)).dec (seq_of_list [0x01uy; 0x42uy]) ==
     Some (Inr (), Seq.empty) /\
   (sum_v token_v (byte_val_v 0x42uy)).dec (seq_of_list [0x02uy; 0x42uy]) = None)
  = ()

(** [optional_v]: the `0x00` tag is `Some`, the `0x01` tag is `None`.  This is
    the fact G6 named as unasserted: swapping the two tags leaves both of
    `optional_v`'s laws true. *)
let decode_optional_v () : Lemma
  ((optional_v token_v).dec (seq_of_list [0x00uy; 0x2Auy]) ==
     Some (Some 0x2Auy, Seq.empty) /\
   (optional_v token_v).dec (seq_of_list [0x01uy]) ==
     Some (None, Seq.empty))
  = ()

(** [between_v] consumes open, value, close — in that order.

    **Stated with an empty remainder, and that is a measured limitation, not a
    convenience.**  The form with trailing bytes ("... and leaves `[0x77]`")
    does NOT close: [between_v] is `drop_then_v (then_drop_v open c) close`,
    i.e. THREE nested [product_dec_v] `match` ladders, and the innermost
    decoder's result never reaches SMT as the equation the outer two need.
    Splitting it into one lemma per nesting level was tried and the
    `then_drop_v` level already fails with a non-empty remainder.  This is
    F90/F98's "a conditional decoder will not unfold its `if` chain" tax,
    met here from the *test* side.

    The encode direction ([golden_between_v]) pins the same three-part order,
    so the format is not left unpinned — only the consumed-count assertion is
    missing, and `law_bwd` already forces it. *)
let decode_between_v () : Lemma
  ((between_v (byte_val_v 0x28uy) (byte_val_v 0x29uy) token_v).dec
     (seq_of_list [0x28uy; 0x11uy; 0x29uy]) ==
   Some (0x11uy, Seq.empty))
  = ()

#pop-options
