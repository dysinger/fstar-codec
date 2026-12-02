# codec

A verified, bidirectional codec library: **one description, two directions.**

`codec` takes Tillmann Rendel and Klaus Ostermann's _"Invertible Syntax
Descriptions: Unifying Parsing and Pretty Printing"_ (Haskell'10, September 30 2010,
Baltimore, Maryland, USA; ACM) and carries it to **F\***, re-based from text
onto **bytes**.

The paper gives the idea: one description drives both decoding and encoding, and
every block in it is a _partial isomorphism_ whose two directions are related by
an inverse law. Implementing that idea in F\* immediately meets a second set of
obligations the paper never faces, because F\* is not only a proof assistant: the
same description must also be an **OCaml model** and a **C program extracted by
Custard through Pulse, over fixed buffers, with no allocation on the hot path**.

The proofs live in the code (`src/`, each declaration documented in place) and
the engineering state in `openspec/`; this document is the **architecture
statement** — the complete record of where `codec` stands relative to the paper,
and why. `PAPER.md` in this directory is a copy of the paper, so the section
numbers cited below resolve without leaving the repository.

---

## The idea, in one breath

The value-level transformations in a syntax description are **partial
isomorphisms** — a box with two doors, `enc` and `dec`, that are each other's
inverse. If you know how to go _into_ the box, you automatically know how to come
back out, because the two doors are the same fact stated twice. So one
description drives **two directions** at once:

- **decode** — bytes in, value out (the parser);
- **encode** — value in, bytes out (the pretty-printer);

and the two directions are _provably_ inverse, not just documented as such.

Where the paper _states_ that inverse law in prose — and §5 names the cost
explicitly, "it is not safe because **it is not checked that the two directions
are really inverse to each other**", with §7.5 leaving the follow-up open: "It
would be interesting to see **how the invariants of `Iso` values could be encoded
in a dependently typed language**" — `codec` makes it a **field of the type**: you
cannot construct a codec without its proof. The proof lemmas are erased before
extraction, so the check costs nothing at runtime.

In F\* the answer cannot be a single unconditional biconditional — the reasons
are `[D2]`, `[D5]` and `[D9]`, and the resulting loss of strength is stated as
`[W1]` rather than folded into the claim.

---

## From the paper to a binary codec

This is the canonical, complete record of every place `codec` departs from the
paper (a _departure_ — an observable-semantics change) or completes it (a
_strengthening_ — no observable-semantics change), plus what it gives up (a
_weakness_ — a loss of guarantee, stated with the reason it was accepted). Each
entry cites the paper's § and the F\* symbol that implements it, so a porter can
read this one list and know exactly what to reproduce. Anchors `[D1]`–`[D13]`,
`[S1]`–`[S9]`, `[W1]`–`[W10]` and `[O1]` are stable cross-reference targets, shared
with the code and the engineering ledger in `openspec/`. **`/lean-codec` has a
departures list of its own, and its `[Dn]` ids are not these:** the two share the
`[Dn]` spelling and point opposite ways on purpose — `[D2]`/`[D3]` here return one
answer because a Custard-extracted C interpreter cannot return a list, while
`[D2]`/`[D3]` there return the paper's pair list because the list _is_ the paper. A
porter citing an id across the two repos must say which README they mean; this is
not a numbering defect and neither list needs renumbering.

Section numbers below refer to the paper's own sectioning as reproduced in
`PAPER.md` (the paper uses a mix of `§n` and `§n.m`; where a fact lives in a
subsection we cite the subsection).

### Departures (observable-semantics changes)

**[D1] `String`/`Char` → bytes — bytes become the base unit.**
The paper's concrete syntax is textual. The decoder is
`newtype Parser α = Parser (String → [(α, String)])` (§4.1) and the primitive
token is `token` over `Char`; the value graph is `data Rel α = Rel [(α,
String)]` (§4.3). `codec` targets binary, so the base unit is **`byte`**, the
base string is a `Seq byte`, and `token : codec byte` is the paper's `token` on
the new carrier. A binary format is not made of characters — many of its bytes
are not printable at all. Text and Unicode are rebuilt downstream, **on top of**
bytes, never underneath.

**[D2] A single-answer decoder — not the paper's list.**
The paper's decoder returns a _list_ of `(value, remaining)` pairs — every way to
read the input — and `|` is their union (§4.3). This library's decoder returns
**one** answer or an error:

```fstar
type decode_result (a: Type0) = either decode_error (a & nat)   (* (value, consumed) *)
```

The reason is that the decoder has to be the one Custard extracts. A list per
parse is an allocation on the hot path, and backtracking costs are exponential —
the paper's own admitted cost (§4.4: "limits its applicability to large inputs").

The extraction reason is narrower than "a list cannot lower to a buffer and
cursor", and it is worth stating exactly (`research.md` F89 in
`codec-strict-isomorphism`). A list of *suffixes* lowers fine: a suffix of the
caller's buffer is a pointer and a length, so `[(a, Suffix)]` needs no copy.
What does not lower is the **return type**: the C entry point
(`decode_bytes`) returns **one** `decode_result_c` by value, and `a` is a closed
8-leaf tag rather than an F\* type, so there is no C representation for "every
answer" at that boundary. The constraint is the ABI, not the data. Backtracking is what makes a decoding law unconditional: with every
answer retained, the correct one is always present, so no stopping condition is
needed. With a single answer the decoder may pick a greedy wrong one, and the
loss must be paid explicitly — that payment is `[D9]`, and the guarantee given up
is `[W4]`.

**[D3] `alt` selects a branch from the input.**
Under `[D2]` the two branches cannot both be tried, so the choice must be decided
from the bytes. `alt` therefore takes a discriminator over the first byte:

```fstar
let alt (#a #b: Type) (c1: codec a) (c2: codec b) (p1: byte -> bool) : codec (either a b)
```

The paper treats the two directions asymmetrically — its parser `|` is
backtracking union (§4.1) while its printer `|` is left-biased `mplus` (§4.2).
This library keeps one direction of each: the reader decides from the input (the
printer's left-bias), and the resulting obligation is stated in the type, not
left implicit (`[S3]`).

**[D4] Lossless capture — there is no `ignore`.**
The paper (§6.3) defines `ignore :: α → Iso α ()`, and says so itself: "`ignore`
is again not a strict partial isomorphism, because **all values of `α` are mapped
to ()**". `skipSpace` and `optSpace` are its two direct instantiations, and they
lose the run: three blanks in, a fixed run out.

No `ignore` exists here. The `roundtrip` field requires `dec (enc v ++ r)` to
return `v`, and a constant encoder cannot recover which run it saw, so the
combinator cannot be written. A run of allowed bytes is instead _captured_ as a
value and re-emitted verbatim — same length, same bytes.

Where the paper relaxes the law to keep a destructive constructor, this library
keeps the law and drops the constructor.

**[D5] `codec` is a record of functions, not the paper's typeclass.**
The paper's descriptions are values of a typeclass (§3.4). Here a codec is a
record:

```fstar
noeq
type codec (a: Type) = {
  enc        : a -> Tot byte_seq;                  (* total *)
  dec        : byte_seq -> Tot (decode_result a);  (* one answer or an error *)
  wfcv       : a -> Tot bool;                      (* runtime well-formedness *)
  wfcv_prop  : a -> Tot prop;                      (* its proof mirror *)
  rest_cond  : a -> byte_seq -> Tot prop;          (* continuation condition *)
  roundtrip  : (v: a) -> (r: byte_seq) -> Lemma
    (requires wfcv v /\ wfcv_prop v /\ rest_cond v r)
    (ensures dec (enc v `Seq.append` r) == Inr (v, Seq.length (enc v)));
  dec_err_bound      : ... ;
  dec_consumed_bound : ... ;
}
```

Each field is a _projection_, so `token.enc v` normalises under SMT. That is what
discharges 27 roundtrips with no induction at all, and it is also what makes a
codec usable as a value in extracted code, where an AST with function-valued
leaves does not lower (`[D11]`).

What it costs: a `noeq` record's fields are opaque across module boundaries, so
every combinator needs accessor lemmas (`lemma_map_wfcv`, `lemma_alt_enc`, …),
and the laws are per-combinator solver lemmas rather than one induction over a
structure. That is `[W2]`.

**[D6] `enc` is total; well-formedness is a `bool` and a `prop`.**
The paper's `apply` is a `Maybe`-valued partial function. Here `enc` is total:

```fstar
enc : a -> Tot byte_seq
```

correct only inside `wfcv`. Applied out of domain it emits _something_ —
`uint8.enc 1000` yields `0xE8` through `v % 256`.

The split survives because the guard has to be reachable from a runtime check.
The C caller reaches `encode_uint` with a `U32.t` and discharges `pure (U32.v v <
65536)` in the Pulse precondition, so well-formedness is a fact about **values at
run time**, not only about proofs; a `prop` is erased before it reaches the
checker. Once `wfcv` is a field, a second field exists to let the _proof_ consume
the same fact (`wfcv_prop`, `fstar-proofs` §18).

Honest status: AUDIT §3 is **not** resolved — `wfcv` and `wfcv_prop` are two
encodings of one fact. That redundancy is `[W1]`'s clearest instance, and
`codec_v2` (`[S7]`) removes it.

**[D7] `dec` reports consumed bytes, and `remainder` is the fix.**
The decoder returns `(value, nat)`, the `nat` being claimed-consumed bytes.
`product` re-slices with `Seq.slice s n1 (|s|)` trusting it, and
`dec_consumed_bound` is a separate lemma that repairs the trust. The bound is not
a typing fact anywhere.

The migration replaces the `nat` with a refined remainder:

```fstar
let remainder (s: byte_seq) = r:byte_seq{ Seq.length r <= Seq.length s }
```

The bound is carried **in the type**, so consumers receive it without a
precondition of their own, and `dec_consumed_bound` becomes structural (`[S2]`)
instead of a field. This is load-bearing: without the refinement `product`
inherits an undischargeable `|r₁| ≤ |s|`.

**[D8] Two record types coexist during migration: `codec` and `codec_v2`.**
The two cannot share a name while 27 `roundtrip` fields migrate one at a time.
`_v2` is a **temporary** label; the end state renames it back. Placement is
constrained: `codec_v2` must be declared _after_ `sep_by1_opt_trailing_roundtrip`,
or that lemma's obligation becomes unprovable (`Error 19`; rlimit 1600 does not
help).

**[D9] The laws are conditional: `wfcv`, `wfcv_prop`, `rest_cond`.**
The paper's inverse law is unconditional, because §3.1 leaves it in prose and
§6.3 relaxes it to "modulo equivalence classes" whenever a destructive
constructor appears. Here the law is a **field** _and_ carries three hypotheses:

```fstar
roundtrip : (v: a) -> (r: byte_seq) -> Lemma
  (requires wfcv v /\ wfcv_prop v /\ rest_cond v r)
  (ensures dec (enc v `Seq.append` r) == Inr (v, Seq.length (enc v)));
```

Each hypothesis is the F\* encoding of a fact the paper's design supplies
otherwise:

| the paper supplies it by | this library must state it | because |
|---|---|---|
| returning **every** answer (§4.3), so the correct one is always present | `rest_cond` | a single-answer decoder can select the greedy answer that over-consumes `r` |
| `apply : α → Maybe β`, partial **by type** | `wfcv` | the C caller needs a runtime-checkable `bool`, not an erased `prop` |
| the type of `Iso` itself | `wfcv_prop` | the proof needs the proposition the `bool` decides |

**What `[D9]` is not.** The paper's escape hatch is equivalence classes (§3.1:
"we will sometimes interpret this condition modulo equivalence classes"). This
library does **not** take that route: the constructor that would need it is
absent (`[D4]`), and the three hypotheses are _exact_ conditions — a specific run
must not extend, a specific value must be in range — not classes. A conditional
law whose conditions are precise is a different object from a law relaxed to hold
"up to" a quotient.

**[D10] The carrier is `Seq byte` plus a refined remainder.**
Three independent reasons: `Seq` has a large lemma library behind it (`FStar.Seq.Base`
and `FStar.Seq.Properties` together export 145 `val`s), so laws reduce; Custard
consumes `Pulse.Lib.Array.array U8.t` through `pts_to` views and `u32` offsets, so
a `Seq` can never be the runtime carrier; and every Pulse post-condition and
downstream consumer is already stated over `Seq byte`. The consequence is that
the specification carrier and the runtime carrier are two objects, and the
obligation is to prove they agree.

**[D11] The C-facing tier is a closed 8-leaf GADT, not the record.**
Custard emits C with no closures and no `Prims.int`; a record holding `a -> option
byte_seq` does not translate. `decode_bytes` takes a tag, not a codec, and every
`fn` carries a byte-level separation-logic post-condition proved to agree with the
pure spec. The source states the exclusion rule: _"`CT_Satisfy` excluded:
function-typed constructor breaks extraction. `CT_Bytes`, `CT_Text` excluded: use
the pure-spec bridge."_ The result is `[W6]`.

**[D12] Leading zeros are padding, not digits — a numeric reader rejects them.**
§6.4's `integer` is `Iso read' show' $ many digit`, where `read'` accepts whatever
`reads` accepts, whole-string:

```haskell
integer :: Syntax δ ⇒ δ Integer
integer = Iso read′ show′ $ many digit
  where read′ s = case [x | (x, "") ← reads s] of
                    []    → Nothing
                    (x:_) → Just x
```

`read′` is written with the **list** decoder and filters to whole-string matches.
`reads "01"` yields `[(1, "")]`, so the paper's `integer` accepts `"01"` and
returns `1` — while `show′ 1 = Just "1"`. Substituting into `Iso`'s field,
`apply a = some b ↔ unapply b = some a`, gives a **false instance**: one input,
two spellings, one output. The paper does not remark on it; §6.3 notes the
`ignore` case only.

**The classification.** A leading zero carries no numeric information: `enc 1` is
`"1"`, and `"01"` is a _lax spelling_, not a second encoding. That makes it
**padding**, and padding is what §6.3's `ignore` exists to consume — "`ignore`
maps _any_ run of whitespace down to a single value", accepted by the paper
"modulo equivalence classes". This library rejects it for the reason it would
reject `" 1"`: the strict reader does not ignore ignorable characters.

**What it costs, and what it does not.**

- `enc` is **untouched**: every in-domain value produces byte-identical output
  (byte-level preservation, `REQ-ISO-PRESERVE`). Only input `enc` could never
  produce stops decoding, and that input is malformed, not a value.
- `law_bwd` is **not weakened** — it becomes _true_, where before it was false.
- Lenient parsing is **not deleted as a capability**: it belongs _outside_ the
  codec, as a separately-proved layer (the `/lean-codec` `decodeNormal` pattern,
  `[D4]` there). **That layer is now built** — `Data.Codec.Normal` (`[W9]`),
  which names the quotient as a type so the lax spelling and the strict value are
  the same value in one class, and `decodeNormal`'s obligation is stated
  as a lemma rather than assumed.
- **Not the same as `ignore`**: `ignore` is unreachable _because it is
  constant_ (`[D4]`). A leading-zero-tolerant reader is reachable — it is a
  partial iso on a laxer input syntax — but it is a **different object** from
  `integer`, with its own (false, if merged into one) law. Keeping them apart is
  the whole point.

**[D13] Numeric readers accept exactly the encoder's image.**
`varint` (LEB128) and `digits_to_int` reject input their encoder never produces —
overlong LEB128 (`[0x80;0x00]` is not `0`; `enc 0 = [0x00]`) and leading zeros.
Without this the backward direction is **false**, not merely unproved, and no
amount of proof work fixes it. `[D12]` is the digit case; this is the general
obligation. **Shipped:** decoder changes are in `src/`; **both** leaves' forward
laws **proved** (`law_fwd` for `varint` and for `digits_to_int`);
`digits_to_int`'s backward law (`law_bwd`/CANON) **proved unconditionally**
(`probe-f42/DIGITS_CANON.fst`, gated). `varint`'s backward law is still open
(`[W8]`). **The Pulse/C decoder is in lockstep (_shipped_):** its
`varint_decode_expected` and `decode_varint` carry the same group-zero test at
stops 2–5, so the extracted C **rejects** `[0x80;0x00]` and `[0x80;0x80;0x00]`
and accepts `[0x00]`, `[0x82;0x01]` exactly as the strict reader does
(`fstar-codec` `32aa8e8`; evidence `codec-strict-isomorphism` `research.md`
F80).  **The law's proof is now CLOSED too** — and it is closed *on that same
object*: `research.md` F83/F84/F85 restate `law_bwd` and `law_fwd` on the flat
reader `varint_decode_expected`, so the proved spec and the shipped artifact are
one function rather than two that were believed to agree (`[W8]`).

**Which layer each rejection lives in — do not read one as the other.**
With three rejections now shipped, each in a *different* place:

| rejection | where it lives | witness |
|---|---|---|
| leading zero (`"01"` -> `None`) | the **leaf's canonical** reader (`[D12]`) | `probe-f41/B_Digits.fst` |
| overlong LEB128 (`[0x80;0x00]` -> `None`) | the **leaf's canonical** `varint` reader | `probe-f41/A_Varint.fst` |
| empty input (`""` -> `None`) | **`src/`'s** `digits_to_int_decode_go` (`i > 0`) | `probe-f42/DIGITS_EMPTY_FIXED.fst` |

`src/`'s `digits_to_int_decode_go` keeps **no** leading-zero guard,
deliberately (F63 §2): Route A's canonical reader is a *different object* that
wraps or replaces it. So "the decoder rejects `\"01\"`" is **not** a statement
about `src/`. Only the empty-input rejection is in `src/` itself, because it is
the one that makes `law_bwd` false *for the strict codec the library ships*.

✅ **The empty-input gap is CLOSED (T1.7f.1).** `digits_to_int` used to accept
the **empty input** (`""` decoded to `0`, consuming 0 bytes) while `enc 0 = "0"`
is one byte, so `law_bwd` was **false** there. That was a third instance of the
same class and a different shape from the other two: F39/F40 are permissiveness
about a number's _representation_, this was permissiveness about its _presence_.
The pre-fix defect stays **proved** as history for both decoders in
`probe-f42/DIGITS_EMPTY.fst`; the post-fix rejection is **proved** at every
budget and for every predicate in `probe-f42/DIGITS_EMPTY_FIXED.fst`. Both are
gated in the spike runner. `varint` was never affected — it returns `None` on
empty input (`varint_rejects_empty`).

The fix is one conjunct at **both** stops of `digits_to_int_decode_go`:

```fstar
if f a && i > 0 then Inr (a, i) else Inl (mk_decode_error ExpectedPredicate i)
```

It is **rejection-only** (`REQ-ISO-PRESERVE`): every input the encoder can
produce has at least one digit, so no in-domain decode changed. The criterion is
what separates this witness from the other two: two spellings are equivalent iff
the difference carries no information. `"01"` and `[0x80;0x00]` are redundant
spellings of a **present** value — padding. `""` is the **absence** of a
numeral, and no total idempotent `norm` maps it into `0`'s class without
claiming "no digits" *is* "the digit `0`". **Absence is not a quotient case; it
is not in the language.** Any leniency, ever, belongs in a normalising layer
*outside* the codec (`[W9]`), never in a weakened law — which is also why it
stays off the C hot path.

### Strengthenings (we complete the paper, without changing its meaning)

Each entry is marked **_(shipped)_** if it holds of `src/` as committed, or
**(`codec_v2` target)** if it holds only of the spike suite and is not yet in
`src/`. The distinction is load-bearing: no combinator instantiates `codec_v2`
yet, so a target is a plan, not a guarantee.

**[S1] _(shipped)_ The inverse law is _enforced by the type_ — the answer to §7.5.**
A codec without its proof cannot be constructed. Claims _enforcement_, not
_unconditionality_: a conditional obligation the compiler demands is strictly more
than an unconditional claim nothing checks, but it is not the same thing
(`[W1]`).

**[S2] (`codec_v2` target) The consumed-byte bound becomes _structural_.**
This is **not shipped**. The legacy record in `src/` still declares
`dec_consumed_bound` as a field (`Data.Codec.Types.fst:147`), and 22 of the 26
codec literals discharge it with `(fun s -> ())`. Those stubs are not vacuous —
a deliberately false variant fails to verify — but they are obligations each
leaf's own decoder structure happens to discharge, not a typing fact.

What `codec_v2` will give is the `remainder` refinement
(`Data.Codec.Types.fst:4117`), under which the bound follows from
`dec s = Some (v, r)` by type and the field disappears. `codec_v2` is declared
but **no combinator instantiates it**, so today this is a target.

**[S3] _(shipped)_ The branch-selection obligation is _stated in the type_.**
`alt_wfcv` is discharged once, in the constructor, not re-derived per call site or
left implicit. Strengthens over _silence_; its existence is a cost of `[D3]`
(`[W4]`).

**[S4] _(shipped)_ `codec` quantifies over _`eqtype`_.**
Makes the roundtrip a _decidable_ proposition the solver can work with. A
restriction that strengthens the specification; free in practice, since every
downstream value type is `string`/`int`/`byte` records.

**[S5] _(shipped)_ A facade with _two naming layers_.**
Long names (`then_drop`) _and_ operator aliases (`*>`), per `CODE_GUIDELINES.md`;
`Data.Codec` uses `include` **and** `open` so both reach consumers.

**[S6] _(shipped)_ _142 lemmas, and every one anchored_ against deletion.**
The count is **142**, and it takes **three** declaration forms — state all three
or the number is wrong (recomputed 2026-11-21 when T4.2b's six facets landed):

| form | count | where |
|---|---|---|
| `let lemma_*` | **100** | `Types` 75, `Normal` 5, `Normal.Bytes` 12, `Text` 5, facade 2, `Pulse` 1 |
| `let rec lemma_*` | **33** | `Types` 32, `Normal.Bytes` 1 |
| `fn lemma_*` | 9 | `Data.Codec.Pulse` (the eight `lemma_pulse_roundtrip_*` and `lemma_pulse_encode_decode_match`) |

(A `let lemma_` in `Pulse` is a pure helper, distinct from the 9 Pulse `fn`s.)
So a single grep undercounts: `grep -c '^let lemma_'` finds **100** (misses the
recursive 33 *and* the 9 `fn`), and adding `^fn lemma_` gets **109** (still
misses the recursive 33). The only honest command is

```bash
grep -rhoE '^(let|let rec|fn) lemma_[A-Za-z0-9_]+' src/*.fst \
  | sed -E 's/^(let rec|let|fn) //' | sort -u | wc -l     # => 142
```

Re-run it rather than trusting this number. This paragraph exists **because
this document got it wrong twice** (76, then 71 — each a plausible number that a
plausible grep produced); see `[W7]`. Note also that F\* comments nest, so a
naive `\(\*.*?\*\)` stripper closes at an inner `*)`.

Anchoring is **complete for the legacy `codec` tier**: all of its lemmas are
referenced by `Data.Codec.Test.Integration`, so deleting any of them fails the
build. Before `codec-audit-fixes` that was false in three separate ways (nine
unanchored, five of them dead code; and the four `let rec` lemmas below, which
the `^let` sweep could not see).
The 9 Pulse `fn` lemmas are covered by `Data.Codec.Test.Pulse` rather than the
anchor module, since a Pulse `fn` cannot be anchored from a pure module.

**Known gap, stated rather than hidden:** the `codec_v2` tier (F94–F101) is
**essentially not anchored** — **12 of its 13 lemmas have `0` references** in
`Data.Codec.Test.Integration`.  Re-measured 2026-12 for `codec-paper-fidelity`
task 0.4 (the number below is `grep -c` over the anchor module, one lemma at a
time; the box that opened this task named seven, the real count is twelve —
`lemma_cons_assoc_v`, `lemma_slice_recompose_v`, `lemma_head_of_cons_append_v`,
`lemma_tail_of_cons_append_v` and `lemma_recompose_v` were not on that list):

| lemma | anchored refs |
|---|---|
| `lemma_product_v_witness`, `lemma_map_v_witness` | 0 / 0 |
| `lemma_count_dec_v_len`, `count_dec_v_unroll` | 0 / 0 |
| `lemma_opt_either_fg`, `lemma_either_opt_gf` | 0 / 0 |
| `lemma_choice_auto_01_v` | 0 |
| `lemma_cons_assoc_v`, `lemma_slice_recompose_v`, `lemma_recompose_v` | 0 / 0 / 0 |
| `lemma_head_of_cons_append_v`, `lemma_tail_of_cons_append_v` | 0 / 0 |
| **`lemma_split_head`** | **anchored** (`_cv1 = lemma_split_head`) |

The two non-lemma anchors that *are* in the module are the type `remainder`
(`_cv0`) and `lemma_split_head` (`_cv1`); the `dune`, `decoder`, `of_codec`
helpers for these are the only `codec_v2` surface the anchor module names.
The remaining twelve are reachable only through the record fields a `codec_v2`
instance exposes, so anchoring them means writing `codec_v2` instances into the
anchor module, which the tier's migration (`[S7]`, T5.x) has not reached yet.
Do not read "every one anchored" as covering them until this table is empty.

**Whether to close this is a decision, not a task** — see
`codec-paper-fidelity` task 3.4.  This entry only records the measurement; it
does not commit to fixing it, because anchoring the `codec_v2` tier changes what
this entry promises (the anchor module's character is "the *legacy* `codec`
tier's lemmas").

**[S7] (`codec_v2`, shipped) The laws carry no hypothesis *in `v`/`e`*; one instance has a condition on its *arguments*.**

The two laws, quoted from `src/Data.Codec.Types.fst:4379-4388`:

```
law_fwd : (x: a) -> (e: byte_seq) -> (r: byte_seq) -> Lemma
    (requires enc x = Some e)
    (ensures dec (Seq.append e r) = Some (x, r));
law_bwd : (s: byte_seq) -> (v: a) -> (r: remainder s) -> Lemma
    (requires dec s = Some (v, r))
    (ensures (exists (e: byte_seq). enc v = Some e /\ s == Seq.append e r));
```

**(a) No hypothesis in `v`/`e`.**  Each `requires` is the instance's own
`enc`/`dec` equation and nothing else.  `law_fwd`'s `requires enc x = Some e` is
PAPER §3.1's own hypothesis (`f a = Just b`, `PAPER.md:225-229`), not an added
strengthening; `law_bwd`'s `exists` is the other direction of the same
biconditional.  Superseded by the F94 spike (`codec-strict-isomorphism`): the
earlier Amendment-6 direction-split (`rest_cond_v` value-indexed in `law_fwd`,
`law_bwd` unguarded) let a *composite* spend a value-indexed guard; F94 showed
the guard is unnecessary once `map_` takes a paper `Iso` (whose retract is the
`Iso`'s own law) and `enc` carries the value guard where a leaf needs one
(`satisfy`, `pure`).  `wfcv` and `rest_cond_v` remain **fields** for the C tier
(`[D9]`) and are no longer law hypotheses.  Measured 0 admit for `product`,
`map_iso`, `bytes` and the leaves under this law (`research.md` F94).

**(b) `choice_v` takes `squash (disjoint_all_v c1 c2)`, so every caller owes a
proof.**  `Types.fst:5297`:
`let choice_v (#a: eqtype) (c1 c2: codec_v2 a) (pf: squash (disjoint_all_v c1 c2))`.
The condition is on the codec **arguments**, not on the value, and it travels as
a constructor parameter — so no law carries it, but a caller cannot construct
the instance without discharging it.  This is the one instance in the tier with
such a condition, and it is a real per-caller obligation, not a formality.

**(c) That is *stricter than the paper*, and the reason is the paper's.**
PAPER §4.4 (`PAPER.md:568-571`) defines `|` as `Printer (λ s → mplus (p s) (q s))`
— left-biased `mplus`.  With `p x = Just "0"` and `q x = Just "1"`:
`print (p|q) x = Just "0"`, while `parse ((p|q)) "1" = [x]`, so
`print (parse "1") = "0" ≠ "1"`.  Left bias therefore **breaks**
`PAPER.md:227-229`'s invariant on overlap.  The paper knows and permits it:
`PAPER.md:266-273` says it will "not be very strict with the invariant" and
reads it "modulo equivalence classes".  `disjoint_all_v` **declines that
licence**, because a codec that promises `dec (enc x) == x` cannot take it.  So
the paper's `|` is not unsound and not undefined — it is lax by its own
admission, and this library refuses the laxness.  Grounds and the seven
measured designs: `research.md` G9 / `REQ-ISO-CHOICE`.

**(d) `choice_v` is deliberately absent from the list of instances that carry
no caller obligation.**  It is the one instance whose *interface* has a
condition; stating "eleven instances, no side condition" without naming it is
what this entry previously did, and it was false.  `grep -n 'choice_v\|disjoint'
README.md` returned nothing before this paragraph was written.

**[S8] (`codec_v2` target) Readers are _canonical by construction_, not by a side condition.**
`[D13]` makes `dec` accept exactly `enc`'s image, so the backward law becomes
_true_ rather than _conditional on the input_. Weakens nothing: it removes
accepted inputs, adds no hypothesis, and shrinks no domain. It is the answer to
the paper's own §6.4 `integer` defect (`[D12]`), which the paper leaves unstated.
Status: decoders verified; `digits_to_int`'s forward law **proved** on the
canonical decoder; **both laws are now proved on the flat C-shaped reader**
(`[W8]`, `research.md` F85).

**Canonicality _is_ `law_bwd`, and it costs something.**  The field is not a
free extra: it is exactly (`Types.fst:4386-4389`)

```
law_bwd : (s: byte_seq) -> (v: a) -> (r: remainder s) -> Lemma
    (requires dec s = Some (v, r))
    (ensures (exists (e: byte_seq). enc v = Some e /\ s == Seq.append e r));
```

which forces `dec`'s **domain to equal `enc`'s image** — every byte string a
given `codec_v2` accepts must be the encoding of the value it yields, and no
other.  Two consequences follow, and they are not bugs to be fixed:

1. **One abstract value cannot have two wire formats in one `codec_v2`.**  A
   second format would give a second `s` with `dec s = Some (v, r)` whose
   bytes are not `enc v`, which the `exists` above refuses.  If you want a
   second format, that is a second codec, not a second branch.
2. **"Decode binary, encode text" is transcoding, not a codec.**  Reading one
   format and writing another is the **composition** of the two directions —
   `text_v.enc ∘ binary_v.dec`, a function — and not something a `codec_v2` can
   be.  Composition satisfies the requirement; relaxing `law_bwd` to admit two
   formats does not, and was considered and declined (`research.md` G7).

**[S9] _(shipped)_ The paper's `integer` law _failure is named and fixed_.**
§6.4's `integer` accepts `"01"` while `show′ 1 = "1"`, so its `Iso` field is a
false instance — the same defect class as §6.3's `ignore`, which the paper flags
for `ignore` only. This library states it, classifies it (padding, `[D12]`), and
rejects the input, so the law holds where the paper's does not.

### Weaknesses (what this library gives up)

Each entry is a **loss of guarantee** against the paper, with the reason it was
accepted. The reasons are real — the C path, the extraction model, a
single-answer decoder — but a real reason makes a trade honest; it does not make
the result a strengthening.

**[W1] The inverse law is _conditional_, and redundant in one place.**

> **UPDATE (2026-11-21, `codec-strict-isomorphism` F94) — `codec_v2`'s law is now
> UNCONDITIONAL.**  `law_fwd` is `requires enc x = Some e` and nothing else
> (`[S7]`), so `codec_v2` is a paper-faithful `Iso`.  This entry remains the
> record of the **legacy** `[codec]` record's conditional `roundtrip` (which the
> legacy combinators still carry until Phase 5 collapses the two records), and
> of the reason the condition existed: `wfcv` is the C caller's runtime `bool`
> and `rest_cond` a reader's stopping condition, not law hypotheses.  Where a
> leaf needs a value guard (`satisfy`, `pure`) it is folded into `enc`'s image,
> not into the law's hypotheses.
>
> **Cross-reference (2026-12, `codec-paper-fidelity` 0.2):** "unconditional"
> here is the statement that no law hypothesis mentions the value.  It does
> **not** say that every instance is caller-obligation-free: `choice_v` carries
> `squash (disjoint_all_v c1 c2)`.  That condition is a parameter, not a
> hypothesis, so it does not contradict the sentence above — but a reader must
> not infer "nothing to prove" from it.  See `[S7]` (b) and `REQ-ISO-CHOICE`.

"Invertible" becomes a property of the description _on a domain the caller
supplies_. Of the three hypotheses only `wfcv_prop` is _purely_ a cost — it exists
solely to mirror `wfcv`; `wfcv` drives a real runtime check and `rest_cond` a real
stopping condition. `codec_v2` removes `wfcv_prop`.

> **CORRECTION (2026-11-19) — what `[W1]`'s cost is actually attached to.**  An
> earlier form of this entry, and the ledger row that pointed here, attributed
> the conditional law to `[D2]`'s single-answer decoder and named `[O1]` as the
> route that would close it.  **That is wrong, and `[O1]` cannot close it.**
>
> `rest_cond` is an artefact of **prefix decoding** (`[D1]`/`[D7]`), which the
> paper does not do — §4.1's `parse` filters on `(x, "")`, i.e. whole-string.
> Under `[O1]`, `dec_spec` returns every answer, but the *maximal* answer for a
> prefix read of `enc xs ++ r` is still `(xs, |xs|)` and never `(xs, |xs|+|r|)`.
> So `rest_cond_v` would remain in `law_fwd` even with every answer retained.
>
> The evidence is in `src/`, and it is per-leaf rather than uniform:
> `varint`'s `rest_cond` is `fun _ _ -> True` (its decoder stops at a
> terminator), `satisfy_many0`'s is `|r| = 0 \/ not (f r[0])` (a greedy run
> would eat into `r`), and `digits_to_int`'s is a **value-indexed** three-way
> disjunct.  The third is only expressible because `[S7]` gave `law_fwd` the
> value; no formulation that withholds the value can state it.
>
> **What this does and does not change.**  `[W1]` stands as a recorded loss —
> the law is conditional, and that is a real departure from the paper.  What
> changes is its **cause**: not "the C path is single-answer" but "the codec
> decodes a prefix".  The consequence is that `[O1]` is **not** the route to an
> unconditional law, and the ledger row no longer says it is.  The ceiling is
> therefore: these are the strongest laws available **subject to the delivery
> goal making the C path a conjunct**, not the strongest possible.

**[W2] Invertibility is _solver-borne_, not structural.**
"All codecs are invertible" is a lemma family, not one argument, and each lemma is
sensitive to `--z3rlimit` and `--fuel`. A reader cannot verify the claim by
reading a proof. AUDIT §4 — **not resolved**.

**[W3] `enc` is _total_, so an out-of-domain value produces a wrong answer
instead of an error.**
`uint8.enc 1000` yields `0xE8` (`v % 256`). The type no longer prevents the
mistake: a caller that ignores `wfcv` gets silent corruption. `codec_v2`'s `enc :
a -> option byte_seq` is the fix, and is what the migration lands.

**[W4] _No backtracking_: `alt` needs a discriminator supplied by the caller.**
A description that cannot be told apart from its first byte cannot be expressed at
all, and the paper's `many` has no analogue of the same shape (`count`,
`satisfy_many*`, `sep_by1*`, `take_until` cover the cases, each needing an
explicit bound or terminator). The paper's own §4.4 cost — exponential worst case,
space leak — is avoided.

**[W5] (`codec_v2` target) `map_`'s backward law needs an _extra obligation_.**
`map_retract_on_image`, quantified over the codec's image rather than universally
(`map_law_bwd_on_image` is its proof). Not derivable: a law-abiding codec plus
concrete `(f, g)` refute it outright. Forced by `[D5]`'s record shape; a
value-dependent law cannot be a field.

This obligation is **not in `src/`**: the legacy `map_` has a one-way
`roundtrip` and no backward law at all, so it needs no retract hypothesis. The
obligation appears only when `map_` is restated against `codec_v2`, which the
spike suite does and `src/` has not.

> **CLOSED (2026-11-21, F94) — `map_` as the paper's `$` needs NO retract
> obligation.**  PAPER §3.1's `$` is the **IsoFunctor** action: it applies a
> partial *isomorphism* `Iso α β` whose `f` and `g` are mutually inverse.  The
> legacy `map_` instead takes *arbitrary* `f`/`g` plus this retract hypothesis,
> and that arbitrary pair is exactly what made the obligation unprovable.  On
> the migrated `codec_v2`, `map_` takes an `iso a b` carrying `iso_fg`/`iso_gf`
> (the inverse law as a parameter, per `fstar-proofs` §92), and both laws verify
> with no hypothesis beyond `enc`'s image — measured 0 admit
> (`spike-f94-paper-iso.fst`), deletion-tested (`...-neg.fst`).  This is the
> `[W5]` "no retract obligation" target *met by construction*.
>
> **One sentence of clarification (2026-12, `codec-paper-fidelity` 0.2):** "by
> construction" is true of `map_v` and is **not** true of every instance.
> `choice_v` is a **remaining instance of the same class** — a value-independent
> condition on the *codec arguments* rather than a law hypothesis — and it is
> supplied as `squash (disjoint_all_v c1 c2)`.  See `[S7]` (b) and
> `REQ-ISO-CHOICE`.  The class did not vanish; it moved from the law to the
> constructor, and one instance still occupies it.

**[W6] The C execution path covers _8 leaves_, not the library — an open gap,
not a boundary.**
`product`, `alt`, `sep_by1*`, `take_until`, `opt_prefixed`, `satisfy_many*` have a
pure spec and **no C path**. "The library extracts to C" is true of the leaves
only, and a composite codec is a real workload for any consumer that parses a
message with more than one field. Growing the C tier to cover the structural
combinators is a **stated goal of this project**, not a limitation being accepted:
the delivery criterion is a codec that runs its real workloads in C. Today the
honest reading is "the leaves extract and are fast"; the composites have a
specification and an OCaml model.

**[W7] _(repaired — retained as the record of the hole, because the repair
itself failed once)_ A green build did not mean the lemmas were protected, and
neither did a coverage sweep.**
The hole had **three** layers, and each was found only by breaking the sweep
that had just declared the previous one fixed:

1. **Dead code (5 lemmas).** `opt_prefixed_{dec,enc,rest_cond,wfcv,wfcv_prop}_eq`
   record-field accessors, each referenced **exactly once — its own definition**
   — and zero times in `test/`. **Deleted**; the `opt_prefixed` combinator is
   untouched and now has coverage bindings for itself and its six helpers.
2. **Used but unanchored (4 lemmas).** `no_overlap_cons`, `scan_prefix`,
   `scan_cons_no_prefix`, `split_head` — used by `src/`, absent from
   `Data.Codec.Test.Integration`. **Anchored** and deletion-tested. The first
   three break `Types` itself when deleted; `split_head` breaks **only** the
   anchor module, because no `src/` proof calls it yet — the anchor is the
   *only* thing that catches its removal.
3. **Invisible to the sweep (4 more lemmas).** `lemma_is_prefix_of_self_append`,
   `lemma_is_prefix_of_app_ignores_tail`, `lemma_scan_until_split_general`,
   `lemma_sep_by1_enc_nonempty` — all **`let rec lemma_*`**, which
   `grep '^let lemma_'` does not match. A sweep built on that pattern reported
   full coverage while these four were unanchored, and the lemma count built on
   the same pattern was wrong twice (76, then 71). **Anchored** and
   deletion-tested.

Why keep a closed weakness on the list: the unanchored set was invisible to
`make check` (green), to a lemma count, *and* to two successive coverage sweeps
that used the wrong pattern. The audit's finding was itself first reported as
"exactly one combinator lacks an anchor" (wrong by 9), and the fix for it was
first reported as complete (wrong by 4). An anchor that does not break the build
is not an anchor, and **a sweep that only looks at `^let` is not a sweep** —
F\* has three lemma-declaration forms (`let`, `let rec`, and Pulse's `fn`), so
coverage is now checked with `^(let|let rec|fn) lemma_` and confirmed by
deletion, never by grep alone.

**[W8] _(CLOSED 2026-11-17 — both laws now proved on the shipped reader)_ The
`[D12]`/`[D13]` canonical readers are _verified_; both leaves' forward laws are
_proved_; both backward laws are now _proved_.**
The two canonical decoders are written and _provably reject_ their witnesses
(`varint` `[0x80;0x00]` -> `None`; `digits_to_int` `"01"` -> `None`), with
canonical forms intact, at default rlimit and 0 admit.

Progress since this entry was written: **both forward laws are proved** on the
canonical decoders, at the spike suite's default rlimit, 0 admit, each
assembled from lemmas that are individually deletion-tested:

- `varint` — `probe-f42/VARINT_LAWFWD.fst`. Needs an agreement lemma stated over
a **window** of the input (the bytes the decoder actually reads), not the whole
sequence: the naive form demands a property of `enc v ++ r` that is **false**
for arbitrary `r`, and `probe-f42/VARINT_GOOD_APPEND.fst` proves that.
- `digits_to_int` — `probe-f42/DIGITS_LAWFWD.fst`. Needs the roundtrip stated at
the **consumer's** budget, split into two peels: at budget `= |enc n|` the
decoder stops on the budget and no side condition applies at all; only the
over-budget case consumes `rest_cond_v`.

> ⚠ **SUPERSEDED (2026-11-15) by the status block at the end of this entry.**
> The paragraph below records the state *before* the `src/` decoder fix. Both
> claims it makes are now out of date: the empty-input fix **is** in `src/`, and
> `|s| >= 1` has been **removed** rather than narrowed. Kept as history.

Open: **both** leaves' `law_bwd`/CANON, and the Pulse/C decoder, which is **not
yet** updated — so until those land the C path still accepts what the pure spec
would reject. Stated here rather than buried: recording `[D12]`/`[D13]` as
_done_ before the laws close would be exactly the "prose that outruns the
checker" failure this document exists to avoid.

> ⚠ **SUPERSEDED (2026-11-15).** Same banner: the `digits_to_int` bullet below
> is resolved (`|s| >= 1` removed, `law_bwd` unconditional). Only the `varint`
> bullet still describes open work.

Partial progress since this entry was written, stated as _partial_ because
`law_bwd` itself is still unproved or false on both leaves:

- `digits_to_int` — **both** halves of CANON are now proved, and `law_bwd` is
  assembled (`probe-f42/DIGITS_CANON.fst`, rlimit 40, 0 admit): the byte count
  (`lemma_digits_canon_len`) and the re-encoding bridge
  (`lemma_prefix_enc`). The bridge needed a **front peel in value space over a
  general accumulator**, not the end peel: the no-leading-zero fact is about
  the *head* and does not survive peeling the tail. **(Resolved: the `|s| >=
  1` hypothesis is GONE — see the status block at the end of this entry.**
  **The text below describes the pre-fix state.**) **But the assembly carried
  `|s| >= 1`, and that was a real defect's boundary, not a proof convenience** —
  the decoder accepted the empty input, where `law_bwd` was **false** (see
  `[D13]`). So this leaf was proved *modulo one decoder branch*, not closed.
- `varint` — the consumed count, the terminating last byte, the upper bound
  `v < 2^(7q)`, and the two directions of the `nbytes` threshold table are
  proved (`probe-f42/VARINT_CANON.fst`). What remains is the value's lower
  bound, `q >= 2 ==> v >= 2^(7(q-1))`.

Neither module was in the spike runner at the time this paragraph was written;
both are **now gated**, because the conditions it named have been discharged:
`DIGITS_CANON` proves CANON **unconditionally** (the empty-input fix is in
`src/` and `|s| >= 1` is derived), and `DIGITS_EMPTY_FIXED` proves the
post-fix rejection. It is kept here because the reason for the original
exclusion is the rule that matters: *a lemma that is absent cannot be mistaken
for a lemma that is proved.* `VARINT_CANON` is still **not** gated, for the
reason given: it is missing the value's lower bound.

Two side conditions this work measured, both stricter than intuition:
- the decoder stops cleanly only if the remainder is empty **or** at least one
  digit was already consumed (at index 0 a non-digit is a _rejection_, not a
  stop), so `law_fwd`'s `rest_cond_v` is per-leaf, not uniform;
- SMT will _prove_ a decoder's unfolded equation but will **not** derive it from
  the call, so such proofs are stated one step at a time — which is also why
  this file's own `lemma_varint_enc_dec_{1..5}byte` are five concrete lemmas
  rather than one induction.

**Status 2026-11-15 (T1.7f.1–T1.7f.5, `digits_to_int` CLOSED).** The empty-input
decoder fix is **in `src/`**: both stops of
`digits_to_int_decode_go` now read `f a && i > 0` (`[D13]`). Measured, not
carried:

- `make check` **11 modules, 0 admits**, forced with `OUT=` so no stamp was
  reused;
- `probe-f42/DIGITS_CANON.fst` now proves CANON with the `|s| >= 1` hypothesis
  **removed**, not narrowed: `lemma_dc_len_pos` derives `q >= 1` and `|s| >= 1`
  from the decode itself, and `lemma_digits_law_bwd` is **unconditional on the
  length**;
- falsification test: reverting the decoder's two `i > 0` conjuncts (keeping
  the hypothesis dropped) fails at `lemma_dc_len_pos` with
  `Failed to prove: q >= 1` — so the derivation is load-bearing, and the two
  changes are coupled by proof, not by comment;
- `probe-f42/DIGITS_EMPTY_FIXED.fst` proves the post-fix rejection at every
  budget and for every predicate, plus two preservation witnesses (`"0"` ->
  `Some (0,1)`, `"111"` -> `Some (111,3)`); removing the guard breaks it.

**A correction this session measured, worth stating because it is the opposite
of the prediction:** the `i > 0` tightening did **NOT** force a restatement of
`lemma_digits_walk` or `lemma_digits_process_list`. Both verified unchanged at
rlimit 120. The reason is structural — the walk's base case returns the index
`i + |ds|`, which is `>= 1` whenever `ds` is non-empty, and `process_list` calls
at `i = 0` with `Cons? ds`, so at least one digit step always precedes any stop.
The `i > 0` conjunct is therefore *satisfied at every reachable stop*, and F76's
prediction that the base case would need to carry it was too cautious.

**`varint`'s backward law was the last open item, and it is now CLOSED**
(2026-11-17, `codec-strict-isomorphism` `research.md` **F83/F84/F85**).  The
five earlier sessions framed it as a lower-bound proof on the recursive
`varint_dec_c`, and the blocker moved three times (F60 -> F81 -> F82).  The
resolution was a **statement decision, not a proof**: state the law on the
**flat, C-shaped reader** the library actually ships
(`Data.Codec.Pulse.varint_decode_expected`), where each byte's weight is a
**literal** instead of `pow2 (7*k)`.  Then:

| lemma | what it settles |
|---|---|
| `lemma_flat_canon` | `nbytes_of_varint v = q` from literal thresholds — no `pow2`, no accumulator |
| `lemma_agrees` (`agree_1..5`) | the recursive decoder and the flat reader return the same answer |
| `lemma_prefix_is_enc` | **the consumed prefix IS `enc v`** |
| `lemma_fwd_1..5` | `law_fwd` on the flat reader |

Why the recursive shapes were stuck, measured: the recursion and the flat
reader differ **only** at budget 10 on inputs where the recursion reads a 6th
byte — and there the value is `>= 2^35`, **outside `wfcv`**, so the law never
quantifies over it.  The agreement is stated at budget = the flat count.  The
earlier attempts were proving a fact the law never needs.

One module, `probe-f42/VARINT_FLAT_CANON.fst` and
`probe-f42/VARINT_FLAT_BRIDGE.fst`, both gated, both 0 admit at default rlimit.

**`[W10]` is now measured rather than described.**  `law_fwd` on the flat reader
**cannot** be stated at `[0, 2^35)`: the reader rejects a 5th group `> 15`, so
it reads only `< 2^32`.  The lemma is therefore stated on the reader's own
domain, and the `[0, 2^35)` statement stays with the recursive decoder.  The
entry below stands, now with a proof showing the same edge from the reader side.

**[W9] _(built — `Data.Codec.Normal`) A lenient layer now exists, as the paper's
own reading of the law requires, and it is a type rather than a relaxed law.**

The paper's inverse law is meant to be read **"modulo equivalence classes"**
(§3.1): "a partial isomorphism maps strings of blanks of arbitrary length to a
unit value but maps the unit value back to a string of blanks of length one".
§6.3's `skipSpace` / `optSpace` / `sepSpace` are the machinery, and the paper
uses it freely. **`codec` now builds that layer**, in `Data.Codec.Normal`.

The shape is the `/lean-codec` `decodeNormal` one (`[D4]` there), carried one
step further: a normalising layer **outside** the codec, which strips
information-free noise and then applies the strict codec. That is how the paper's
equivalence-class reading is recovered without weakening the core law — the
lenient view is a *different object*, not a relaxed `Iso`, and leniency stays off
the C hot path by construction.

The quotient lives in the **object**, not the morphism. `normal norm` is the
fixed-point subtype of an idempotent `norm`, and `lemma_fill_surj` proves it is a
*bijective copy* of the quotient `s/~` rather than a subset, so the reification
is faithful. Two spellings are one value exactly when they normalise equally
(`lemma_fill_inj`) — that is the theorem the padding test rests on. A lax
spelling of a **present** value is quotiented; the **absence** of a value is not
a spelling, and stays a rejection.

Both cases the paper's `skipSpace` mixes are available and proved:
`strip_spaces` is **length-shrinking** (three blanks, one blank and no blank are
one class — a `Seq` carrier admits this; the length-indexed `Bytes n` carrier of
`/lean-codec` does not), and `fold_all_upper` is **length-preserving**.

One obligation is added, and it is **per codec**, not per combinator: the encoder
must emit a normal form (`lemma_dec_normal_encode`). Without it the wrapper is
*false* — a stripping `norm` can delete the encoder's own byte.

Two bounds on that layer, both established by this library's own findings:

- it can only strip **redundant spellings** — `"01"` and `[0x80;0x00]` are
  over-padded spellings of a *present* value, which a normaliser can quotient;
  the **empty input** is the *absence* of a numeral and is not a spelling at all
  (`[D13]`, F61/F62);
- a normaliser that is length-preserving cannot express a value whose lax spelling
  differs in *length* (`[0x80;0x00]` -> `0`), so that input stays malformed rather
  than becoming a spelling.

This is **scheduled work, not a caveat**: it is the paper-faithfulness half of the
project's goal, and it is blocked only by ordering — the lenient layer's proof
consumes the strict codec's law, so it landed after `[W8]` began closing.  **`[W8]`
is now closed** (`research.md` F85).

**[W10] _The C tier's domain is narrower than the pure spec's_.**
> **MEASURED 2026-11-17** (`research.md` F85).  This entry was a *description*
> when written; it is now a *proof*.  `law_fwd` on the flat reader **cannot**
> be stated at `[0, 2^35)`: the 5th byte's group is tested against `> 15`, so
> the reader accepts only `< 2^32`, and `lemma_fwd_5` is therefore stated at
> `[268435456, 2^32)`.  The `[0, 2^35)` statement lives with the recursive
> decoder instead.  Narrowing `varint.wfcv` to `[0, 2^32)` remains a design
> decision for `codec-strict-isomorphism`, not a documentation repair — and it
> is now the only thing standing between the spec and the artifact's domain.
`varint.wfcv` admits `[0, 2^35)` (`Data.Codec.Types.fst`, in the `varint`
literal, which says so explicitly), but the Pulse path is `U32.t`-valued, i.e.
`[0, 2^32)`. Values in `[2^32, 2^35)` therefore have a pure specification, a
proved `roundtrip`, and **no encode/decode path in the extracted C** — so a C
consumer that trusts `wfcv` gets a codec that cannot round-trip part of its own
domain.

The source calls the headroom intentional ("typical protocols which only need
32-bit values over the wire"), and that may be the right call, but it is a gap
between the specification and the artifact, and it is stated here rather than
cited as a capability. Narrowing `wfcv` to `[0, 2^32)` is a design decision for
`codec-strict-isomorphism`, not a documentation repair; until it is made, this
entry stands — and it is **open work, not a settled limitation**, because a codec
whose C path cannot round-trip part of its own domain is not the artifact the
delivery goal describes.

### Open problem

**[O1] A dual carrier — list-valued specification, single-answer runtime.**
The only known way to obtain an **unconditional** law (`[W1]` removed) while
keeping the C path is to separate the specification carrier from the runtime one:

- `dec_spec : byte_seq -> list (a & remainder s)` — **every** answer, which makes
  the inverse law unconditional, since the correct answer is always present; and
- `dec_run : byte_seq -> option (a & remainder s)` — the single answer the runtime
  and Pulse use;
- with a proved relation between them on the accepted set.

This is a coherent design, and it is the honest completion of the paper's §4.3
semantics under F\*'s extraction constraints.

**What it costs.** It doubles the combinator surface (two decoders per node), adds
a bridge obligation at every node, and requires that bridge to be stated in a form
the solver actually discharges. The risk that killed earlier attempts was
precisely that the "which answer did we pick" fact is _unprovable_, not merely
unproved.

> **CORRECTION (2026-11-19, `[W1]`).**  `[O1]` does **not** deliver an
> unconditional law.  It retains every answer, which makes the correct answer
> *present*, but `rest_cond_v` guards *which answer is maximal* for a prefix
> read — still needed under `[O1]`.  The benefit it buys is therefore
> "the right answer is in the list", not "the law is unconditional".  The
> verdict below still stands; only its benefit clause was overstated.

**Verdict: rejected for this library's delivery goal.** The benefit `[O1]` buys is
a specification-side guarantee, not an unconditional law. The C artifact is
unchanged by whether `dec_spec` returns a list, and the delivery goal is
"correct in code, fast in C": doubling the combinator surface and adding a
per-node bridge obligation buys a guarantee the *product* cannot exhibit. It
remains recorded so the gap against the paper is a **decision, not an omission** —
and so the route is available if the goal ever becomes "specification parity with
the paper" rather than "a verified codec that compiles to C and runs at C speed".

### What this library claims, and what it does not

**Kept from the paper.** The idea — one description, two directions, related by
invertibility; partial encoding; the `×`/`|`/`pure`/`token`/`satisfy` structure;
relations as the specification of decoding.

**Completed (relative to the paper).** The inverse law is enforced by the type
(`[S1]`); the branch-selection obligation is stated rather than implicit
(`[S3]`); the paper's own §6.4 `integer` defect is named and fixed (`[S9]`);
anchoring of lemmas against deletion is begun (`[S6]`). Two further completions are
`codec_v2` **targets**, not shipped: the structural consumed-byte bound (`[S2]`)
and the exact direction-split stopping condition (`[S7]`).

**Given up — for now, and each with a destination.** These are open gaps, not
settled losses; the project's goal is that every one of them closes.

| # | gap | where it closes |
|---|---|---|
| `[W1]` | an unconditional law | **not closable by `[O1]`** — see `[W1]`'s correction: `rest_cond` comes from *prefix* decoding, which retaining every answer does not change |
| `[W2]` | structural rather than solver-borne invertibility | needs an inductive `Codec` or `[O1]`; both argued against on extraction grounds |
| `[W3]` | `enc` partiality enforced by the type | `codec_v2`'s `a -> option byte_seq` |
| `[W4]` | backtracking and a caller-free `many` | inherent to `[D2]`; avoided cost is the paper's §4.4 |
| `[W5]` | a `map_` needing no retract obligation | `codec_v2` target — **`map_v` closed by construction (F94); `choice_v` is the remaining instance of the class, see `[S7]`** |
| `[W6]` | **a C path for every combinator**, not 8 leaves | scheduled — the C tier grows; this is a stated goal |
| `[W7]` | complete anchor coverage | closed for the current lemma set; guarded by `[S6]` |
| `[W8]` | the numeral readers' `law_bwd` | **closed for both leaves** — `digits_to_int` proved unconditionally (T1.7f); `varint`'s both laws proved on the shipped flat reader plus the encoder bridge (F84/F85) |
| `[W9]` | a lenient / noise-stripping layer | **built** — `Data.Codec.Normal` + `Normal.Bytes` (F72/F73); per-leaf obligation O still open |
| `[W10]` | **a C domain as wide as the pure spec's** | scheduled — a design decision for `codec-strict-isomorphism` |

The marked **scheduled** rows are the ones the delivery goal names: C reach and
C speed (`[W6]`, `[W10]`).  Paper faithfulness (`[W9]`) now has its layer built —
`Data.Codec.Normal` supplies the quotient as a **type**, so the paper's
"modulo equivalence classes" reading holds with an unconditional law on the
quotient, and the strict law is untouched. They are listed as
gaps because they *are* gaps today; they are not caveats to be lived with.

**The paper's `|` is a departure, not a gap — recorded once, here.**
The tables above list *gaps*: things this library does not yet do.  `|` is not
one of them.  `PAPER.md:568-571` defines `|` as left-biased `mplus`, which
breaks `PAPER.md:227-229`'s `Iso` invariant when both arms encode the same value
(`p x = Just "0"`, `q x = Just "1"`), and `PAPER.md:266-273` **licenses** that
laxness — the paper says it will "not be very strict with the invariant" and
reads it "modulo equivalence classes".  This library **declines the licence**,
because a codec that promises `dec (enc x) == x` cannot take it: `choice_v`
requires `squash (disjoint_all_v c1 c2)`, so every caller owes a proof that no
value is encoded by both arms.  Full statement and grounds: `[S7]` (b)/(c) and
`REQ-ISO-CHOICE`.

This is deliberately **not** filed under `[S9]`.  `[S9]` records paper *defects
the paper does not name* (`ignore`); `|` is named and licensed by the paper, so
calling it a defect would misdescribe the source.  The divergence is real, it
is ours, and it is recorded as such.

**Departed from the paper, and why.** A single-answer decoder (`[D2]`), tag-first
`alt` (`[D3]`), a record rather than a typeclass-based description (`[D5]`), a
runtime `bool` guard (`[D6]`), conditional laws (`[D9]`), a `Seq` carrier
(`[D10]`), a closed tagged enumeration for C (`[D11]`), and canonical numeric
readers (`[D12]`, `[D13]`). Every one traces to one fact: **three interpreters,
one description, and one of the three is C.**

**Not claimed.** AUDIT §4 — that invertibility is *structural*. That needs either
an inductive `Codec` with a recursive decoder, which `[D5]` argues against on
extraction grounds, or `[O1]`'s dual carrier, which is not adopted. AUDIT §3 is
only partially met: `codec_v2` (`[S7]`) collapses `wfcv`/`wfcv_prop` to one guard,
but `codec_v2` is not yet instantiated by any combinator. Both residuals are filed
as weaknesses (`[W1]`, `[W2]`), not as strengthenings with a caveat.

**What this README claims about status, stated once.** No count, lemma, or
guarantee here is asserted of code that does not exist: entries marked
**(`codec_v2` target)** hold only of the spike suite. If a claim in this document
cannot be checked against `src/`, that is a defect in the document.

---

## Representations — `Seq byte` plus a refined remainder (the spec substrate)

`codec`'s **specification carrier** is one byte-string type, `Seq byte`. Every law
(`roundtrip`, `law_fwd`, `law_bwd`) is stated and proved over it.

| | **`Seq byte` + `remainder s`** |
|---|---|
| Job | the single _specification_ substrate for every law |
| Shape | `Seq.seq byte`; a **refined suffix** `remainder s` carries the bound (`[D7]`) |
| For the prover | a large `Seq` lemma library behind it (145 `val`s), so laws reduce without unfolding |
| At runtime | **erased**; C uses `Pulse.Lib.Array.array U8.t` + `u32` offsets (`[D11]`) |

**The decision.** A carrier reducible for the solver and a carrier readable by the
extractor are different objects in F\*. The library keeps them separate and proves
they agree, rather than pretending one object can be both.

The three reasons `Seq` is the spec carrier (rather than the `Pulse.Lib.Array`
the C path uses):

1. **`Seq` has a large lemma library behind it** — `FStar.Seq.Base` and
   `FStar.Seq.Properties` export 145 `val`s between them — so the laws reduce with
   `lemma_append_assoc`, `lemma_index_app1`, `lemma_split` and friends, not by
   unfolding a definition.
2. **Custard consumes `Pulse.Lib.Array.array U8.t`** through `pts_to` views and
   `u32` offsets, so a `Seq` can never be the runtime carrier.
3. **Every Pulse post-condition and downstream consumer is already stated over
   `Seq byte`**, so the pure-spec bridge (`[D11]`) has one shape to target.

The consequence, stated in its own entry: the specification carrier and the
runtime carrier are two objects, and the obligation is to prove they agree
(`[D10]`).

---

## Why these choices — the reasoning in lay terms

This section explains the _reasoning_, for a reader who does not write F\* (or who
is porting `codec` to another language). No claim here goes beyond the statement
above; this is the "why", so a non-F\* reader can judge the trade-offs rather than
just copy the names.

### The one big idea first

The paper's core insight is that one _description_ drives _two directions_ by
making every block a **partial isomorphism** — a box with two doors that are each
other's inverse. The paper _says_ the doors are inverse but never _checks_ it.
`codec` turns that promise into a **field**: you cannot build the box without
supplying the proof that the doors undo each other. That one move — from
"documented in prose" to "enforced by the type" — is `[S1]`, and almost every
other choice below is a consequence of making that move _honest_ in F\*, where a
third interpreter (C) constrains what the box may contain.

### `[D2]` + `[D3]` the decoder returns _one_ answer — why that is the central trade

A parser answers "does this input match, and what value does it produce?". A
**backtracking-union** `|` tries _both_ branches and returns _all_ the possible
results — that is the paper's `|` (§4.3), and it is what makes a decoding law
unconditional: with every answer retained, the correct one is always present.

`codec` cannot keep it, because the decoder has to be the one Custard extracts: a
`List (α × Suffix)` per parse is an allocation on the hot path with no lowering to
a buffer and cursor. So the decoder returns **one** answer, and two consequences
follow immediately:

- the choice between branches must come from the input, so `alt` takes a
  discriminator (`[D3]`);
- the decoder may pick a greedy wrong answer, so a _stopping condition_ must be
  stated for the caller to supply — `rest_cond` (`[D9]`).

The cost is `[W4]`: a description that cannot be told apart from its first byte
cannot be expressed at all. In exchange, the paper's own admitted cost — §4.4's
exponential worst case and space leak — is avoided.

### `[D4]` lossless capture — why we cannot follow the paper's destructive constructor

The paper's `ignore` maps _any_ run of whitespace down to a single value and, on
printing, always emits _one_ (fixed) run back. That is one-way loss: three spaces
in, a fixed run out. The paper accepts this and says the inverse law holds only
"modulo equivalence classes".

`codec` cannot do that — not as a preference, but as a consequence of the
isomorphism itself. Every building block is a strict partial isomorphism, and the
inverse law is a _field_ you must supply. A lossy combinator like `ignore` sends
_every_ run of whitespace to the same value, so its `enc` is a constant, and a
constant `enc` cannot satisfy the law for more than one value. So instead of
following the paper's destructive combinator, a run of allowed bytes is
_captured_ and re-emitted verbatim — same length, same bytes. Where the paper
relaxes the law to keep `ignore`, `codec` keeps the law _strict_ and therefore has
no `ignore`.

### `[D5]` a description is a _record_ — why the paper's typeclass is the wrong shape here

In the paper, a description lives _inside the type system_: a typeclass, with "a
parser" or "a printer" chosen by context. `codec` makes it a **record of
functions**, so `token.enc v` is a _projection_ that normalises under SMT.

Two things follow. First, that projection is what discharges 27 roundtrips with
no induction at all — the laws are per-field solver facts, not a structural
recursion. Second, a record lowers to extracted code where an AST with
function-valued leaves does not (`[D11]`). The cost is `[W2]`: a `noeq` record's
fields are opaque across module boundaries, so every combinator needs accessor
lemmas, and "all codecs are invertible" is a lemma family a reader cannot verify
by reading one proof.

### `[D6]` `enc` total, well-formedness a `bool` — why the guard cannot be a `prop`

The paper's `apply` is a `Maybe`-valued partial function; the type is what
confines it. Here `enc` is total and correct only inside `wfcv`, because the
guard has to be reachable from a **runtime** check: the C caller discharges
`pure (U32.v v < 65536)` in a Pulse precondition, and a `prop` is erased before it
reaches the checker. So `wfcv` is a `bool`. The proof then needs the same fact as
a proposition, which is why `wfcv_prop` exists — a redundancy, and `[W1]`'s
clearest instance, which `codec_v2` removes (`[S7]`).

The honest consequence is `[W3]`: an out-of-domain value yields a wrong answer
rather than an error, because `enc` cannot fail.

### `[D7]` `dec` returns a _remainder_, not a count — why the refinement is load-bearing

The legacy decoder returns `(value, nat)`: the `nat` is a _claimed_ consumed count,
and `product` re-slices with it, trusting it. The trust is repaired by a separate
lemma (`dec_consumed_bound`) — a field on every codec, every instance
`(fun s -> ())`, proving nothing.

The migration replaces the `nat` with `remainder s = r:byte_seq{ |r| ≤ |s| }`. The
bound becomes a **typing fact**, so consumers get it without a precondition of
their own, and the per-codec field disappears (`[S2]`). This is not cosmetic:
without the refinement `product` inherits an undischargeable `|r₁| ≤ |s|`.

### `[D10]` why the carrier is `Seq byte` and not the array

A carrier reducible for the solver and a carrier readable by the extractor are
different objects in F\*. `Seq` has a large lemma library, so every law is one of
them;
`Pulse.Lib.Array` is what Custard turns into a `u32`-indexed buffer. Pretending
one object could be both would mean either a spec the solver cannot reduce or a
runtime the extractor cannot emit. The library keeps them separate and owes a
proof that they agree — which is the pure-spec bridge in `Data.Codec.Pulse`.

### `[S1]` the law is a field — why this is the whole point

Covered above: the paper states the gap plainly (an `Iso` "is not safe because it
is not checked that the two directions are really inverse to each other") and
leaves the dependent encoding open in §7.5; `codec` does it — with the caveat
`[S1]` now states, that the law is **enforced** but, because of `[D9]`, **not
unconditional**. The concrete benefit is that _soundness is impossible to forget_:
you cannot construct a broken codec, because the record will not typecheck
without the proof.

---

## The abstraction, in brief

```fstar
(* partial isomorphisms: two directions, one law, carried as a field *)
noeq type codec (a: Type) = {
  enc        : a -> Tot byte_seq;                  (* total; correct on wfcv *)
  dec        : byte_seq -> Tot (decode_result a);  (* one answer or an error *)
  wfcv       : a -> Tot bool;                      (* runtime well-formedness *)
  wfcv_prop  : a -> Tot prop;                      (* its proof mirror *)
  rest_cond  : a -> byte_seq -> Tot prop;          (* continuation condition *)
  roundtrip  : ...
}

(* a description is a record; the combinators below are the fields *)
(*   custom / product / sum / map_ / count / label / alt              (structural) *)
(*   token / byte_val / satisfy / pure / bytes / uint8 / word* / varint / ... (leaves) *)

(* the specification carrier is `Seq byte`, the suffix refined *)
(*   remainder (s: byte_seq) = r:byte_seq{ Seq.length r <= Seq.length s } *)

(* one description, three interpreters over ONE carrier *)
(*   dec  : byte_seq -> decode_result a            (the spec the solver reasons about) *)
(*   enc  : a -> byte_seq                          (the spec) *)
(*   C    : codec_t (8 leaves) -> dr_inl/dr_inr     (Pulse over Pulse.Lib.Array, [D11]) *)

(* the law that makes it a codec, CONDITIONAL ([D9]) *)
(*   (wfcv v /\ wfcv_prop v /\ rest_cond v r) ==> dec (enc v ++ r) == Inr (v, |enc v|) *)
```

The record shape means the roundtrip is **per-combinator solver lemmas**, not one
induction over a structure — that is `[W2]`, and it is the deliberate price of
`[D5]`'s projection convenience and `[D11]`'s extractability.

### Why the law is conditional, in one place

The three hypotheses of `[D9]` are not decoration: each replaces something the
paper gets from a design choice this library could not keep.

- `rest_cond` replaces "the correct answer is always present" — a single-answer
  decoder can over-consume the continuation, so the caller supplies exactly what
  must not be eaten.
- `wfcv` replaces "`apply` is partial by type" — the C caller needs a `bool` it
  can test at run time.
- `wfcv_prop` mirrors `wfcv` for the proof — the redundancy `[W1]` concedes, and
  the one `codec_v2` deletes.

### `codec_v2` — the strict type now in flight

The change `codec-strict-isomorphism` replaces the one-way `roundtrip` (`[D5]`,
`[D9]`) with a strict bidirectional type in which **both** directions are fields:

```fstar
law_fwd : enc x = Some e /\ wfcv x /\ rest_cond_v x r ==> dec (e ++ r) = Some (x, r)
law_bwd : dec s = Some (v, r) ==> exists e. enc v = Some e /\ s == e ++ r
```

**Every structural combinator is proved.** The spike suite verifies **43 modules**
with 0 admits, plus 3 asserted refutations that must fail (measured
2026-11-09: `spike-run.sh`, exit 0). Status per combinator:

| Combinator | `law_bwd` | `law_fwd` |
|---|---|---|
| `token`, `byte_val`, `satisfy`, `uint8`, `pure`, `bytes` | ✅ | ✅ |
| `word16be`, `word16le`, `word32be`, `word32le` | ✅ | ✅ |
| `product`, `alt`, `sep_by1`, `sum` | ✅ | ✅ |
| greedy `satisfy_many0` | ✅ | ✅ |
| `count` (positional) | ✅ | ✅ |
| `map_` | ✅ w/ `map_law_bwd_on_image` (the `retract` hypothesis) | ✅ w/ the folded guard |
| `text` | ✅ | ✅ |
| `varint` | ⛔ **FALSE** over the library's legacy decoder — overlong LEB128 (`[D13]`); over the **canonical flat reader**: ✅ **both laws proved** plus the encoder bridge (`probe-f42/VARINT_FLAT_CANON.fst` + `VARINT_FLAT_BRIDGE.fst`, gated, F84/F85) | ✅ over the canonical reader, at full `wfcv = [0, 2^35)` — but see `[W10]`: the C path only reaches 2^32 |
| `digits_to_int` | ⛔ **FALSE** over the library's decoder — leading zero (`[D12]`); the empty input is now **rejected** (the `i > 0` fix, `[D13]`, T1.7f); over the **canonical** reader: ✅ **CANON proved UNCONDITIONALLY** (`probe-f42/DIGITS_CANON.fst`, gated) | ✅ over the canonical reader |

**Nothing is migrated into `src/` yet** — `codec_v2` is declared there and proved
in the spike suite, but no combinator in `src/` uses it. `[W8]` was opened by the
strict-law migration and is closed by all three of the following, the last of
which was the open one:

1. `law_bwd` (CANON) over the two canonical numeral readers — ✅ **both done**:
   `digits_to_int` (T1.7f, unconditional) and `varint` (F84 count half +
   F85 `law_fwd` and the encoder bridge, on the shipped flat reader).  Both
   leaves' `law_fwd` are proved;
2. `Data.Codec.Pulse`'s `varint_decode_expected` canonicalised in lockstep —
   ✅ **done** (`32aa8e8`, F80); the extracted C rejects `[0x80;0x00]`;
3. the extracted C **measured rather than estimated** — ✅ **done** (`bench/`,
   `nix build .#bench`, T9.1/T9.2): decode at parity with hand-written C, encode
   ~1.5x, and the canonicalisation's guard costs **+12%** on a 2-byte varint
   decode.  See *Performance* above for the table.

---

## Scope

- **`codec`** (this package): the pure framework — the `codec` record, the 26
  combinators, the laws, and the C-facing leaf tier. It **does** ship concrete
  leaves (`uint8`, `word*`, `varint`, `digits_to_int`, `text`) because the Pulse C
  dispatcher (`[D11]`) names them directly; that is a departure from the sibling's
  empty-of-leaves core, recorded as `[W6]`'s counterpart.

  | Module | Role | Extracts to |
  |---|---|---|
  | `Data.Codec.Types` | the record `codec a`, all combinators on bytes, 104 lemmas | OCaml only (pure spec) |
  | `Data.Codec.Text` | `text : string -> codec string`, UTF-8/ASCII bridge | OCaml only |
  | `Data.Codec` | facade: re-exports, long-name aliases, operators | OCaml only |
  | `Data.Codec.Pulse` | 8-leaf `codec_t`, the `fn`s and their roundtrip lemmas | **C, OCaml, F#** |

  The 104 above is `Types` alone; the **139** below is the whole library — the
  two are different counts, not a contradiction.  `Types` has 104 (72
  `let lemma_*` + 32 `let rec lemma_*`); the remaining 35 are 5 in `Text`,
  5 in `Normal`, 13 in `Normal.Bytes` (12 `let`+1 rec), 2 in the facade,
  10 in `Pulse` (1 `let`+9 `fn`).

  **139 lemmas, 0 admits** — 97 `let lemma_*` + 33 `let rec lemma_*` + 9
  `fn lemma_*` (there is no single grep that finds all three; the counting
  command is in `[S6]`). No `admit`, no `assume val` anywhere in
  `src/`; `make check` verifies **11 modules**. The 121 pure roundtrip/error-path
  tests and 10 Pulse buffer tests are listed below.

  **The 26 combinators.** Primitives (`token`, `byte_val`, `satisfy`, `pure`,
  `bytes`, `uint8`, `word16be`, `word16le`, `word32be`, `word32le`, `varint`,
  `digits_to_int`, `text`) plus combinators (`custom`, `product`, `sum`, `map_`,
  `count`, `label`, `alt`), the variable-width predicate runs (`satisfy_many0`,
  `satisfy_many1`), and the separator family (`sep_by1`, `sep_by1_trailing`,
  `sep_by1_opt_trailing`, `opt_prefixed`) — plus operator aliases (`<|>`, `*>`,
  `<*`). `one_of` and `take_until` return `(enc, dec, wfcv)` triples, not
  `codec` records.

  **Module scope rule.** `Data.Codec.Types` is the _core_: it must not acquire a
  dependency on `Data.Codec.Text`, and it holds no text handling. Anything that
  names a character, a string, or an ASCII predicate belongs in `Data.Codec.Text`.
  The machine-specific integer/varint leaves still live in core because the Pulse
  C dispatcher (`codec_t`) names them directly through `module DC =
  Data.Codec.Types`; separating them requires splitting that dispatcher (its own
  change: `codec-binary-tier-split`).

### The C surface is a closed union, not a polymorphic sum — do not "clean it up"

`Data.Codec.Pulse`'s `decode_result_c` is a **C-compatible** discriminated union
(`DR_Inl`/`DR_Inr` over a single boxed `U32.t`), not the pure layer's polymorphic
`either`. This is deliberate: C has no sum types, so every scalar leaf decodes
into the same `U32.t` slot. Do **not** refactor it to an `either`-based
polymorphic sum — that breaks `.#fsharp` and `.#native` extraction.

This is a standing constraint on any future change, not a style preference: the
three-interpreter design (`[D11]`) is what makes the payload a tag plus one
scalar, and "simplifying" it to the pure layer's shape silently removes the C
tier.

- **Downstream (not in this repository)**: the formats this framework is meant to
  carry — numerals, text, network messages. The sibling splits these into
  `lean-basen` and `lean-text`; here the leaves that the C tier needs live in
  core, and the rest are consumer code.

## Performance — the pure spec and the extracted C

The speed story has two parts, and they are measured separately because they are
different objects (`[D10]`): the **pure spec** (SMT-facing, `Seq`-carried) and the
**extracted C** (Pulse over `Pulse.Lib.Array`, `u32`-indexed, no allocation).

### The two objects, and why they are measured separately

`[D10]` already says the spec carrier and the runtime carrier are different
objects. Performance follows: a claim about the pure spec is a claim about what
SMT discharges, and a claim about the C is a claim about emitted code. No law in
this repository states anything about emitted code, so nothing here can be
_derived_ — only measured, or named as unmeasured.

### Where the C speed comes from

`Data.Codec.Pulse`'s leaf `fn`s carry byte-level separation-logic post-conditions,
so every byte the C writes is accounted for by a `pts_to` assertion, and those
post-conditions are proved to agree with the pure spec. That is the point of
`[D11]`: an 8-leaf closed dispatcher over `Pulse.Lib.Array.array U8.t` with `u32`
offsets is what makes "no allocation on the hot path" a structural property of the
shipped artifact rather than an intention. The dispatch surface is a tag
comparison, not a closure call, because Custard emits neither closures nor sum
types.

### What the artifact actually is

This is not a specification that happens to be extractable — **the C is the
product.** `nix build .#native` emits, from `src/Data.Codec.Pulse.fst`:

| artifact | contents |
|---|---|
| `libcodec.dylib` / `.so` / `.a` | the 8-leaf encoder/decoder dispatch, C11 |
| `codec.h` | `encode_bytes` / `decode_bytes`, `uint8_t*` buffers + `u32` offsets |
| entry points | `Data_Codec_Pulse_encode_bytes`, `Data_Codec_Pulse_decode_bytes` |

The runtime shape is a caller-owned buffer and a `u32` cursor: no allocation,
no closures, no sum types (the dispatcher is a tag comparison — `[D11]`). That
shape is why the library exists: it is what lets a consumer call the codec from
a server's hot path instead of allocating a value per message.

### The speed criterion, and its current status

The criterion is **"correct in code and fast in C — close to hand-written C"**.
This is a **requirement of the work, not an aspiration**: it is the premise that
eliminated two of the three candidate routes to the strict law.

**It is now measured.**  `bench/` holds a benchmark harness and `nix build
.#bench` builds and runs it; its output is a build artifact, so the figures
travel with the build.  The harness compares the extracted C against a
hand-written C baseline for the same 8 wire formats, on the same 16-byte,
7-field message, with the same iteration count and clock.  It refuses to report
if either side fails its own roundtrip check, if the two sides disagree on the
result, or if a round is too short to resolve.

| measurement | value |
|---|---|
| harness floor (empty indirect call + argument store) | ~1.2 ns/op |
| `decode/message` (7 fields), extracted vs baseline | **1.00x** |
| `decode/leaves` (6 fields), extracted vs baseline | **0.99x** |
| `encode/*` (all three rows), extracted vs baseline | **1.49x – 1.63x** |
| `roundtrip/message`, extracted vs baseline | **1.22x** |
| varint `decode` (2-byte value), extracted vs baseline | **1.93x** |

So the **decode path is at parity** with hand-written C, and the **encode path
is ~1.5x** the baseline — which is the honest number, not the desired one.  The
asymmetry has a visible cause in the emitted code: the encoders recompute the
byte split arithmetically from the value on every call (`v / 128`,
`(v / 65536) % 256`, …) even though each leaf's width is known from its own
tag, while the hand-written baseline shifts.  Closing that gap is code
emitted from verified F*; it is not a proof change and it is not done here.

> **Read the figures from `bench/run.sh`, not from `pulse.tsv` in the nix
> sandbox.**  `nix build .#bench` proves the harness builds, runs, and passes
> its gates; its sandbox numbers are contaminated by other builds (the floor
> row rises 5–10x).  The figures above are from a quiet host,
> `nix develop -c ./bench/run.sh`, which alternates the runs and keeps the
> minimum over 5 runs × 41 rounds.

**Two gaps remain, both recorded below as limits, not as estimates.**

| gap | state |
|---|---|
| **the C path covers 8 leaves, not the library** (`[W6]`) | `product`, `alt`, `sep_by1*`, `take_until`, `opt_prefixed`, `satisfy_many*` have a pure spec and **no C path** |
| **the C tier's domain is narrower than the spec's** (`[W10]`) | pure `varint.wfcv` is `[0, 2^35)`; the C path is `U32.t`-valued, i.e. `[0, 2^32)` — measured from the reader's side by F85 |

### The cost of correctness — measured, not guessed

`REQ-ISO-CANONICAL`'s tightening added one comparison at each of the varint
decoder's terminating stops (the group-zero test that rejects overlong
encodings).  `bench/run.sh` extracts the C **before** that commit
(`32aa8e8^`) and **after** (`HEAD`), builds both, and reports them side by side.
The two extractions differ by 30 lines, all of them the guard.

| varint decode (2-byte value) | ps/op | vs pre |
|---|---|---|
| pre-tightening (`32aa8e8^`) | ~2050 | — |
| post-tightening (`HEAD`) | ~2300 | **+12%** |

The guard costs about **0.25 ns per varint decode**, or about 12% of a 2 ns
decode.  That is the price of canonicality, and it is a number read from the
emitted code rather than inferred from the source.  Reproduce with
`nix develop -c ./bench/run.sh`.

### What is _not_ yet measured

The **pure-spec** side is measured by verification (SMT discharge), not by time.
A claim about emitted code cannot be _derived_ here — no law in this repository
states anything about it — so it is measured (`bench/`) or labelled unmeasured.
What is still unmeasured: any **composite** codec's C cost (there is no C path
for them — `[W6]`), other machines' figures (all numbers above are from one
host, aarch64-darwin, one compiler, `cc -O2`), and the **cost of the strict
migration on a full consumer** (only the leaf and a 7-field message are timed).

## Getting started

The build toolchain comes from the Nix flake:

```bash
nix develop                     # the dev shell (F* + Pulse + Z3)

# Default: build the native (C11) shared/static library of the Pulse leaf.
nix build

# The four targets
nix build .#checked    # F* verification gate (0-admit: spec + leaf + tests)
nix build .#ocaml      # OCaml findlib package of the pure spec + Pulse leaf
nix build .#native     # C11 shared/static lib (default)
nix build .#fsharp     # .NET library

# The measurement (REQ-ISO-C-PERF): runs bench/, ships ref.tsv + pulse.tsv
nix build .#bench

# Pre/post-tightening comparison, both extractions, from a checkout
nix develop -c ./bench/run.sh

# Dev loop (no nix): verify via the Makefile
nix develop && make check
```

`nix build` with no argument builds the default package, `native` (the C11
shared/static library). The authoritative verification gate is `nix build
.#checked`; the LSP is a dev-loop aid, not a substitute.

The build is three layers:

| File | Responsibility | Works without flakes? |
|------|----------------|-----------------------|
| `flake.nix` | inputs/outputs + `devShell` | no (needs flakes) |
| `default.nix` | builds `checked` / `ocaml` / `native` / `fsharp` | yes (`nix-build` / `import`) |
| `Makefile` | the shell-script verify (module order) | yes (plain `fstar` on PATH) |

Toolchain: F\* `v2026.11.29+lsp` (Z3 5.3.0). `Data.Codec.Pulse` is the Pulse leaf (8 leaf
codecs + dispatch + roundtrip lemmas) that compiles to C11, OCaml, and F#.

**On the four targets.** `checked` is the verification gate and uses **no
`--codegen` at all**; `make check` likewise writes only `out/checked`. The
`native` (C) and `fsharp` derivations build directly from `checked` — neither
depends on `ocaml` or `ocaml-src`, which are independent packaging derivations. So
the OCaml target is a **by-product of verification**, not a step in the C path:
dropping it would remove a dune package and change nothing about the C artifact.
It is kept because it is the only _executable_ model of the pure spec — the C tier
covers 8 leaves (`[W6]`), so OCaml is how a composite codec such as
`product`/`sep_by1` can be run to see its actual bytes.

Test modules (verified, not extracted):

| Module | Role |
|--------|------|
| `Data.Codec.Test.Roundtrip` | Pure roundtrip and error-path property tests (121). |
| `Data.Codec.Test.Bytes` | Byte-level **golden** tests (29): literal bytes for every leaf, both directions, plus consumed counts. Catches a migration that moves bytes while keeping the laws. |
| `Data.Codec.Test.Pulse` | Buffer-based roundtrip + error tests for the Pulse leaf (10). |
| `Data.Codec.Test.Integration` | Binds every test + lemma, enforcing coverage. |

See `CHANGELOG.md` for what has changed, and `LICENSE.md` for the terms
(**dual-licensed**: AGPL-3.0-or-later, or a commercial license from the author —
the commercial terms are at the top).
