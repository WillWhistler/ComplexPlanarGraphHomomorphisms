module

public import SymPlGH.Even.Direct.ReadLayers
public import SymPlGH.Even.Direct.Compile.CompileForced
public import SymPlGH.Even.Direct.Even.EvenRouteAdjoints
public import SymPlGH.Even.Direct.Even.EvenRouteForced
public import SymPlGH.Even.Direct.Regions

/-!
# The strip of a rail as a table entry over the even record datum

Lemma 14.23 (the strip `p_W` of a strand on an old word), Lemma 14.37, Lemma 14.34.

Over the even record datum of the route, let the datum carry, for every letter `z`, a coupon passing the dual rail
`A_sᵛ` through `z` from the right: input `[lo z, lo (A_s, true)]`, output `[lo (A_s, true), lo z]`, with the entry
at `([m, a'], [a, i])` the strand block `h^(zᵛ)_(m i)(a, a')` of the table (`rotRailEntry`) for the letters `z` of
the names. Then the strip of the datum on `leg Y`, `Y` a word of letters of the names (`bentStrip` with read letter
cups and these coupons), has the entries of the strip coupon of the table (`mapRep_stripDatum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} [StarRing L.K]

/-- The entry of the passage of the dual rail of the shore `s` through the letter `z`, from the right: at
`([m, a'], [a, i])` the strand block `h^(zᵛ)_(m i)(a, a')`, the output index of the block on the letter read at the
input (Theorem 14.1). -/
def rotRailEntry (T : ReplayTable L.K) (s : Bool) (z : Letter) (o i : List ℕ) : L.K :=
  T.pass s (dualLetter z) (o.headD 0) (i.getD 1 0) (i.headD 0) (o.getD 1 0)

namespace EvenDatumCore

variable {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore L.K L.complexEmbedding names dimOf)
  {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- The datum letter of a dual letter is the dual datum letter. -/
theorem lo_dualLetter (a : Letter) :
    C.lo (dualLetter a) = (C.datum f conj).dual (C.lo a) := C.lo_dual a

/-- A letter and its dual have the same dimension in the datum. -/
theorem dim_lo_dualLetter (a : Letter) :
    (C.datum f conj).letterDim (C.lo (dualLetter a)) = (C.datum f conj).letterDim (C.lo a) := by
  change C.dim (C.lo (dualLetter a)) = C.dim (C.lo a)
  rw [C.lo_dual a]
  exact C.dim_dual _

variable (T : ReplayTable L.K) (s : Bool) (rotIdx : Letter → Fin C.coupons)
  (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
  (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])

include rotIn in
/-- The inputs of a rotation coupon are the letter and the dual strand. -/
theorem rot_input (z : Letter) :
    (C.datum f conj).signature.input (C.tableCoupon f conj (rotIdx z)) = [C.lo z, C.lo (T.L.strand s, true)] := by
  rw [C.tableCoupon_input, rotIn]

include rotOut in
/-- The outputs of a rotation coupon are the dual strand and the letter. -/
theorem rot_output (z : Letter) :
    (C.datum f conj).signature.output (C.tableCoupon f conj (rotIdx z)) = [C.lo (T.L.strand s, true), C.lo z] := by
  rw [C.tableCoupon_output, rotOut]

end EvenDatumCore

/-- The strip coupon of the table at the shore `s` is the strip entry of the passage of `A_s` (Section 14). -/
theorem ReplayTable.alphabet_strip (T : ReplayTable L.K) (s : Bool) (U V : Word) (o i : List ℕ) :
    T.alphabet.coupon (T.strip s) U V o i = ReplayTable.stripEntry T.q (T.pass s) V o := by
  cases s
  · simp [ReplayTable.alphabet]
  · have h : T.strip true ≠ T.strip false := fun e => T.stripDistinct.1 e.symm
    simp [ReplayTable.alphabet, h]

/-- The COPY coupon of the table has the entry `1` exactly when all legs carry one colour (Theorem 14.1). -/
theorem ReplayTable.alphabet_copy (T : ReplayTable L.K) (U V : Word) (o i : List ℕ) :
    T.alphabet.coupon T.L.copy U V o i = if AllEqual o then 1 else 0 :=
  T.alphabet_coupon_copy U V o i

end SymPlGH.Record.Direct
