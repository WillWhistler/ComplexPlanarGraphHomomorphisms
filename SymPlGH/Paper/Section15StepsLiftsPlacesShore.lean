module

public import SymPlGH.Paper.Section15StepsLiftsUnique
public import SymPlGH.Paper.Section15StepsLiftsEmpty
public import SymPlGH.Paper.Section15StepsLiftsJunctions

/-!
# Section 15.11, Lemma 15.45 (10a) at the places of the distinguished classes

At a place `p_c` of the distinguished classes the passages of a lift are unique (Lemma 15.43(iv)), so the
passage through the empty string is the canonical identification, and the first two statements of
Lemma 15.45 hold from the rules (L1) and (L4) alone.

* `liftPassage_empty_shore`: `R_{X,∅}` passes the identity of `𝒩` unchanged.
* `lift_places_shore`, `lift_junctions_shore`: the first two statements of Lemma 15.45.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **The passage of a lift at a place of the distinguished classes through the empty string is the
canonical identification.** -/
theorem liftPassage_empty_shore (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {lnum rnum : Fin N} (hl : sort lnum = false) (hr : sort rnum = true)
    {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) Xo cX) :
    liftPassage_empty_statement Y :=
  liftPassage_empty Y (liftPassage_statement_shore M hl hr ha hb Y)

/-- **Lemma 15.45, first statement, at a place of the distinguished classes**: every realisable central
projection acts in the same way from the left and from the right on the lift. -/
theorem lift_places_shore (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {lnum rnum : Fin N} (hl : sort lnum = false) (hr : sort rnum = true)
    {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) Xo cX)
    (hL4 : rule_L4 Y) (y : CodeFamily.Tup (shoreFamily M) sort → ℂ) (hy : RealisableCentralProjection M sort y) :
    Y.Λ.bim.l y = Y.Λ.bim.r y :=
  lift_places Y hL4 (liftPassage_empty_shore M hl hr ha hb Y) y hy

/-- **Lemma 15.45, second statement, at a place of the distinguished classes**: the passage of the lift
commutes with the action of a realisable central projection at every junction. -/
theorem lift_junctions_shore (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {lnum rnum : Fin N} (hl : sort lnum = false) (hr : sort rnum = true)
    {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) Xo cX)
    (hL1 : rule_L1 Y) (hL4 : rule_L4 Y) (y : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (hy : RealisableCentralProjection M sort y) (S S' : List Bool) :
    relRule Y (S ++ S') (junctionAction (shoreKindCharts M) sort S S' y) :=
  lift_junctions Y hL1 hL4 (liftPassage_empty_shore M hl hr ha hb Y) y hy S S'

end SymPlGH.Paper.Section15Steps
