module

public import SymPlGH.Paper.Section15StepsLiftsUniqueGen
public import SymPlGH.Paper.Section15StepsLiftsEmptyGen
public import SymPlGH.Paper.Section15StepsLiftsJunctionsGen

/-!
# Section 15.11, Lemma 15.45 at a place of the distinguished classes, for charts with any leg

At a place of the distinguished classes and charts `K` of the shore whose legs obey the laws at the place
(`LegPlaceLaws`): the passage of a lift through the empty string is the canonical identification, every
realisable central projection acts in the same way from the left and from the right on the lift, and the passage
of the lift commutes with its action at every junction.

* `liftPassage_empty_shoreGen`, `lift_places_shoreGen`, `lift_junctions_shoreGen`.

Paper: Lemma 15.43(iv); Lemma 15.45.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **The passage of a lift at a place of the distinguished classes through the empty string is the
canonical identification**, for charts `K` with the laws of the legs. -/
theorem liftPassage_empty_shoreGen (M : pair.ShoreMatrices C finite charts)
    (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ}
    {sort : Fin N → Bool} {lnum rnum : Fin N} (hl : sort lnum = false) (hr : sort rnum = true)
    {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass)
    (L : LegPlaceLaws K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b)) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort)
      (pc := place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) Xo cX) :
    liftPassage_empty_statementGen (K := K) Y :=
  liftPassage_emptyGen (K := K) Y (liftPassage_statement_shoreGen M K hl hr ha hb L Y)

/-- **Lemma 15.45, first statement, at a place of the distinguished classes**, for charts `K` with the laws of
the legs: every realisable central projection acts in the same way from the left and from the right on the
lift. -/
theorem lift_places_shoreGen (M : pair.ShoreMatrices C finite charts)
    (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ}
    {sort : Fin N → Bool} {lnum rnum : Fin N} (hl : sort lnum = false) (hr : sort rnum = true)
    {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass)
    (L : LegPlaceLaws K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b)) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort)
      (pc := place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) Xo cX)
    (hL4 : rule_L4Gen (K := K) Y) (y : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (hy : RealisableCentralProjectionGen M K sort y) :
    Y.Λ.bim.l y = Y.Λ.bim.r y :=
  lift_placesGen (K := K) Y hL4 (liftPassage_empty_shoreGen M K hl hr ha hb L Y) y hy

/-- **Lemma 15.45, second statement, at a place of the distinguished classes**, for charts `K` with the laws of
the legs: the passage of the lift commutes with the action of a realisable central projection at every
junction. -/
theorem lift_junctions_shoreGen (M : pair.ShoreMatrices C finite charts)
    (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ}
    {sort : Fin N → Bool} {lnum rnum : Fin N} (hl : sort lnum = false) (hr : sort rnum = true)
    {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass)
    (L : LegPlaceLaws K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b)) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort)
      (pc := place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) Xo cX)
    (hL1 : rule_L1Gen (K := K) Y) (hL4 : rule_L4Gen (K := K) Y) (y : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (hy : RealisableCentralProjectionGen M K sort y) (S S' : List Bool) :
    relRuleGen (K := K) Y (S ++ S') (junctionAction K sort S S' y) :=
  lift_junctionsGen (K := K) Y hL1 hL4 (liftPassage_empty_shoreGen M K hl hr ha hb L Y) y hy S S'

end SymPlGH.Paper.Section15Steps
