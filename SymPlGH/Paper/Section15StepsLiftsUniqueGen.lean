module

public import SymPlGH.Paper.Section15StepsLiftsUnique
public import SymPlGH.Paper.Section15StepsLiftsTracesGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen

/-!
# Section 15.11, Lemma 15.43(iv): the passage of a lift through a string is unique, for charts with any leg

At a place of the distinguished classes and charts `K` of the shore whose legs obey the laws at the place
(`LegPlaceLaws`), two passages of a lift through a string agree.

* `liftPassage_unique_shoreGen`, `liftPassage_statement_shoreGen`.

Paper: Lemma 15.43(iv).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **The passage of a lift through a string is unique** (Lemma 15.43(iv)), at a place of the distinguished
classes and charts `K` with the laws of the legs. -/
theorem liftPassage_unique_shoreGen (M : pair.ShoreMatrices C finite charts)
    (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ}
    {sort : Fin N → Bool} {lnum rnum : Fin N} (hl : sort lnum = false) (hr : sort rnum = true)
    {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass)
    (L : LegPlaceLaws K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b)) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T))) ℂ}
    (Λ : LiftAt K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) Xo cX)
    (T : List Bool) {Rm Rm' : Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q T) × Λ.L)
      (Λ.L × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q T)) ℂ}
    (h : IsLiftPassage Λ T Rm) (h' : IsLiftPassage Λ T Rm') : Rm = Rm' := by
  have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  have hm := shore_size_ne_zero M
  exact liftPassage_unique Λ _ _ (mul_ne_zero hm hm)
    (legM_trace_shoreGen (K := K) M sort lnum rnum hl hr a b ha hb L)
    (legH_trace_shoreGen (K := K) M sort lnum rnum hl hr a b ha hb L) T h h'

/-- **Lemma 15.43(iv)** for an object with its lift at a place of the distinguished classes and its passages
through the strings, for charts `K` with the laws of the legs: for every string `T` there is exactly one
passage `R_{X,T}`. -/
theorem liftPassage_statement_shoreGen (M : pair.ShoreMatrices C finite charts)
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
    liftPassage_statement Y.Λ :=
  fun T => ⟨Y.R T, Y.isPass T, fun _ hR => liftPassage_unique_shoreGen M K hl hr ha hb L Y.Λ T hR (Y.isPass T)⟩

end SymPlGH.Paper.Section15Steps
