module

public import SymPlGH.Paper.Section15StepsLiftsTraces
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemmas 15.40 and 15.43: the traces of the legs, for charts with any leg

The traces `Tr(l(p_c) r(e_a)) = m` on `𝒩 ⊗ V` and `Tr(l(e_b) r(p_c)) = m` on `𝒩 ⊗ Vᵛ`, `m = |S| |T| / q`,
for charts `K` of the shore whose legs obey the laws at the place (`LegPlaceLaws`).

* `legM_trace_shoreGen`, `legH_trace_shoreGen`.

Paper: Lemma 15.40; Lemma 15.43.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **The leg `M` against the right action**, at a place of the distinguished classes, for charts `K` with the
laws of the legs: `Tr(l(p_c) r(e_a)) = m` on `𝒩 ⊗ V`, `m = |S| |T| / q`. -/
theorem legM_trace_shoreGen (M : pair.ShoreMatrices C finite charts)
    (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ}
    (sort : Fin N → Bool) (lnum rnum : Fin N) (hl : sort lnum = false) (hr : sort rnum = true)
    (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)) (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum))
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass)
    (L : LegPlaceLaws K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b))
    (e : CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort) :
    (legMs sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) *
        adjRight _ sort (K.strCarrier [true]) (Pi.single e 1)).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  rw [legMs, trace_single, (L.placesFull true _).1, trace_listLeft_single, mul_one]

/-- **The leg `H` against the left action**, at a place of the distinguished classes, for charts `K` with the
laws of the legs: `Tr(l(e_b) r(p_c)) = m` on `𝒩 ⊗ Vᵛ`. -/
theorem legH_trace_shoreGen (M : pair.ShoreMatrices C finite charts)
    (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ}
    (sort : Fin N → Bool) (lnum rnum : Fin N) (hl : sort lnum = false) (hr : sort rnum = true)
    (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)) (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum))
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass)
    (L : LegPlaceLaws K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b))
    (e : CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort) :
    (adjLeft (Y := strType q [false]) _ sort (Pi.single e 1) *
        legHs K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b)).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  rw [legHs, Matrix.trace_mul_comm, trace_single', (L.placesFull false _).2, trace_listLeft_single, mul_one]

end SymPlGH.Paper.Section15Steps
