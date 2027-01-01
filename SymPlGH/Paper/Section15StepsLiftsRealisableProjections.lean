module

public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutPlace

/-!
# Section 15.11, group D8: the places are realisable central projections (Lemma 15.45)

At the matrices of the shores, a place `p_c = γ_𝔩(e_a) γ_𝔯(e_b)` of the distinguished classes is a central
idempotent of the list algebra whose left multiplication is self-adjoint and realisable on `𝒩 ⊗ ∅`: the left
multiplication by `p_c` is the diagonal projection onto the lists with the labels `a` at `𝔩` and `b` at `𝔯`, and it is
realisable as the product of the realisable left multiplications by the two projections `γ_𝔩(e_a)`, `γ_𝔯(e_b)`.

* `frameProd_place_self`: `p_c p_c = p_c`;
* `listLeft_place_herm`: `L_{p_c}^* = L_{p_c}`;
* `realisableCentralProjection_place`: every place is a realisable central projection (Lemma 15.45).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Place

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- A vector of the list algebra is the row sum of its left multiplication. -/
theorem listLeft_rowSum_eq (η : F.Tup sort → ℂ) (z : F.Tup sort) : ∑ g, listLeft F sort η z g = η z := by
  simp only [listLeft, SymPlGH.Evaluation.Odd.Structure.leftMulM, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_mul_unit sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **A place is an idempotent of the list algebra**, when its two labels carry the point flips. -/
theorem frameProd_place_self {l r : Fin N} {a : F.X (sort l)} {b : F.X (sort r)} (fa : F.PointFlips (sort l) a)
    (fb : F.PointFlips (sort r) b) :
    F.frameProd sort (place F sort l r a b) (place F sort l r a b) = place F sort l r a b := by
  have h : listLeft F sort (F.frameProd sort (place F sort l r a b) (place F sort l r a b)) =
      listLeft F sort (place F sort l r a b) := by
    rw [listLeft_mul, listLeft_place sort fa fb, placeInd_idem]
  funext z
  rw [← listLeft_rowSum_eq sort (F.frameProd sort (place F sort l r a b) (place F sort l r a b)) z, h,
    listLeft_rowSum_eq]

/-- **The left multiplication by a place is self-adjoint**, when its two labels carry the point flips. -/
theorem listLeft_place_herm {l r : Fin N} {a : F.X (sort l)} {b : F.X (sort r)} (fa : F.PointFlips (sort l) a)
    (fb : F.PointFlips (sort r) b) :
    (listLeft F sort (place F sort l r a b))ᴴ = listLeft F sort (place F sort l r a b) := by
  rw [listLeft_place sort fa fb, placeInd_herm]

end Place

section Charged

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer roots conj keep in
/-- **Lemma 15.45: a place is a realisable central projection.** The place `p_c` of the distinguished classes is
central, idempotent, its left multiplication is self-adjoint, and the left multiplication `L_{p_c} ⊗ 1` on
`𝒩 ⊗ ∅` is realisable. -/
theorem realisableCentralProjection_place (positive : 0 < q) {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) :
    RealisableCentralProjection M sort pc := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  have hreal := (kindList_place_actions_realisable M xfer roots sort conj keep hpc
    ((shoreKindCharts M).strCarrier []) ((shoreKindCharts M).legString [])
    (legString_wire (M := M) C positive []) (fun s => strCarrier_pass_mem_side M xfer C positive s [])).1
  obtain ⟨lnum, rnum, hls, hrs, a, b, ha, hb, rfl⟩ := hpc
  have fa := shore_flipsL M hls ha
  have fb := shore_flipsR M hrs hb
  exact ⟨place_central sort fa fb, frameProd_place_self sort fa fb, listLeft_place_herm sort fa fb, hreal⟩

end Charged

end SymPlGH.Paper.Section15Steps
