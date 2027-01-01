module

public import SymPlGH.Paper.Section15CentreWireRelations

@[expose] public section

attribute [local simp] Function.swap

/-!
# The marks at a corner under the numbering (Lemma 15.17(b), step 15.p.4)

Let `U` be an isometry of coordinates of the centre-refined reference whose range projection `Q = U Uᴴ` lies under the
numbering projection, acts on the reference opened by the host as a left multiplication, and commutes with the marks.
Compressed by `U`, the summand columns `s_i` multiply as orthogonal idempotents (`mark_product`) and sum to the unit of
the algebra of the marks (`mark_sum`): distinct copies carry distinct points, and the copies exhaust the points.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} {W : FineCentreWire c}

namespace CentreWireRelations

variable (Rl : CentreWireRelations W) {r' : ℕ} {U : Matrix W.centreRef.X (Fin r') ℂ} (hU : Uᴴ * U = 1)
  (hQh : U * Uᴴ * W.numbering = U * Uᴴ)

/-- The compression by `U` beside the host. -/
abbrev compress (U : Matrix W.centreRef.X (Fin r') ℂ) :
    Matrix (Fin r' × W.host.Y) (W.centreRef.X × W.host.Y) ℂ :=
  Uᴴ ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)

/-- The range projection of `U` beside the host. -/
abbrev rangeProj (U : Matrix W.centreRef.X (Fin r') ℂ) :
    Matrix (W.centreRef.X × W.host.Y) (W.centreRef.X × W.host.Y) ℂ :=
  (U * Uᴴ) ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)

include hU in
theorem compress_rangeProj : compress U * rangeProj U = compress U := by
  unfold compress rangeProj
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hU, Matrix.one_mul]

include hU hQh in
theorem rangeProj_numbering :
    rangeProj U * (W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) = rangeProj U := by
  unfold rangeProj
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQh]

theorem summand_eq (i : Fin W.z) : W.summandCol i = towerMark W i * W.markUnit :=
  (leftAction_unit W.markMul_laws (W.summandCol i)).symm

include Rl hU hQh in
/-- **The compressed summand columns sum to the compressed unit of the algebra of the marks.** -/
theorem mark_sum : ∑ i, compress U * W.summandCol i = compress U * W.markUnit := by
  have hs := Rl.numbering_sum_marks
  have hc : compress U * rangeProj U * (W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) = compress U := by
    rw [Matrix.mul_assoc, rangeProj_numbering hU hQh, compress_rangeProj hU]
  calc ∑ i, compress U * W.summandCol i = compress U * (∑ i, towerMark W i) * W.markUnit := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [summand_eq, Matrix.mul_assoc]
    _ = compress U * rangeProj U * (W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) *
          (∑ i, towerMark W i) * W.markUnit := by rw [hc]
    _ = compress U * W.markUnit := by
        rw [Matrix.mul_assoc (compress U * rangeProj U), hs, hc]

variable (hQL : frobeniusLeftAction W.markMul (rangeProj U * W.markUnit) = rangeProj U)
  (hcomm : ∀ i, rangeProj U * towerMark W i = towerMark W i * rangeProj U)

include Rl hU hQh hQL hcomm in
/-- **The compressed summand columns multiply as orthogonal idempotents** in the algebra of the marks. -/
theorem mark_product (i j : Fin W.z) :
    compress U * (frobeniusLeftAction W.markMul (rangeProj U * W.summandCol i) * (rangeProj U * W.summandCol j)) =
      if i = j then compress U * W.summandCol i else 0 := by
  have hL : frobeniusLeftAction W.markMul (rangeProj U * W.summandCol i) = rangeProj U * towerMark W i := by
    conv_lhs => rw [← hQL]
    rw [leftAction_leftAction W.markMul_laws, hQL]
  have hQQ : rangeProj U * rangeProj U = rangeProj U := by
    unfold rangeProj
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc U, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  have hc : compress U * rangeProj U * (W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) = compress U := by
    rw [Matrix.mul_assoc, rangeProj_numbering hU hQh, compress_rangeProj hU]
  have key : compress U * (frobeniusLeftAction W.markMul (rangeProj U * W.summandCol i) *
      (rangeProj U * W.summandCol j)) =
      compress U * rangeProj U * (W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) *
        (towerMark W i * towerMark W j) * W.markUnit := by
    rw [hL, summand_eq j, hc]
    calc compress U * (rangeProj U * towerMark W i * (rangeProj U * (towerMark W j * W.markUnit)))
        = compress U * rangeProj U * rangeProj U * (towerMark W i * towerMark W j) * W.markUnit := by
          rw [Matrix.mul_assoc (rangeProj U) (towerMark W i), ← Matrix.mul_assoc (towerMark W i) (rangeProj U),
            ← hcomm i]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [compress_rangeProj hU, compress_rangeProj hU]
  rw [key]
  split_ifs with hij
  · subst hij
    have h1 : towerMark W i * towerMark W i = towerMark W i := by
      have := Rl.q_idem i
      rwa [Rl.qL_eq] at this
    rw [h1, hc, Matrix.mul_assoc, ← summand_eq]
  · rw [Matrix.mul_assoc (compress U * rangeProj U), Rl.numbering_mark_mark hij, Matrix.mul_zero,
      Matrix.zero_mul]

end CentreWireRelations

end SymPlGH.Paper.Section15
