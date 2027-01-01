module

public import SymPlGH.Core.GramComponentWeightedAnchor
public import SymPlGH.Problem.Public.PublicGramRowComponent

/-!
# The nonzero top Gram anchor of a public block

Paid restriction selects one component of the original left Gram.
The restricted right Gram then has one component. Transporting
the left gauge vector to that right Gram proves every entry of
the projected block is nonzero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open SymPlGH.Core
open scoped Classical Matrix

variable {l r : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary top chart of the original left Gram gives a
zero-free projected table. The restricted opposite charts are
constructed from the public oracle and need not have unit gauges. -/
theorem publicZeroFreeBlock_leftAnchor
    {I : Type} [Fintype I] [Nonempty (Fin r)] (P : Presentation l r)
    (zeroFree : ∀ i j, P.block i j ≠ 0)
    (notHard : ¬ IsTuringHard P.symmetricBlockPresentation)
    (left : GramComponentRowSumChart (P.complexMatrix * P.complexMatrixᴴ) I) :
    ∀ x y, (left.weightedTopProjection * P.complexMatrix) x y ≠ 0 := by
  intro x y
  let A := P.complexMatrix
  let S := {a : Fin l // left.component a = left.component x}
  let rows := (Fintype.equivFin S).symm
  let _ : Nonempty (Fin (Fintype.card S)) := ⟨rows.symm ⟨x,rfl⟩⟩
  have live (z : Fin l) : ∃ j, P.block z j ≠ 0 :=
    ⟨Classical.choice inferInstance,zeroFree z _⟩
  obtain ⟨Q,read,notHardQ⟩ := exists_nonhard_publicGramRowComponent P live
    left.component (left.component x) rows left.matrix_support notHard
  have zeroFreeQ (i : Fin (Fintype.card S)) (j : Fin r) : Q.block i j ≠ 0 := by
    apply (map_ne_zero Q.field.complexEmbedding).mp
    change Q.complexMatrix i j ≠ 0
    rw [read]
    exact (map_ne_zero P.field.complexEmbedding).mpr (zeroFree (rows i).val j)
  obtain ⟨_,n,_,right,_,_⟩ := publicZeroFreeBlock_weightedGramCharts Q zeroFreeQ notHardQ
  let W := GramComponentRowSumChart.componentCross A left (left.component x)
  have Wread : Q.complexMatrix = W.submatrix rows id := by
    ext i j
    exact read i j
  have sameRight : Q.complexMatrixᴴ * Q.complexMatrix = Wᴴ * W := by
    rw [Wread,Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv Wᴴ W id rows id, Matrix.submatrix_id_id]
  exact GramComponentRowSumChart.componentAnchor_row_nonzero A left x
    (sameRight ▸ right : GramComponentRowSumChart (Wᴴ * W) (Fin n)) y

/-- The two Gram charts, the positive top projector and the
zero-free anchor for every nonhard zero-free public cross block. -/
theorem publicZeroFreeBlock_topGramAnchor_core
    [Nonempty (Fin l)] [Nonempty (Fin r)] (P : Presentation l r)
    (zeroFree : ∀ i j, P.block i j ≠ 0)
    (notHard : ¬ IsTuringHard P.symmetricBlockPresentation) :
    let A := P.complexMatrix
    ∃ (m : ℕ) (left : GramComponentRowSumChart (A * Aᴴ) (Fin m))
      (right : GramComponentRowSumChart (Aᴴ * A) (Fin m)),
      left.cap = right.cap ∧
      (∀ x, 0 < (left.weightedTopProjection x x).re) ∧
      ∀ x y, (left.weightedTopProjection * A) x y ≠ 0 := by
  obtain ⟨m,n,left,right,count,cap⟩ := publicZeroFreeBlock_weightedGramCharts P zeroFree notHard
  subst n
  exact ⟨m,left,right,cap,left.weightedTopProjection_diagonal_pos,
    publicZeroFreeBlock_leftAnchor P zeroFree notHard left⟩

end SymPlGH.TwoSorted
