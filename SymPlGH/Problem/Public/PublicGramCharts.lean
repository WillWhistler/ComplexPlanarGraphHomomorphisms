module

public import SymPlGH.Core.GramComponentReindex
public import SymPlGH.Problem.Paid.PaidWeightedGramCharts
public import SymPlGH.Problem.TwoSorted.TwoSortedQuotientRank
public import SymPlGH.Problem.PrimeIsingTypedSideTables

/-!
# Top Gram charts in the public colour order

The fixed side domains and their original colour numberings
transport the paid weighted Gram charts to the public block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Core
open scoped Classical Matrix

variable {l r : ℕ}

/-- The original physical table at the exact complex embedding. -/
def Presentation.complexMatrix (P : Presentation l r) : Matrix (Fin l) (Fin r) ℂ :=
  fun i j => P.field.complexEmbedding (P.block i j)

private abbrev sourceTables (P : Presentation l r) : Fin 1 → Matrix (Fin (l+r)) (Fin (l+r)) P.field.K :=
  fun _ => P.symmetricBlockPresentation.interaction.table

private theorem crossLabel_block (P : Presentation l r) (i : Fin l) (j : Fin r) :
    sourceTables P 0 (leftDomainNumbering l r i).val (rightDomainNumbering l r j).val = P.block i j :=
  symmetricBlock_left_right P.block i j

set_option backward.isDefEq.respectTransparency false in
/-- The two Gram shores of every zero-free nonhard public block have
a common positive top eigenvalue and one eigendirection per component.
The two component counts agree. -/
theorem publicZeroFreeBlock_weightedGramCharts
    [Nonempty (Fin l)] [Nonempty (Fin r)] (P : Presentation l r)
    (zeroFree : ∀ i j, P.block i j ≠ 0)
    (notHard : ¬ IsTuringHard P.symmetricBlockPresentation) :
    let A := P.complexMatrix
    ∃ (m n : ℕ) (left : GramComponentRowSumChart (A * Aᴴ) (Fin m))
      (right : GramComponentRowSumChart (Aᴴ * A) (Fin n)),
      m = n ∧ left.cap = right.cap := by
  let D := crossDomains l r
  let e := leftDomainNumbering l r
  let f := rightDomainNumbering l r
  let _ : Nonempty (D 0) := ⟨e (Classical.choice inferInstance)⟩
  let _ : Nonempty (D 1) := ⟨f (Classical.choice inferInstance)⟩
  have live (x : D 0) (y : D 1) : sourceTables P 0 x.val y.val ≠ 0 := by
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := f.surjective y
    rw [crossLabel_block]
    exact zeroFree i j
  obtain ⟨m,⟨left⟩⟩ := paidZeroFreeBlock_leftWeightedGramChart P.symmetricBlockPresentation
    P.field (sourceTables P) Fin.elim0 D sidePolicies emptyPolicies 0 0 1 zero_ne_one
    live (crossTypedPublicFieldFiniteQuery P) notHard
  obtain ⟨n,⟨right⟩⟩ := paidZeroFreeBlock_rightWeightedGramChart P.symmetricBlockPresentation
    P.field (sourceTables P) Fin.elim0 D sidePolicies emptyPolicies 0 0 1 zero_ne_one
    live (crossTypedPublicFieldFiniteQuery P) notHard
  let W : Matrix (D 0) (D 1) ℂ := fun x y =>
    P.field.complexEmbedding (sourceTables P 0 x.val y.val)
  let A := P.complexMatrix
  have read : W.submatrix e f = A := by
    ext i j
    exact congrArg P.field.complexEmbedding (crossLabel_block P i j)
  have leftRead : (W * Wᴴ).submatrix e e = A * Aᴴ := by
    rw [← Matrix.submatrix_mul_equiv W Wᴴ e f e,← Matrix.conjTranspose_submatrix,read]
  have rightRead : (Wᴴ * W).submatrix f f = Aᴴ * A := by
    rw [← Matrix.submatrix_mul_equiv Wᴴ W f e f,← Matrix.conjTranspose_submatrix,read]
  let L : GramComponentRowSumChart (A * Aᴴ) (Fin m) := leftRead ▸ left.reindex e
  let R : GramComponentRowSumChart (Aᴴ * A) (Fin n) := rightRead ▸ right.reindex f
  have count := gramSimilarityComponentCount_eq A L R
  exact ⟨m,n,L,R,by simpa only [Fintype.card_fin] using count,gramSimilarityCaps_eq A L R⟩

end SymPlGH.TwoSorted
