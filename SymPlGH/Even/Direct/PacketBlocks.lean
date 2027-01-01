module

public import SymPlGH.Even.Direct.Table.TableBlocks
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket

/-!
# The blocks of a packet letter

See Section 14. A
packet is a carrier `X` with passages of both strands natural for COPY (`NativeMarkedSourcePacket`):
its passage operators are written in the coordinates of the occupied chart of the packet, so their
blocks are the compressions of the physical passages by the chart (the `read` field of
`NativePacketPassage`). Numbering the carrier and the colours by `Fin` gives the blocks of the replay
table.

* `CheckerboardBlockProjections.reindex`: the operator magic laws are invariant under renumbering
  the carrier and the colours.
* `magicBlocks_of_passages`: a family of passages natural for COPY, one per listed letter (for a
  packet, `A.left.operator` with `A.left.blocks`, or `A.right.operator` with `A.right.blocks`),
  gives `MagicBlocks` for the table blocks after numbering.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped BigOperators Matrix

section Reindex

variable {X C X' C' : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [Fintype X'] [DecidableEq X'] [Fintype C'] [DecidableEq C']

/-- Renumber the carrier and the colours of a passage. -/
def reindexPassage (eX : X ≃ X') (eC : C ≃ C') (p : Matrix (X × C) (C × X) ℂ) : Matrix (X' × C') (C' × X') ℂ :=
  fun y c => p (eX.symm y.1, eC.symm y.2) (eC.symm c.1, eX.symm c.2)

omit [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype X'] [DecidableEq X'] [Fintype C']
  [DecidableEq C'] in
/-- The blocks of a reindexed passage are the reindexed blocks. -/
theorem passageBlock_reindexPassage (eX : X ≃ X') (eC : C ≃ C') (p : Matrix (X × C) (C × X) ℂ) (a x : C') :
    passageBlock (reindexPassage eX eC p) a x = (passageBlock p (eC.symm a) (eC.symm x)).submatrix eX.symm eX.symm :=
  rfl

/-- **The magic laws are invariant under renumbering.** -/
theorem CheckerboardBlockProjections.reindex (eX : X ≃ X') (eC : C ≃ C') {p : Matrix (X × C) (C × X) ℂ}
    (laws : CheckerboardBlockProjections p) : CheckerboardBlockProjections (reindexPassage eX eC p) where
  hermitian a x := by
    rw [passageBlock_reindexPassage]
    exact (laws.hermitian _ _).submatrix eX.symm
  rowProduct a x z := by
    simp only [passageBlock_reindexPassage, Matrix.submatrix_mul_equiv, laws.rowProduct, EmbeddingLike.apply_eq_iff_eq]
    split_ifs <;> simp
  columnProduct x a c := by
    simp only [passageBlock_reindexPassage, Matrix.submatrix_mul_equiv, laws.columnProduct,
      EmbeddingLike.apply_eq_iff_eq]
    split_ifs <;> simp
  rowSum a := by
    ext y z
    have e := congrFun (congrFun (laws.rowSum (eC.symm a)) (eX.symm y)) (eX.symm z)
    rw [Matrix.sum_apply] at e ⊢
    simp only [passageBlock_reindexPassage, Matrix.submatrix_apply]
    rw [Equiv.sum_comp eC.symm (fun x => passageBlock p (eC.symm a) x (eX.symm y) (eX.symm z)), e]
    simp [Matrix.one_apply]
  columnSum x := by
    ext y z
    have e := congrFun (congrFun (laws.columnSum (eC.symm x)) (eX.symm y)) (eX.symm z)
    rw [Matrix.sum_apply] at e ⊢
    simp only [passageBlock_reindexPassage, Matrix.submatrix_apply]
    rw [Equiv.sum_comp eC.symm (fun a => passageBlock p a (eC.symm x) (eX.symm y) (eX.symm z)), e]
    simp [Matrix.one_apply]

end Reindex

/-- **The magic laws of a family of passages after numbering** (Theorem 14.1): a passage through each
listed letter, natural for COPY, with its carrier numbered by `Fin (dim x.1)` and the colours by
`Fin q`, gives table blocks satisfying `MagicBlocks`. -/
theorem magicBlocks_of_passages {dim : ℕ → ℕ} {letters : List ℕ} {q : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (eI : I ≃ Fin q) (X : Letter → Type) [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    (eX : ∀ x, X x ≃ Fin (dim x.1)) (p : ∀ x, Matrix (X x × I) (I × X x) ℂ)
    (laws : ∀ x : Letter, x.1 ∈ letters → CheckerboardBlockProjections (p x)) :
    MagicBlocks dim letters q (fun x => natBlock (reindexPassage (eX x) eI (p x))) :=
  magicBlocks_of_checkerboard (fun x => reindexPassage (eX x) eI (p x))
    (fun x hx => SymPlGH.Record.Direct.CheckerboardBlockProjections.reindex (eX x) eI (laws x hx)) (fun _ _ => rfl)

end SymPlGH.Record.Direct
