module

public import SymPlGH.Algorithm.Pfaffian.EvenBlockFamilyIndex

/-!
# Vertex-labelled positions in an ordered Pfaffian block family

The recursive block index can be flattened to a dependent sum over
the list's numeric block positions. The equivalence preserves the
head-then-tail order of the list, including empty blocks.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

variable {K : Type} [Field K]

/-- The indices of a block family are the pairs of a block position and an index inside that block. -/
noncomputable def evenBlockFamilySigmaEquiv :
    (blocks : List (EvenSkewBlock K)) →
      EvenBlockFamilyIndex blocks ≃
        Σ index : Fin blocks.length,
          Fin (2 * (blocks.get index).pairs)
  | [] =>
      { toFun := fun position => position.elim
        invFun := fun position => position.1.elim0
        left_inv := fun position => position.elim
        right_inv := fun position => position.1.elim0 }
  | block :: rest =>
      { toFun := fun
          | .inl mode => ⟨0, mode⟩
          | .inr position =>
              let tail := evenBlockFamilySigmaEquiv rest position
              ⟨tail.1.succ, tail.2⟩
        invFun := fun position =>
          Fin.cases
            (motive := fun index : Fin (rest.length + 1) =>
              Fin (2 * ((block :: rest).get index).pairs) →
                EvenBlockFamilyIndex (block :: rest))
            (fun mode => .inl mode)
            (fun index mode =>
              .inr ((evenBlockFamilySigmaEquiv rest).symm
                ⟨index, mode⟩))
            position.1 position.2
        left_inv := by
          intro position
          cases position with
          | inl mode => rfl
          | inr position =>
              simp only
              generalize h : evenBlockFamilySigmaEquiv rest position = indexed
              cases indexed with
              | mk index mode =>
                  change Sum.inr
                    ((evenBlockFamilySigmaEquiv rest).symm
                      ⟨index, mode⟩) = Sum.inr position
                  have hinv :
                      (evenBlockFamilySigmaEquiv rest).symm
                        ⟨index, mode⟩ = position := by
                    rw [← h]
                    exact (evenBlockFamilySigmaEquiv rest).symm_apply_apply position
                  rw [hinv]
        right_inv := by
          intro position
          rcases position with ⟨index, mode⟩
          cases index using Fin.cases with
          | zero => rfl
          | succ index =>
              change
                (⟨((evenBlockFamilySigmaEquiv rest)
                    ((evenBlockFamilySigmaEquiv rest).symm
                      ⟨index, mode⟩)).1.succ,
                  ((evenBlockFamilySigmaEquiv rest)
                    ((evenBlockFamilySigmaEquiv rest).symm
                      ⟨index, mode⟩)).2⟩ :
                  Σ i : Fin (block :: rest).length,
                    Fin (2 * ((block :: rest).get i).pairs)) = _
              have htail :=
                (evenBlockFamilySigmaEquiv rest).apply_symm_apply
                  (⟨index, mode⟩ :
                    Σ i : Fin rest.length,
                      Fin (2 * (rest.get i).pairs))
              apply Sigma.ext
              · exact congrArg Fin.succ (Sigma.mk.inj htail).1
              · exact (Sigma.mk.inj htail).2 }

/-- Under the explicit list-position equivalence, the recursive
assembled matrix is the dependent block diagonal matrix. -/
theorem evenBlockFamilyIndexedMatrix_eq_sigmaDiagonal
    (blocks : List (EvenSkewBlock K))
    (i j : EvenBlockFamilyIndex blocks) :
    evenBlockFamilyIndexedMatrix blocks i j =
      Matrix.blockDiagonal'
        (fun index : Fin blocks.length =>
          (blocks.get index).matrix)
        (evenBlockFamilySigmaEquiv blocks i)
        (evenBlockFamilySigmaEquiv blocks j) := by
  induction blocks with
  | nil => exact i.elim
  | cons block rest ih =>
      cases i with
      | inl i =>
          cases j with
          | inl j =>
              simp [evenBlockFamilyIndexedMatrix,
                evenBlockFamilySigmaEquiv,
                Matrix.fromBlocks, Matrix.blockDiagonal'_apply]
              rfl
          | inr j =>
              simp [evenBlockFamilyIndexedMatrix,
                evenBlockFamilySigmaEquiv,
                Matrix.fromBlocks, Matrix.blockDiagonal'_apply]
              intro h
              exact ((Fin.succ_ne_zero _) h.symm).elim
      | inr i =>
          cases j with
          | inl j =>
              simp [evenBlockFamilyIndexedMatrix,
                evenBlockFamilySigmaEquiv,
                Matrix.fromBlocks, Matrix.blockDiagonal'_apply]
          | inr j =>
              simp [evenBlockFamilyIndexedMatrix,
                evenBlockFamilySigmaEquiv,
                Matrix.fromBlocks, Matrix.blockDiagonal'_apply,
                ih]

/-- The canonical numeric order of the family, retaining each block
label and each within-block numeric position. -/
noncomputable def evenBlockFamilySigmaFinEquiv
    (blocks : List (EvenSkewBlock K)) :
    Fin (2 * evenBlockFamilyPairs blocks) ≃
      Σ index : Fin blocks.length,
        Fin (2 * (blocks.get index).pairs) :=
  (evenBlockFamilyIndexEquiv blocks).trans
    (evenBlockFamilySigmaEquiv blocks)

/-- The ordered family Pfaffian product in dependent block-diagonal
notation. The equivalence fixes the matrix order and therefore the
sign of the product. -/
theorem pfaffian_evenBlockFamilySigmaDiagonal
    [CharZero K]
    (blocks : List (EvenSkewBlock K)) :
    pfaffian (fun i j : Fin (2 * evenBlockFamilyPairs blocks) =>
      Matrix.blockDiagonal'
        (fun index : Fin blocks.length =>
          (blocks.get index).matrix)
        (evenBlockFamilySigmaFinEquiv blocks i)
        (evenBlockFamilySigmaFinEquiv blocks j)) =
      (blocks.map fun block => pfaffian block.matrix).prod := by
  have hmatrix :
      (fun i j : Fin (2 * evenBlockFamilyPairs blocks) =>
        Matrix.blockDiagonal'
          (fun index : Fin blocks.length =>
            (blocks.get index).matrix)
          (evenBlockFamilySigmaFinEquiv blocks i)
          (evenBlockFamilySigmaFinEquiv blocks j)) =
        (fun i j => evenBlockFamilyIndexedMatrix blocks
          (evenBlockFamilyIndexEquiv blocks i)
          (evenBlockFamilyIndexEquiv blocks j)) := by
    funext i j
    exact (evenBlockFamilyIndexedMatrix_eq_sigmaDiagonal
      blocks _ _).symm
  rw [hmatrix]
  exact pfaffian_evenBlockFamilyIndexedMatrix blocks

end SymPlGH.Algorithm.Pfaffian
