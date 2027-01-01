module

public import SymPlGH.Core.InterleavedCopyOrderedPassage

/-!
# Naturality of the independent COPY merge

Adjoints identify the merge as the horizontal product of
one-wire merges. Its passage law follows from the local
merge law directly.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
/-- The adjoint of a horizontal cable matrix is the horizontal matrix of the adjoints. -/
theorem horizontalCableMatrix_adjoint {a b c d : ℕ}
    (M : Matrix (Fin b → C) (Fin a → C) ℂ) (N : Matrix (Fin d → C) (Fin c → C) ℂ) :
    (horizontalCableMatrix M N)ᴴ = horizontalCableMatrix Mᴴ Nᴴ := by
  rw [horizontalCableMatrix, horizontalCableMatrix, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker]

omit [Fintype C] in
private theorem interleavedCableMerge_step (n : ℕ) :
    ((interleavedCableCopy (C := C) (n + 1))ᴴ).submatrix id
        (cableAssignmentEquiv (by omega : (n + n) + 2 = (n + 1) + (n + 1))) =
      horizontalCableMatrix (interleavedCableCopy n)ᴴ (interleavedCableCopy 1)ᴴ := by
  simpa only [Matrix.conjTranspose_submatrix, horizontalCableMatrix_adjoint] using
    congrArg Matrix.conjTranspose (interleavedCableCopy_step (C := C) n)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Naturality of the one-wire merge extends to any cable. -/
theorem interleavedCableMerge_orderedPassNatural
    (pass : Matrix (Y × C) (C × Y) ℂ)
    (oneWire : MatrixPassNatural (orderedCablePassage pass 2) (orderedCablePassage pass 1)
      (interleavedCableCopy (C := C) 1)ᴴ) (n : ℕ) :
    MatrixPassNatural (orderedCablePassage pass (n + n)) (orderedCablePassage pass n)
      (interleavedCableCopy (C := C) n)ᴴ := by
  induction n with
  | zero =>
    have empty : interleavedCableCopy (C := C) 0 = 1 := by
      ext x y
      rw [interleavedCableCopy_apply, Matrix.one_apply]
      have xy : x = y := funext fun i => Fin.elim0 i
      have copy : x = Core.interleavedCableCopyRow 0 y := funext fun i => Fin.elim0 i
      rw [ite_eq_left xy, ite_eq_left copy]
    rw [empty, Matrix.conjTranspose_one]
    exact MatrixPassNatural.one (orderedCablePassage pass 0)
  | succ n ih =>
    let h : (n + n) + 2 = (n + 1) + (n + 1) := by omega
    have placed := MatrixPassNatural.horizontalCableMatrix pass ih oneWire
    rw [← interleavedCableMerge_step n] at placed
    have moved := MatrixPassNatural.change_cable_width pass placed h.symm rfl
    rw [Matrix.submatrix_submatrix] at moved
    have cancel : (cableAssignmentEquiv (C := C) h : _ → _) ∘ cableAssignmentEquiv h.symm = id := by
      funext x
      change cableAssignmentEquiv h (cableAssignmentEquiv h.symm x) = x
      rw [← cableAssignmentEquiv_symm (C := C) h, Equiv.apply_symm_apply]
    simpa only [cancel, Function.id_comp, cableAssignmentEquiv_refl, Equiv.coe_refl,
      Matrix.submatrix_id_id] using moved

end SymPlGH.CopyPartition
