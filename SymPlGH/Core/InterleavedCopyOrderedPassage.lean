module

public import SymPlGH.Core.OrderedCablePassage
public import SymPlGH.Core.Physical.PhysicalRegularProduct

/-!
# Naturality of independent COPY along an ordered cable

The interleaved COPY of a cable is the horizontal product
of its one-wire COPY operations. The ordered passage
therefore intertwines it whenever the one-wire passage does.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
/-- The horizontal product of two cable matrices has, at concatenated indices, the product of their
    entries. -/
theorem horizontalCableMatrix_append_apply {a b c d : ℕ}
    (M : Matrix (Fin b → C) (Fin a → C) ℂ) (N : Matrix (Fin d → C) (Fin c → C) ℂ)
    (u : Fin b → C) (v : Fin d → C) (x : Fin a → C) (y : Fin c → C) :
    horizontalCableMatrix M N (Fin.append u v) (Fin.append x y) = M u x * N v y := by
  change (M ⊗ₖ N) ((Fin.appendEquiv b d).symm ((Fin.appendEquiv b d) (u, v)))
      ((Fin.appendEquiv a c).symm ((Fin.appendEquiv a c) (x, y))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]

omit [Fintype C] in
/-- Grouping the last two interleaved ports separately gives
one more horizontal COPY. -/
theorem interleavedCableCopy_step (n : ℕ) :
    (interleavedCableCopy (C := C) (n + 1)).submatrix
        (cableAssignmentEquiv (by omega : (n + n) + 2 = (n + 1) + (n + 1))) id =
      horizontalCableMatrix (interleavedCableCopy n) (interleavedCableCopy 1) := by
  let h : (n + n) + 2 = (n + 1) + (n + 1) := by omega
  let e : (Fin ((n + n) + 2) → C) ≃ (Fin ((n + 1) + (n + 1)) → C) := cableAssignmentEquiv h
  ext row column
  obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (n + n) 2).surjective row
  obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv n 1).surjective column
  change interleavedCableCopy (n + 1) (e (Fin.append u v)) (Fin.append x y) =
    horizontalCableMatrix (interleavedCableCopy n) (interleavedCableCopy 1) (Fin.append u v) (Fin.append x y)
  rw [horizontalCableMatrix_append_apply, interleavedCableCopy_apply, interleavedCableCopy_apply,
    interleavedCableCopy_apply]
  have first : Fin.append x y ∘ Fin.castSucc = x := by
    funext i
    exact Fin.append_left x y i
  have last : Fin.append x y (Fin.last n) = y 0 := Fin.append_right x y 0
  have tail : Core.interleavedCableCopyRow 1 y = fun _ => y 0 := by
    funext i
    fin_cases i <;> rfl
  have combine : e.symm (Core.interleavedCableCopyRow (n + 1) (Fin.append x y)) =
      Fin.append (Core.interleavedCableCopyRow n x) (Core.interleavedCableCopyRow 1 y) := by
    change Core.interleavedCableCopyRow (n + 1) (Fin.append x y) ∘ Fin.cast h = _
    rw [Core.interleavedCableCopyRow_succ, first, last, tail]
  have graph : e (Fin.append u v) = Core.interleavedCableCopyRow (n + 1) (Fin.append x y) ↔
      u = Core.interleavedCableCopyRow n x ∧ v = Core.interleavedCableCopyRow 1 y := by
    rw [← e.symm.injective.eq_iff, Equiv.symm_apply_apply, combine]
    change (Fin.appendEquiv (n + n) 2) (u, v) =
      (Fin.appendEquiv (n + n) 2) (Core.interleavedCableCopyRow n x, Core.interleavedCableCopyRow 1 y) ↔ _
    simp
  simp only [graph]
  by_cases left : u = Core.interleavedCableCopyRow n x
    <;> by_cases right : v = Core.interleavedCableCopyRow 1 y
    <;> simp [left, right]

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The one-wire COPY naturality equation extends to any
independently copied cable. -/
theorem interleavedCableCopy_orderedPassNatural
    (pass : Matrix (Y × C) (C × Y) ℂ)
    (oneWire : MatrixPassNatural (orderedCablePassage pass 1) (orderedCablePassage pass 2)
      (interleavedCableCopy (C := C) 1)) (n : ℕ) :
    MatrixPassNatural (orderedCablePassage pass n) (orderedCablePassage pass (n + n))
      (interleavedCableCopy (C := C) n) := by
  induction n with
  | zero =>
    have empty : interleavedCableCopy (C := C) 0 = 1 := by
      ext x y
      rw [interleavedCableCopy_apply, Matrix.one_apply]
      have xy : x = y := funext fun i => Fin.elim0 i
      have copy : x = Core.interleavedCableCopyRow 0 y := funext fun i => Fin.elim0 i
      rw [ite_eq_left xy, ite_eq_left copy]
    rw [empty]
    exact MatrixPassNatural.one (orderedCablePassage pass 0)
  | succ n ih =>
    let h : (n + n) + 2 = (n + 1) + (n + 1) := by omega
    have placed := MatrixPassNatural.horizontalCableMatrix pass ih oneWire
    rw [← interleavedCableCopy_step n] at placed
    have moved := MatrixPassNatural.change_cable_width pass placed rfl h.symm
    rw [Matrix.submatrix_submatrix] at moved
    have cancel : (cableAssignmentEquiv (C := C) h : _ → _) ∘ cableAssignmentEquiv h.symm = id := by
      funext x
      change cableAssignmentEquiv h (cableAssignmentEquiv h.symm x) = x
      rw [← cableAssignmentEquiv_symm (C := C) h, Equiv.apply_symm_apply]
    simpa only [cancel, Function.id_comp, cableAssignmentEquiv_refl, Equiv.coe_refl,
      Matrix.submatrix_id_id] using moved

end SymPlGH.CopyPartition
