module

public import SymPlGH.Core.LocalCopyProjectionPlacement
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Duplicating the final wire

The COPY inclusion appends the value of the final position and acts
by the identity on earlier positions. Its image is the diagonal test
on the copied pair.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C K : Type*} [Fintype C] [DecidableEq C] [CommSemiring K]

/-- The tuple obtained by copying its last value into a new
final position. -/
def appendLastCopy {n : ℕ} (x : Fin (n + 1) → C) : Fin (n + 2) → C :=
  Fin.snoc x (x (Fin.last n))

omit [Fintype C] [DecidableEq C] in
/-- Removing the duplicated final value recovers the original tuple. -/
@[simp] theorem appendLastCopy_init {n : ℕ} (x : Fin (n + 1) → C) :
    Fin.init (appendLastCopy x) = x := Fin.init_snoc _ _

omit [Fintype C] [DecidableEq C] in
/-- A tuple is the copy-extension of `x` exactly when its last two values agree and its initial
    part is `x`. -/
theorem appendLastCopy_eq_iff {n : ℕ} (x : Fin (n + 1) → C) (y : Fin (n + 2) → C) :
    appendLastCopy x = y ↔ y (Fin.last (n + 1)) = y (Fin.last n).castSucc ∧ Fin.init y = x := by
  constructor
  · rintro rfl
    simp [appendLastCopy]
  · rintro ⟨same, rfl⟩
    rw [appendLastCopy, Fin.init, ← same, Fin.snoc_init_self]

/-- The matrix sending a basis tuple to its copy extension. -/
def copyLastWireMatrix {n : ℕ} : Matrix (Fin (n + 2) → C) (Fin (n + 1) → C) K :=
  fun y x => if appendLastCopy x = y then 1 else 0

variable {n : ℕ}

local notation "D" => copyLastWireMatrix (C := C) (K := K) (n := n)

/-- Multiplying on the right by the copy matrix evaluates at the copy-extended tuple. -/
theorem mul_copyLastWireMatrix {I : Type*}
    (M : Matrix I (Fin (n + 2) → C) K) (i : I) (x : Fin (n + 1) → C) :
    (M * D) i x = M i (appendLastCopy x) := by
  simp [Matrix.mul_apply, copyLastWireMatrix, mul_ite]

/-- Multiplying on the left by the copy matrix keeps the rows whose last two values agree and
    zeroes the others. -/
theorem copyLastWireMatrix_mul {I : Type*}
    (M : Matrix (Fin (n + 1) → C) I K) (y : Fin (n + 2) → C) (i : I) :
    (D * M) y i =
      if y (Fin.last (n + 1)) = y (Fin.last n).castSucc then M (Fin.init y) i else 0 := by
  by_cases same : y (Fin.last (n + 1)) = y (Fin.last n).castSucc <;>
    simp [Matrix.mul_apply, copyLastWireMatrix, appendLastCopy_eq_iff, same, ite_mul]

omit [Fintype C] [DecidableEq C] in
/-- Two assignments are equal off the image of `castSucc` exactly when they agree at the last
    position. -/
theorem equalOffPorts_castSucc_iff (y z : Fin (n + 2) → C) :
    EqualOffPorts Fin.castSuccEmb y z ↔ y (Fin.last (n + 1)) = z (Fin.last (n + 1)) := by
  change (∀ j ∉ Set.range (@Fin.castSucc (n + 1)), y j = z j) ↔ _
  constructor
  · intro h
    exact h _ (fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi)
  · intro h j off
    have eq : j = Fin.last (n + 1) := by
      by_contra hn
      exact off (Fin.eq_castSucc_of_ne_last hn)
    simpa only [eq] using h

/-- Operators on ports strictly before the copied port transport
through the last-wire inclusion by ordinary placement. -/
theorem copyLastWireMatrix_localize {I : Type*} [Fintype I] [DecidableEq I]
    (f : I ↪ Fin (n + 1)) (off : Fin.last n ∉ Set.range f)
    (M : Matrix (I → C) (I → C) K) :
    localizeMatrix (f.trans Fin.castSuccEmb) M * D =
      D * localizeMatrix f M := by
  ext y x
  rw [mul_copyLastWireMatrix, copyLastWireMatrix_mul, localizeMatrix_apply,
    localizeMatrix_apply, equalOffPorts_trans_iff, equalOffPorts_castSucc_iff]
  have restrict : appendLastCopy x ∘ Fin.castSuccEmb = x := appendLastCopy_init x
  have read : appendLastCopy x (Fin.last (n + 1)) = x (Fin.last n) := Fin.snoc_last _ _
  have last : y ∘ Fin.castSuccEmb = Fin.init y := rfl
  have row : y ∘ (f.trans Fin.castSuccEmb) = Fin.init y ∘ f := rfl
  have col : appendLastCopy x ∘ (f.trans Fin.castSuccEmb) = x ∘ f :=
    congrArg (fun w => w ∘ f) restrict
  rw [restrict, read, last, row, col]
  by_cases agrees : EqualOffPorts f (Fin.init y) x
  · have lastEq : y (Fin.last n).castSucc = x (Fin.last n) := agrees _ off
    simp only [agrees, and_true, lastEq, ite_true]
  · simp [agrees]

/-- Any coordinate diagonal on the old tuple transports to its
pullback test on the new tuple. -/
theorem diagonal_copyLastWireMatrix (g : (Fin (n + 2) → C) → K)
    (h : (Fin (n + 1) → C) → K) (agree : ∀ x, g (appendLastCopy x) = h x) :
    diagonal g * D = D * diagonal h := by
  ext y x
  rw [mul_copyLastWireMatrix, copyLastWireMatrix_mul, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases same : appendLastCopy x = y
  · subst y
    simpa only [appendLastCopy, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last, ite_true] using agree x
  · rw [ite_eq_right (Ne.symm same)]
    by_cases pair : y (Fin.last (n + 1)) = y (Fin.last n).castSucc
    · rw [ite_eq_left pair, ite_eq_right (fun eq => same ((appendLastCopy_eq_iff x y).2 ⟨pair, eq⟩))]
    · rw [ite_eq_right pair]

section Star

variable [StarRing K]

/-- The copy last wire matrix is an isometry. -/
@[simp] theorem copyLastWireMatrix_adjoint_mul :
    Dᴴ * D = 1 := by
  ext i j
  rw [mul_copyLastWireMatrix]
  simp only [Matrix.conjTranspose_apply, copyLastWireMatrix]
  have same : appendLastCopy i = appendLastCopy j ↔ i = j := by
    constructor
    · intro h
      simpa only [appendLastCopy_init] using congrArg Fin.init h
    · exact congrArg appendLastCopy
  by_cases eq : i = j <;> simp [Matrix.one_apply, same, eq]

/-- The copy last wire matrix times its adjoint is the equality projection. -/
theorem copyLastWireMatrix_mul_adjoint :
    D * Dᴴ =
      coordinateEqualityProjection (K := K) (Fin.last n).castSucc (Fin.last (n + 1)) := by
  ext y z
  rw [copyLastWireMatrix_mul]
  simp only [Matrix.conjTranspose_apply, copyLastWireMatrix, coordinateEqualityProjection,
    Matrix.diagonal_apply]
  by_cases yz : y = z
  · subst z
    by_cases same : y (Fin.last (n + 1)) = y (Fin.last n).castSucc
    · have copy : appendLastCopy (Fin.init y) = y := (appendLastCopy_eq_iff _ _).2 ⟨same, rfl⟩
      rw [ite_eq_left same, ite_eq_left copy, star_one, ite_eq_left same.symm, ite_eq_left rfl]
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same), ite_eq_left rfl]
  · by_cases same : y (Fin.last (n + 1)) = y (Fin.last n).castSucc
    · have different : appendLastCopy (Fin.init y) ≠ z :=
        fun eq => yz (((appendLastCopy_eq_iff (Fin.init y) y).2 ⟨same, rfl⟩).symm.trans eq)
      rw [ite_eq_left same, ite_eq_right different, star_zero, ite_eq_right yz]
    · simp [same, yz]

end Star

end SymPlGH.CopyPartition
