module

public import SymPlGH.Core.Physical.PhysicalRegularSlotUnitSum
public import SymPlGH.Core.Physical.PhysicalRegularTwoWireOpening

/-!
# Multiplying the slots of a copied code point

Inserting the regular unit, then copying the extra wire, places
the same code point in two slots. The two-wire COPY readout
kills different slots and recovers the original map on equal slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] in
private theorem appendWireMatrix_submatrix_appendOne {a b : ℕ}
    (M : Matrix (Fin a → C) (Fin b → C) ℂ) :
    (appendWireMatrix M).submatrix (Fin.appendEquiv a 1) (Fin.appendEquiv b 1) =
      M ⊗ₖ (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) := by
  ext ⟨x, u⟩ ⟨y, v⟩
  change appendWireMatrix M (Fin.append x u) (Fin.append y v) =
    M x y * (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) u v
  have init (w : ℕ) (t : Fin w → C) (s : Fin 1 → C) : Fin.init (Fin.append t s) = t := by
    funext i
    exact Fin.append_left _ _ _
  have last (w : ℕ) (t : Fin w → C) (s : Fin 1 → C) : Fin.append t s (Fin.last w) = s 0 :=
    Fin.append_right t s (0 : Fin 1)
  have eq : u 0 = v 0 ↔ u = v := by
    constructor
    · intro h
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      exact h
    · rintro rfl
      rfl
  rw [appendWireMatrix_apply, init, init, last, last, Matrix.one_apply]
  by_cases h : u = v <;> simp [eq, h]

variable {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "H₁" => (Fin 1 → C)
local notation "W" => (Fin (n + 3) → C)
local notation "W₂" => (Fin (n + 4) → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "I₁" => (1 : Matrix H₁ H₁ ℂ)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "O₊" => regularExtendedBaseProjection (n := n) R square braid self fix natural
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "β" => physicalRegularSlotMultiplication (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "V" => physicalRegularTwoSlotCopy (n := n) R square braid self fix natural
local notation "η₊" => physicalRegularBaseUnitInput (n := n) R square braid self fix natural
local notation "D" => copyLastWireMatrix (C := C) (K := ℂ) (n := 0)
local notation "D₊" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 2)
local notation "v" => (Fin.appendEquiv (n + 2) 1 : H × H₁ ≃ W)
local notation "e" => (Fin.appendEquiv 1 1 : H₁ × H₁ ≃ (Fin 2 → C))

/-- COPY of one wire in separate one-wire coordinates. -/
def oneWireCoproduct : Matrix (H₁ × H₁) H₁ ℂ :=
  Matrix.submatrix D e id

private theorem physicalRegularBaseUnitInput_apply (y : W) (x : H₁) :
    η₊ y x = if y (Fin.last q) = x 0 then η (Fin.init y) () else 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (Equiv.surjective v) y
  unfold physicalRegularBaseUnitInput
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change η a () * I₁ b x =
    if Fin.append a b (Fin.last q) = x 0 then η (Fin.init (Fin.append a b)) () else 0
  have last : Fin.append a b (Fin.last q) = b 0 := Fin.append_right a b (0 : Fin 1)
  have init : Fin.init (Fin.append a b) = a := by
    funext i
    exact Fin.append_left _ _ _
  rw [last, init, Matrix.one_apply]
  have eq : b = x ↔ b 0 = x 0 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      exact h
  by_cases h : b 0 = x 0 <;> simp [eq, h]

private theorem physicalRegularBaseUnitInput_copy : D₊ * η₊ = appendWireMatrix η₊ * D := by
  ext y x
  rw [copyLastWireMatrix_mul, mul_copyLastWireMatrix, appendWireMatrix_apply, appendLastCopy_init,
    physicalRegularBaseUnitInput_apply]
  have read : appendLastCopy x (Fin.last 1) = x 0 := Fin.snoc_last _ _
  rw [read]
  change (if y (Fin.last (n + 3)) = y (Fin.last q).castSucc then
      if y (Fin.last q).castSucc = x 0 then η (Fin.init (Fin.init y)) () else 0 else 0) =
    if y (Fin.last (n + 3)) = x 0 then
      if y (Fin.last q).castSucc = x 0 then η (Fin.init (Fin.init y)) () else 0 else 0
  by_cases h : y (Fin.last q).castSucc = x 0 <;> simp [h]

include flip in
private theorem physicalRegularSlot_multiplyAppended (i j : Fin q) :
    (U j)ᴴ * appendWireMatrix (γ i) =
      (m * (γ i ⊗ₖ γ j)).submatrix id (Equiv.symm e) := by
  have tensor := appendWireMatrix_submatrix_appendOne (γ i)
  have read : appendWireMatrix (γ i) = (γ i ⊗ₖ I₁).submatrix (Equiv.symm v) (Equiv.symm e) := by
    have move := congrArg (fun M : Matrix (H × H₁) (H₁ × H₁) ℂ =>
      M.submatrix (Equiv.symm v) (Equiv.symm e)) tensor
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using move
  rw [read, ← physicalRegularSlotMultiplication_eq_copy R square braid self fix natural flip j]
  change (m * (I ⊗ₖ γ j)).submatrix id (Equiv.symm v) *
    (γ i ⊗ₖ I₁).submatrix (Equiv.symm v) (Equiv.symm e) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

include flip in
private theorem physicalRegularTwoSlotCopy_productRead (i j : Fin q) :
    (V i j)ᴴ * D₊ * η₊ = (m * (γ i ⊗ₖ γ j)) * oneWireCoproduct (C := C) := by
  change (appendWireMatrix (U i) * U j)ᴴ * D₊ * η₊ = _
  rw [Matrix.conjTranspose_mul, appendWireMatrix_adjoint]
  calc
    _ = (U j)ᴴ * (appendWireMatrix ((U i)ᴴ) * (D₊ * η₊)) := by simp only [Matrix.mul_assoc]
    _ = (U j)ᴴ * (appendWireMatrix (γ i) * D) := by
      rw [physicalRegularBaseUnitInput_copy R square braid self fix natural,
        ← Matrix.mul_assoc (appendWireMatrix _), ← appendWireMatrix_mul,
        physicalRegularSlotMap_fromChart R square braid self fix natural flip]
    _ = _ := by
      rw [← Matrix.mul_assoc, physicalRegularSlot_multiplyAppended R square braid self fix natural flip]
      let F := m * (γ i ⊗ₖ γ j)
      change Matrix.submatrix F id (Equiv.symm e) * D = F * Matrix.submatrix D e id
      have read := Matrix.submatrix_mul_equiv F (Matrix.submatrix D e id) id (Equiv.symm e) id
      simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id, Matrix.submatrix_id_id]
        using read

include flip in
/-- Multiplying two slot maps of the same copied input gives
zero at different slots and the original map at the same slot. -/
theorem physicalRegularSlotMap_copyProduct (full : Fintype.card C = q) (i j : Fin q) :
    (m * (γ i ⊗ₖ γ j)) * oneWireCoproduct (C := C) =
      if i = j then γ i else 0 := by
  rw [← physicalRegularTwoSlotCopy_productRead R square braid self fix natural flip]
  have cover : (∑ a : Fin q, U a * (U a)ᴴ) = O₊ := by
    have read := (physicalRegularOpeningMatrix_projections R square braid self fix natural full).1
    rw [physicalRegularOpeningMatrix, regularSlotOpeningMatrix_adjoint_mul] at read
    exact read
  have readSlot (a : Fin q) :
      ((V i j)ᴴ * D₊) * (U a * (U a)ᴴ) * η₊ =
        (if i = a ∧ j = a then O else 0) * γ a := by
    rw [← Matrix.mul_assoc ((V i j)ᴴ * D₊), physicalRegularTwoSlotCopy_copy_read R square braid self fix natural full,
      Matrix.mul_assoc, physicalRegularSlotMap_fromChart R square braid self fix natural flip]
  have rewrite : ((V i j)ᴴ * D₊) * η₊ =
      ∑ a : Fin q, (if i = a ∧ j = a then O else 0) * γ a := by
    rw [← physicalRegularBaseUnitInput_support R square braid self fix natural, ← cover,
      ← Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun a _ => readSlot a
  rw [rewrite]
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · simp only [and_self, ite_true, physicalRegularSlotMap_supported]
    · intro a _ off
      simp [Ne.symm off]
    · simp
  · rw [ite_eq_right eq]
    apply Finset.sum_eq_zero
    intro a _
    by_cases yes : i = a ∧ j = a
    · exact (eq (yes.1.trans yes.2.symm)).elim
    · simp only [yes, ite_false, Matrix.zero_mul]

end SymPlGH.CopyPartition
