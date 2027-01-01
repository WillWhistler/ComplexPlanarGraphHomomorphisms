module

public import SymPlGH.Core.AppendWireMatrix
public import SymPlGH.Core.Physical.PhysicalRegularOpeningMatrix

/-!
# COPY on the opened regular code

Copying a code wire after adjoining it to the regular tuple selects
the same regular slot twice. The two-slot read consequently gives
the coordinate COPY structure on the opened slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "O₊" => regularExtendedBaseProjection (n := n) R square braid self fix natural
local notation "F" => regularExtendedSlotProjection (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "D" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)
local notation "D₊" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 2)
local notation "f" => (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "ρ₁" => physicalExchangeRepresentation (n := n + 2) R square braid

private theorem regularExtendedBaseProjection_idempotent : O₊ * O₊ = O₊ := by
  change localizeMatrix f O * localizeMatrix f O = localizeMatrix f O
  rw [← map_mul]
  exact congrArg (localizeMatrix f)
    (congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural))

/-- Each supported slot inclusion lands in the extended regular
summand independently of the number of old slots. -/
theorem regularExtendedBaseProjection_mul_slotCopy (i : Fin (n + 2)) :
    O₊ * U i = U i := by
  have ⟨initial, keeps, final⟩ := physicalRegularSlotCopy_projections R square braid self fix natural i
  have hold : (F i) * U i = U i := by rw [← final, Matrix.mul_assoc, initial, keeps]
  have smaller : O₊ * F i = F i := by
    unfold regularExtendedSlotProjection
    rw [← Matrix.mul_assoc, regularExtendedBaseProjection_idempotent R square braid self fix natural]
  calc
    O₊ * U i = O₊ * (F i * U i) := congrArg (fun M => O₊ * M) hold.symm
    _ = U i := by rw [← Matrix.mul_assoc, smaller, hold]

private theorem slotCopy_adjoint_mul (full : Fintype.card C = n + 2) (i j : Fin (n + 2)) :
    (U i)ᴴ * U j = if i = j then O else 0 := by
  have copies := physicalRegularSlotCopy_projections (n := n) R square braid self fix natural
  by_cases same : i = j
  · subst j
    simpa only [ite_true] using (copies i).1
  · rw [ite_eq_right same]
    apply copy_adjoint_mul_eq_zero_of_disjoint U
    · intro k
      rw [Matrix.mul_assoc, (copies k).1, (copies k).2.1]
    · rw [(copies i).2.2, (copies j).2.2]
      exact (regularExtendedSlotProjection_decomposition R square braid self fix natural full).2 i j same

/-- Place additional wires in two specified slots of the same regular tuple. -/
def physicalRegularTwoSlotCopy (i j : Fin (n + 2)) :
    Matrix (Fin (n + 4) → C) (Fin (n + 2) → C) ℂ :=
  appendWireMatrix (U i) * U j

local notation "V" => physicalRegularTwoSlotCopy (n := n) R square braid self fix natural

/-- The copies for distinct assignments of the two opened slots
annihilate each other after taking the adjoint of one copy. -/
theorem physicalRegularTwoSlotCopy_adjoint_mul (full : Fintype.card C = n + 2)
    (i j k l : Fin (n + 2)) :
    (V i j)ᴴ * V k l = if i = k ∧ j = l then O else 0 := by
  have read : (V i j)ᴴ * V k l =
      (U j)ᴴ * (appendWireMatrix ((U i)ᴴ * U k) * U l) := by
    simp only [physicalRegularTwoSlotCopy, Matrix.conjTranspose_mul, appendWireMatrix_adjoint,
      appendWireMatrix_mul, Matrix.mul_assoc]
  rw [read, slotCopy_adjoint_mul R square braid self fix natural full i k]
  by_cases same : i = k
  · rw [ite_eq_left same, appendWireMatrix_eq_localize]
    change (U j)ᴴ * (O₊ * U l) = _
    rw [regularExtendedBaseProjection_mul_slotCopy R square braid self fix natural,
      slotCopy_adjoint_mul R square braid self fix natural full j l]
    simp only [same, true_and]
  · rw [ite_eq_right same, appendWireMatrix_eq_localize, map_zero, Matrix.zero_mul, Matrix.mul_zero]
    simp only [same, false_and, ite_false]

/-- Applying the physical COPY to an extra wire copies its slot
index in the regular opening. -/
theorem physicalRegularTwoSlotCopy_same (i : Fin (n + 2)) :
    V i i = D₊ * U i := by
  let σ := swap (Fin.last (n + 1)) i
  let A := ρ₀ σ
  let B := ρ₁ (Perm.viaEmbeddingHom f σ)
  let L : Matrix (Fin (n + 3) → C) (Fin (n + 2) → C) ℂ := D * O
  have extended : B = appendWireMatrix A := by
    rw [appendWireMatrix_eq_localize]
    exact physicalExchangeRepresentation_viaEmbedding R square braid f (by intro a; rfl) σ
  have unitary : Bᴴ * B = 1 := by
    change (ρ₁ (Perm.viaEmbeddingHom f σ))ᴴ * ρ₁ (Perm.viaEmbeddingHom f σ) = 1
    rw [physicalExchangeRepresentation_conjTranspose R square braid self, ← map_mul, inv_mul_cancel, map_one]
  have carry : appendWireMatrix B * D₊ = D₊ * B := by
    rw [extended, appendWireMatrix_eq_localize (appendWireMatrix A), appendWireMatrix_eq_localize A,
      localizeMatrix_trans]
    apply copyLastWireMatrix_localize
    rintro ⟨a, ha⟩
    exact Fin.castSucc_ne_last a ha
  have squareO : O * O = O :=
    congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  have appendO : appendWireMatrix O = O₊ := appendWireMatrix_eq_localize _
  have twice : appendWireMatrix L * L = D₊ * L := by
    change appendWireMatrix (D * O) * (D * O) = D₊ * (D * O)
    rw [appendWireMatrix_mul, appendO]
    calc
      _ = appendWireMatrix D * ((O₊ * D) * O) := by simp only [Matrix.mul_assoc]
      _ = (appendWireMatrix D * D) * (O * O) := by
        rw [regularExtendedBaseProjection_copyLast R square braid self fix natural]
        simp only [Matrix.mul_assoc]
      _ = D₊ * (D * O) := by
        rw [appendWireMatrix_copyLast_coassoc, squareO, Matrix.mul_assoc]
  change appendWireMatrix (B * L * Aᴴ) * (B * L * Aᴴ) = D₊ * (B * L * Aᴴ)
  calc
    _ = appendWireMatrix B * (appendWireMatrix L * ((Bᴴ * B) * L)) * Aᴴ := by
      rw [appendWireMatrix_mul, appendWireMatrix_mul, ← appendWireMatrix_adjoint, ← extended]
      simp only [Matrix.mul_assoc]
    _ = appendWireMatrix B * (D₊ * L) * Aᴴ := by rw [unitary, Matrix.one_mul, twice]
    _ = _ := by rw [← Matrix.mul_assoc (appendWireMatrix B), carry]; simp only [Matrix.mul_assoc]

/-- The physical COPY has exactly the diagonal coefficients in the
two-slot read of the regular opening. -/
theorem physicalRegularTwoSlotCopy_copy_read (full : Fintype.card C = n + 2)
    (i j k : Fin (n + 2)) :
    (V i j)ᴴ * D₊ * U k = if i = k ∧ j = k then O else 0 := by
  rw [Matrix.mul_assoc, ← physicalRegularTwoSlotCopy_same R square braid self fix natural]
  exact physicalRegularTwoSlotCopy_adjoint_mul R square braid self fix natural full i j k k

end SymPlGH.CopyPartition
