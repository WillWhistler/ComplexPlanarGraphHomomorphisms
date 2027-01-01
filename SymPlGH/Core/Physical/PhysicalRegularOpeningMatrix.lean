module

public import SymPlGH.Core.Physical.PhysicalRegularSlotCopies
public import SymPlGH.Core.RegularOpeningSlotMatrix

/-!
# The physical regular opening matrix

The extra wire is opened by copying each slot of the regular
tuple, then taking the adjoints of these copies as the rows
of one matrix. The projection on its range is the sum of
copies of the regular projection, one for each slot.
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
local notation "U" => physicalRegularLastSlotCopy (n := n) R square braid self fix natural
local notation "f" => (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "ρ₁" => physicalExchangeRepresentation (n := n + 2) R square braid
local notation "τ" => Perm.viaEmbeddingHom f
local notation "last₀" => Fin.last (n + 1)
local notation "last₁" => Fin.last (n + 2)

private theorem regularExtendedBase_conjugate (σ : Perm (Fin (n + 2))) :
    conjugateByPermutation ρ₁ (τ σ) O₊ = O₊ := by
  have move := physicalDistinctTupleProjection_commute R square braid self fix natural σ
  have inside : ρ₀ σ * O * ρ₀ σ⁻¹ = O := by
    rw [move, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  rw [conjugateByPermutation, ← map_inv τ,
    physicalExchangeRepresentation_viaEmbedding R square braid f (by intro i; rfl),
    physicalExchangeRepresentation_viaEmbedding R square braid f (by intro i; rfl)]
  change localizeMatrix f (ρ₀ σ) * localizeMatrix f O * localizeMatrix f (ρ₀ σ⁻¹) =
    localizeMatrix f O
  rw [← map_mul, ← map_mul, inside]

/-- Copy a selected regular slot into the extra wire while
preserving the order of the old slots. -/
def physicalRegularSlotCopy (i : Fin (n + 2)) :
    Matrix (Fin (n + 3) → C) (Fin (n + 2) → C) ℂ :=
  let σ := swap last₀ i
  ρ₁ (τ σ) * U * (ρ₀ σ)ᴴ

local notation "Ui" => physicalRegularSlotCopy (n := n) R square braid self fix natural

/-- Each supported COPY has the regular projection as its initial
projection and the equality test against its own slot as its range. -/
theorem physicalRegularSlotCopy_projections (i : Fin (n + 2)) :
    (Ui i)ᴴ * Ui i = O ∧ Ui i * O = Ui i ∧ Ui i * (Ui i)ᴴ = F i := by
  let σ := swap last₀ i
  let A := ρ₀ σ
  let B := ρ₁ (τ σ)
  have adjA : Aᴴ = ρ₀ σ⁻¹ := physicalExchangeRepresentation_conjTranspose R square braid self σ
  have adjB : Bᴴ = ρ₁ (τ σ)⁻¹ := physicalExchangeRepresentation_conjTranspose R square braid self (τ σ)
  have unitRightA : A * Aᴴ = 1 := by rw [adjA, ← map_mul, mul_inv_cancel, map_one]
  have unitLeftA : Aᴴ * A = 1 := by rw [adjA, ← map_mul, inv_mul_cancel, map_one]
  have unitLeftB : Bᴴ * B = 1 := by rw [adjB, ← map_mul, inv_mul_cancel, map_one]
  have ⟨initial, keeps, final⟩ := physicalRegularLastSlotCopy_projections (n := n) R square braid self fix natural
  change (B * U * Aᴴ)ᴴ * (B * U * Aᴴ) = O ∧
    (B * U * Aᴴ) * O = B * U * Aᴴ ∧
    (B * U * Aᴴ) * (B * U * Aᴴ)ᴴ = F i
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = A * (Uᴴ * ((Bᴴ * B) * U)) * Aᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = A * O * Aᴴ := by rw [unitLeftB, Matrix.one_mul, initial]
      _ = O := by
        rw [physicalDistinctTupleProjection_commute R square braid self fix natural σ,
          Matrix.mul_assoc, unitRightA, Matrix.mul_one]
  · calc
      _ = B * (U * (Aᴴ * O)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [adjA, physicalDistinctTupleProjection_commute R square braid self fix natural σ⁻¹,
          ← Matrix.mul_assoc U, keeps, Matrix.mul_assoc]
  · have selected : τ σ (Fin.last (n + 1)).castSucc = i.castSucc := by
      change (σ.viaEmbedding f) (f last₀) = f i
      rw [Perm.viaEmbedding_apply, Equiv.swap_apply_left]
    have added : τ σ last₁ = last₁ := by
      apply Perm.viaEmbedding_apply_of_notMem
      rintro ⟨a, ha⟩
      exact Fin.castSucc_ne_last a ha
    calc
      _ = B * (U * ((Aᴴ * A) * Uᴴ)) * Bᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = conjugateByPermutation ρ₁ (τ σ) (F last₀) := by
        rw [unitLeftA, Matrix.one_mul, final, adjB, conjugateByPermutation]
      _ = F i := by
        rw [regularExtendedSlotProjection, conjugateByPermutation_mul,
          regularExtendedBase_conjugate R square braid self fix natural σ,
          physicalCopyPairTest_covariant R square braid self fix, selected, added]
        rfl

/-- Open the extra wire into copies indexed by the slots of a
regular tuple. -/
def physicalRegularOpeningMatrix :
    Matrix (Fin (n + 2) × (Fin (n + 2) → C)) (Fin (n + 3) → C) ℂ :=
  regularSlotOpeningMatrix Ui

/-- With one old slot for each colour, the physical opening is an
isometry between the extended regular summand and the direct sum
of one regular summand per slot. -/
theorem physicalRegularOpeningMatrix_projections (full : Fintype.card C = n + 2) :
    (physicalRegularOpeningMatrix (n := n) R square braid self fix natural)ᴴ *
      physicalRegularOpeningMatrix (n := n) R square braid self fix natural = O₊ ∧
    physicalRegularOpeningMatrix (n := n) R square braid self fix natural *
      (physicalRegularOpeningMatrix (n := n) R square braid self fix natural)ᴴ =
        fun a b => if a.1 = b.1 then O a.2 b.2 else 0 := by
  have t := physicalRegularSlotCopy_projections (n := n) R square braid self fix natural
  have ⟨total, disjoint⟩ := regularExtendedSlotProjection_decomposition R square braid self fix natural full
  have orthogonal (i j : Fin (n + 2)) (hij : i ≠ j) :
      (Ui i * (Ui i)ᴴ) * (Ui j * (Ui j)ᴴ) = 0 := by
    rw [(t i).2.2, (t j).2.2]
    exact disjoint i j hij
  have cover : ∑ i : Fin (n + 2), Ui i * (Ui i)ᴴ = O₊ := by
    calc
      _ = ∑ i : Fin (n + 2), F i := Finset.sum_congr rfl (fun i _ => (t i).2.2)
      _ = _ := total
  have read := regularSlotOpeningMatrix_projections Ui O O₊ (fun i => (t i).1)
    (fun i => (t i).2.1) orthogonal cover
  refine ⟨read.1, ?_⟩
  unfold physicalRegularOpeningMatrix
  rw [read.2]
  ext a b
  by_cases eq : a.1 = b.1 <;> simp [eq]

end SymPlGH.CopyPartition
