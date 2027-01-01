module

public import SymPlGH.Core.Physical.PhysicalRegularOpeningCopy

/-!
# Two code wires under the physical regular opening

The two-slot inclusions fill the extended regular space. In the
two-slot chart, the actual COPY sends each slot to the corresponding
diagonal pair.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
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
local notation "V" => physicalRegularTwoSlotCopy (n := n) R square braid self fix natural
local notation "D₊" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 2)

/-- Place the two extra wires at their selected regular slots and
take the adjoints of these placements as the output rows. -/
def physicalRegularTwoWireOpening :
    Matrix ((Fin (n + 2) × Fin (n + 2)) × (Fin (n + 2) → C)) (Fin (n + 4) → C) ℂ :=
  regularSlotOpeningMatrix (fun ij => V ij.1 ij.2)

local notation "B₁" => physicalRegularOpeningMatrix (n := n) R square braid self fix natural
local notation "B₂" => physicalRegularTwoWireOpening (n := n) R square braid self fix natural

private theorem physicalRegularTwoSlotCopy_sum (full : Fintype.card C = n + 2) :
    (∑ a : Fin (n + 2) × Fin (n + 2), V a.1 a.2 * (V a.1 a.2)ᴴ) = appendWireMatrix O₊ := by
  have ⟨covers, _⟩ := regularExtendedSlotProjection_decomposition R square braid self fix natural full
  have projection (i : Fin (n + 2)) := physicalRegularSlotCopy_projections R square braid self fix natural i
  have cover : (∑ i : Fin (n + 2), U i * (U i)ᴴ) = O₊ := by
    calc
      _ = ∑ i : Fin (n + 2), F i := Finset.sum_congr rfl (fun i _ => (projection i).2.2)
      _ = _ := covers
  have placeBase : appendWireMatrix O = O₊ := appendWireMatrix_eq_localize _
  have appendStar (i : Fin (n + 2)) := appendWireMatrix_adjoint (U i)
  have sumRow (i : Fin (n + 2)) :
      (∑ j : Fin (n + 2), V i j * (V i j)ᴴ) = appendWireMatrix (U i * (U i)ᴴ) := by
    calc
      _ = appendWireMatrix (U i) * (∑ j : Fin (n + 2), U j * (U j)ᴴ) * (appendWireMatrix (U i))ᴴ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [physicalRegularTwoSlotCopy, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = appendWireMatrix (U i * O * (U i)ᴴ) := by
        rw [cover, ← placeBase, appendWireMatrix_mul, appendWireMatrix_mul, ← appendStar]
      _ = _ := by rw [(projection i).2.1]
  calc
    _ = ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), V i j * (V i j)ᴴ := Fintype.sum_prod_type _
    _ = ∑ i : Fin (n + 2), appendWireMatrix (U i * (U i)ᴴ) :=
      Finset.sum_congr rfl (fun i _ => sumRow i)
    _ = appendWireMatrix (∑ i : Fin (n + 2), U i * (U i)ᴴ) := by
      simp only [appendWireMatrix_eq_localize, map_sum]
    _ = _ := by rw [cover]

/-- Opening two extra wires is an isometry on the extended
regular summand, with one copy of the regular space per pair. -/
theorem physicalRegularTwoWireOpening_projections (full : Fintype.card C = n + 2) :
    B₂ᴴ * B₂ = appendWireMatrix O₊ ∧ B₂ * B₂ᴴ =
      fun a b => if a.1 = b.1 then O a.2 b.2 else 0 := by
  let W (a : Fin (n + 2) × Fin (n + 2)) := V a.1 a.2
  have inner (a b : Fin (n + 2) × Fin (n + 2)) :
      (W a)ᴴ * W b = if a = b then O else 0 := by
    rw [physicalRegularTwoSlotCopy_adjoint_mul R square braid self fix natural full]
    by_cases eq : a = b
    · subst b
      simp
    · have diff : ¬ (a.1 = b.1 ∧ a.2 = b.2) := fun h => eq (Prod.ext h.1 h.2)
      simp only [eq, diff, ite_false]
  have initial (a : Fin (n + 2) × Fin (n + 2)) : (W a)ᴴ * W a = O := by rw [inner, ite_eq_left rfl]
  have keep (a : Fin (n + 2) × Fin (n + 2)) : W a * O = W a := by
    change (appendWireMatrix (U a.1) * U a.2) * O = appendWireMatrix (U a.1) * U a.2
    rw [Matrix.mul_assoc, (physicalRegularSlotCopy_projections R square braid self fix natural a.2).2.1]
  have orthogonal (a b : Fin (n + 2) × Fin (n + 2)) (ne : a ≠ b) :
      (W a * (W a)ᴴ) * (W b * (W b)ᴴ) = 0 := by
    calc
      _ = W a * ((W a)ᴴ * W b) * (W b)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [inner, ite_eq_right ne, Matrix.mul_zero, Matrix.zero_mul]
  have read := regularSlotOpeningMatrix_projections W O (appendWireMatrix O₊) initial keep
    orthogonal (physicalRegularTwoSlotCopy_sum R square braid self fix natural full)
  refine ⟨read.1, ?_⟩
  unfold physicalRegularTwoWireOpening
  rw [read.2]
  ext a b
  by_cases eq : a.1 = b.1 <;> simp [eq]

end SymPlGH.CopyPartition
