module

public import SymPlGH.Core.Physical.PhysicalCableCopyRange
public import SymPlGH.Core.TripleCablePlacement
public import SymPlGH.Core.CableFrobeniusCounits

/-!
# Matching constraints on three copied cable blocks

Each of the two adjacent copy ranges is a partition projection.
Their product imposes the matches between all three blocks, so
its trace is the number of assignments to one cable block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "width" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + ((n + 2) + (n + 2))) → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "A" => copyFirstBlock D
local notation "B" => I ⊗ₖ D
local notation "a" => cableTripleAssignmentEquiv (C := C) width
local notation "ι" => (Fin.castAddEmb width : Fin width ↪ Fin (width + width))
local notation "κ" => (Fin.natAddEmb width : Fin width ↪ Fin (width + width))
local notation "f" => cableTriplePrefix width
local notation "g" => (Fin.natAddEmb width : Fin (width + width) ↪ Fin (width + (width + width)))
local notation "E" => indexedPhysicalPairProjection R square braid self fix natural ι κ
local notation "p₁" => indexedPairPartition (f ∘ ι) (f ∘ κ)
local notation "p₂" => indexedPairPartition (g ∘ ι) (g ∘ κ)
local notation "P" => physicalPartitionProjection R square braid self fix natural

include self fix natural in
private theorem localize_matching_projection (place : Fin (width + width) ↪ Fin (width + (width + width)))
    (consecutive : PreservesConsecutivePorts place) :
    localizeMatrix place E = P (indexedPairPartition (place ∘ ι) (place ∘ κ)) := by
  rw [indexedPhysicalPairProjection_localize R square braid self fix natural place consecutive]
  refine indexedPhysicalPairProjection_eq_partition R square braid self fix natural _ _ ?_
  intro i j equal
  exact Function.Embedding.injective ι (place.injective (congrArg Prod.fst equal))

include self fix natural in
private theorem first_physical_copy_range :
    A * (A)ᴴ = Matrix.submatrix (P p₁) a a := by
  rw [copyFirstBlock_range, physicalCableCopy_range R square braid self fix natural]
  exact (localizeMatrix_cableTriplePrefix (q := width) E).symm.trans
    (congrArg (fun M : Matrix W W ℂ => M.submatrix a a)
      (localize_matching_projection R square braid self fix natural f (by intro i; rfl)))

include self fix natural in
private theorem second_physical_copy_range :
    B * (B)ᴴ = Matrix.submatrix (P p₂) a a := by
  have read : B * (B)ᴴ = I ⊗ₖ (D * Dᴴ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [read, physicalCableCopy_range R square braid self fix natural]
  exact (localizeMatrix_cableTripleSuffix (q := width) E).symm.trans
    (congrArg (fun M : Matrix W W ℂ => M.submatrix a a)
      (localize_matching_projection R square braid self fix natural g (by intro i; rfl)))

omit [Fintype C] [DecidableEq C] in
private theorem triple_matching_assignments (x y z : H) :
    p₁ ⊔ p₂ ≤ Setoid.ker (a (x, y, z)) ↔ x = y ∧ y = z := by
  rw [sup_le_iff, indexedPairPartition_le_ker_iff, indexedPairPartition_le_ker_iff]
  have first (i : Fin width) : a (x, y, z) ((f ∘ ι) i) = x i := by
    change a (x, y, z) (f (i.castAdd width)) = x i
    rw [cableTripleAssignmentEquiv_apply_prefix, Fin.append_left]
  have second (i : Fin width) : a (x, y, z) ((f ∘ κ) i) = y i := by
    change a (x, y, z) (f (Fin.natAdd width i)) = y i
    rw [cableTripleAssignmentEquiv_apply_prefix, Fin.append_right]
  have third (i : Fin width) : a (x, y, z) ((g ∘ ι) i) = y i := by
    change a (x, y, z) (Fin.natAdd width (i.castAdd width)) = y i
    rw [cableTripleAssignmentEquiv_apply_suffix, Fin.append_left]
  have fourth (i : Fin width) : a (x, y, z) ((g ∘ κ) i) = z i := by
    change a (x, y, z) (Fin.natAdd width (Fin.natAdd width i)) = z i
    rw [cableTripleAssignmentEquiv_apply_suffix, Fin.append_right]
  simp only [first, second, third, fourth, funext_iff]

include self fix natural in
/-- The adjacent physical copy ranges commute as projections. -/
theorem physicalCableCopy_ranges_commute :
    (A * (A)ᴴ) * (B * (B)ᴴ) = (B * (B)ᴴ) * (A * (A)ᴴ) := by
  rw [first_physical_copy_range R square braid self fix natural, second_physical_copy_range R square braid self fix natural,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    physicalPartitionProjection_mul R square braid self fix natural,
    physicalPartitionProjection_mul R square braid self fix natural, sup_comm]

include self fix natural in
/-- The intersection of the adjacent ranges has the size of
one cable, including when the carrier is empty. -/
theorem physicalCableCopy_ranges_trace :
    ((A * (A)ᴴ) * (B * (B)ᴴ)).trace = Matrix.trace I := by
  rw [first_physical_copy_range R square braid self fix natural, second_physical_copy_range R square braid self fix natural,
    Matrix.submatrix_mul_equiv, physicalPartitionProjection_mul R square braid self fix natural]
  let Q : Matrix W W ℂ := P (p₁ ⊔ p₂)
  have trace : (Q.submatrix a a).trace = Q.trace := by
    unfold Matrix.trace
    exact Fintype.sum_equiv a _ _ (fun _ => rfl)
  rw [trace, Matrix.trace_one]
  change (P (p₁ ⊔ p₂)).trace = _
  rw [physicalPartitionProjection_trace_sum R square braid self fix natural]
  let dup : H ↪ W :=
    ⟨fun x => a (x, x, x), fun x y equal => congrArg Prod.fst (Equiv.injective a equal)⟩
  exact sum_indicator_eq_card_of_range dup (fun y => p₁ ⊔ p₂ ≤ Setoid.ker y) (by
    intro y
    obtain ⟨⟨x, z, w⟩, rfl⟩ := Equiv.surjective a y
    rw [triple_matching_assignments]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨u, hu⟩
      have agree : (u, u, u) = (x, z, w) := Equiv.injective a hu
      have first := congrArg Prod.fst agree
      have second := congrArg (fun v : H × (H × H) => v.2.1) agree
      have third := congrArg (fun v : H × (H × H) => v.2.2) agree
      exact ⟨first.symm.trans second, second.symm.trans third⟩)

end SymPlGH.CopyPartition
