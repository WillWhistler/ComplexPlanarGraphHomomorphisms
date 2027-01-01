module

public import SymPlGH.Core.Physical.PhysicalCopyLocality
public import SymPlGH.Core.Physical.PhysicalDistinctTupleTrace

/-!
# Products of indexed physical equality tests

Multiplying the tests from an indexed list reads its generated
partition. Placing the entire list in a consecutive interval or
combining two such lists preserves the same product description.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical

variable {I J C : Type*} [Fintype I] [Fintype J] [Fintype C] [DecidableEq C] {n : ℕ}

/-- Partition specified by the pairs in an indexed family. -/
def indexedPairPartition {F : Type*} (a b : I → F) : Setoid F :=
  Relation.EqvGen.setoid (fun x y => ∃ i, (a i, b i) = (x, y))

omit [Fintype I] in
/-- The pair partition lies below a kernel exactly when the map agrees on each pair. -/
theorem indexedPairPartition_le_ker_iff {F U : Type*} (a b : I → F) (x : F → U) :
    indexedPairPartition a b ≤ Setoid.ker x ↔ ∀ i, x (a i) = x (b i) := by
  constructor
  · intro h i
    exact h (Relation.EqvGen.rel _ _ ⟨i, rfl⟩)
  · intro h u v related
    induction related with
    | rel _ _ gen =>
      obtain ⟨i, equal⟩ := gen
      rename_i u v
      have left : a i = u := congrArg Prod.fst equal
      have right : b i = v := congrArg Prod.snd equal
      change x _ = x _
      rw [← left, ← right]
      exact h i
    | refl => rfl
    | symm _ _ _ result => exact result.symm
    | trans _ _ _ _ _ h₀ h₁ => exact h₀.trans h₁

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "S" => physicalEqualityAlgebra (n := n) R square braid
local notation "e" => equalityElement (n := n) R square braid

/-- The projected range on which every pair of a finite family
has equal colour. -/
def indexedPhysicalPairProjection (a b : I → Fin (n + 2)) :
    Matrix (Fin (n + 2) → C) (Fin (n + 2) → C) ℂ :=
  let _ := physicalEqualityAlgebraCommRing (n := n) R square braid self fix natural
  Subalgebra.val S (∏ i : I, e (a i) (b i))

include self fix natural in
/-- The physical pair projection is the partition projection. -/
theorem indexedPhysicalPairProjection_eq_partition (a b : I → Fin (n + 2))
    (injective : Function.Injective (fun i => (a i, b i))) :
    indexedPhysicalPairProjection R square braid self fix natural a b =
      physicalPartitionProjection R square braid self fix natural (indexedPairPartition a b) := by
  let _ := physicalEqualityAlgebraCommRing (n := n) R square braid self fix natural
  let f : I ↪ Fin (n + 2) × Fin (n + 2) := ⟨fun i => (a i, b i), injective⟩
  unfold indexedPhysicalPairProjection physicalPartitionProjection indexedPairPartition
  apply congrArg (Subalgebra.val S)
  rw [partitionProjection_eq_prod_generators e (equalityElement_same R square braid)
    (equalityElement_symm R square braid self fix) (equalityElement_idempotent R square braid)
    (equalityElement_transitive R square braid self fix natural)]
  calc
    _ = ∏ ij ∈ Finset.univ.map f, e ij.1 ij.2 :=
      (Finset.prod_map Finset.univ f (fun ij => e ij.1 ij.2)).symm
    _ = _ := by
      apply Finset.prod_congr _ (fun _ _ => rfl)
      ext ij
      simp [f]

include self fix natural in
/-- The physical pair projection localizes along a consecutive placement. -/
theorem indexedPhysicalPairProjection_localize {m : ℕ}
    (place : Fin (m + 2) ↪ Fin (n + 2)) (consecutive : PreservesConsecutivePorts place)
    (a b : I → Fin (m + 2)) :
    localizeMatrix place (indexedPhysicalPairProjection R square braid self fix natural a b) =
      indexedPhysicalPairProjection R square braid self fix natural (place ∘ a) (place ∘ b) := by
  let _ := physicalEqualityAlgebraCommRing (n := m) R square braid self fix natural
  let _ := physicalEqualityAlgebraCommRing (n := n) R square braid self fix natural
  let V := physicalEqualityAlgebra (n := m) R square braid
  let L := (localizeMatrix (C := C) (K := ℂ) place).toMonoidHom.comp V.val.toMonoidHom
  change L (∏ i ∈ Finset.univ, equalityElement R square braid (a i) (b i)) =
    Subalgebra.val S (∏ i ∈ Finset.univ, e (place (a i)) (place (b i)))
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, map_one, map_one]
  | insert i s outside ih =>
    rw [Finset.prod_insert outside, Finset.prod_insert outside, map_mul, map_mul, ih]
    exact congrArg (· * Subalgebra.val S (∏ i ∈ s, e (place (a i)) (place (b i))))
      (physicalCopyPairTest_localize R square braid self fix natural place consecutive (a i) (b i))

include self fix natural in
/-- If every test fixes a matrix, their product fixes it. -/
theorem indexedPhysicalPairProjection_absorb {Y : Type*} (a b : I → Fin (n + 2))
    (M : Matrix (Fin (n + 2) → C) Y ℂ)
    (single : ∀ i, physicalCopyPairTest R square braid (a i) (b i) * M = M) :
    indexedPhysicalPairProjection R square braid self fix natural a b * M = M := by
  let _ := physicalEqualityAlgebraCommRing (n := n) R square braid self fix natural
  change Subalgebra.val S (∏ i ∈ Finset.univ, e (a i) (b i)) * M = M
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, map_one, Matrix.one_mul]
  | insert i s outside ih =>
    rw [Finset.prod_insert outside, map_mul, Matrix.mul_assoc, ih]
    exact single i

end SymPlGH.CopyPartition
