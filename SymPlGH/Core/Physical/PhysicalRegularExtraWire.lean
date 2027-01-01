module

public import SymPlGH.Core.Physical.PhysicalCopyLocality
public import SymPlGH.Core.Physical.PhysicalDistinctTupleTrace
public import SymPlGH.Core.RegularExtraWireProjection

/-!
# The extra wire splits the physical regular summand

The extra port of a full distinct tuple must take the colour of one
of the old ports. The corresponding transported equality tests
give a sum of orthogonal projections on the regular summand.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

/-- The regular projection extended by the identity on one new wire. -/
def regularExtendedBaseProjection {n : ℕ} :
    Matrix (Fin (n + 3) → C) (Fin (n + 3) → C) ℂ :=
  localizeMatrix Fin.castSuccEmb
    (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural))

/-- The part of the extended regular space where the new wire
agrees with one specified old slot. -/
def regularExtendedSlotProjection {n : ℕ} (i : Fin (n + 2)) :
    Matrix (Fin (n + 3) → C) (Fin (n + 3) → C) ℂ :=
  regularExtendedBaseProjection R square braid self fix natural *
    physicalCopyPairTest R square braid i.castSucc (Fin.last (n + 2))

/-- The extra-wire slot projections exhaust the regular projection
when the number of old ports is the number of colours. -/
theorem regularExtendedSlotProjection_decomposition {n : ℕ} (full : Fintype.card C = n + 2) :
    (∑ i : Fin (n + 2), regularExtendedSlotProjection R square braid self fix natural i) =
      regularExtendedBaseProjection (n := n) R square braid self fix natural ∧
    ∀ i j : Fin (n + 2), i ≠ j →
      regularExtendedSlotProjection R square braid self fix natural i *
        regularExtendedSlotProjection R square braid self fix natural j = 0 := by
  let S := physicalEqualityAlgebra (n := n) R square braid
  let T := physicalEqualityAlgebra (n := n + 1) R square braid
  let _ : CommRing S := physicalEqualityAlgebraCommRing (n := n) R square braid self fix natural
  let _ : CommRing T := physicalEqualityAlgebraCommRing (n := n + 1) R square braid self fix natural
  let f : Fin (n + 2) ↪ Fin (n + 3) := Fin.castSuccEmb
  let e : Fin (n + 2) ⊕ Unit ≃ Fin (n + 3) :=
    (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv
  have onLeft (i : Fin (n + 2)) : e (Sum.inl i) = f i := rfl
  have onLast : e (Sum.inr ()) = Fin.last (n + 2) := Fin.ext (Nat.add_zero _)
  let E₀ (i j : Fin (n + 2)) : S := equalityElement R square braid i j
  let E₁ (i j : Fin (n + 3)) : T := equalityElement R square braid i j
  let E (i j : Fin (n + 2) ⊕ Unit) : T := E₁ (e i) (e j)
  let O := distinctTupleProjection (fun i j => E (Sum.inl i) (Sum.inl j))
  have symm (i j) : E i j = E j i := equalityElement_symm R square braid self fix _ _
  have idem (i j) : E i j * E i j = E i j := equalityElement_idempotent R square braid _ _
  have trans (i j k) : E i j * E j k * E i k = E i j * E j k :=
    equalityElement_transitive R square braid self fix natural _ _ _
  have noExtra : distinctTupleProjection E = 0 := by
    change distinctTupleProjection (fun i j => E₁ (e i) (e j)) = 0
    rw [distinctTupleProjection_reindex]
    apply Subtype.ext
    exact physicalDistinctTupleProjection_eq_zero_of_card_lt (n := n + 1) R square braid self fix natural
      (by omega)
  have base : T.val O = regularExtendedBaseProjection (n := n) R square braid self fix natural := by
    have place := map_distinctTupleProjection_eq
      ((localizeMatrix (C := C) (K := ℂ) f).comp S.val.toRingHom)
      T.val.toRingHom E₀ (fun i j => E (Sum.inl i) (Sum.inl j)) (by
        intro i j
        change localizeMatrix f (physicalCopyPairTest R square braid i j) =
          physicalCopyPairTest R square braid (e (Sum.inl i)) (e (Sum.inl j))
        rw [onLeft, onLeft]
        exact physicalCopyPairTest_localize R square braid self fix natural f (by intro i; rfl) i j)
    exact place.symm
  have slot (i : Fin (n + 2)) : T.val (O * E (Sum.inl i) (Sum.inr ())) =
      regularExtendedSlotProjection R square braid self fix natural i := by
    rw [map_mul, base]
    change _ * physicalCopyPairTest R square braid (e (Sum.inl i)) (e (Sum.inr ())) = _
    rw [onLeft, onLast]
    rfl
  constructor
  · have covers := congrArg T.val (distinctPrefix_sum_supported_extra E symm idem trans noExtra)
    rw [map_sum, base] at covers
    calc
      _ = ∑ i : Fin (n + 2), T.val (O * E (Sum.inl i) (Sum.inr ())) :=
        Finset.sum_congr rfl (fun i _ => (slot i).symm)
      _ = _ := covers
  · intro i j distinct
    have disjoint := distinctPrefix_extra_tests_disjoint E symm idem trans distinct
    have together :
        (O * E (Sum.inl i) (Sum.inr ())) * (O * E (Sum.inl j) (Sum.inr ())) = 0 := by
      calc
        _ = O * (O * E (Sum.inl i) (Sum.inr ()) * E (Sum.inl j) (Sum.inr ())) := by ac_rfl
        _ = _ := by rw [disjoint, mul_zero]
    have read := congrArg T.val together
    rwa [map_mul, map_zero, slot, slot] at read

end SymPlGH.CopyPartition
