module

public import SymPlGH.Core.Physical.PhysicalPairsPattern

/-!
# The tests of all the pairs are self-adjoint and commute with the regular projection (Section 13)

Section 13: for a pattern, `o : 1 → A` denotes its indicator; its multiplication is a central orthogonal
projection even in the original algebra.

On a cable of `n + 2 * p + 2` wires, the first `n + 2` carrying the regular projection (localized as `Ō`):

* `conjTranspose_list_prod_of_commute`: a product of pairwise commuting self-adjoint matrices is self-adjoint;
* `pairsTests_adjoint`: the tests of all the pairs with their old slots (`pairsTests`) are self-adjoint;
* `pairsTests_commute_base`: they commute with `Ō`;
* `pairsPattern p c`: the pattern of all the pairs `Ō ε_c`, the range of the merges of the pairs
  (`pairMerges_mul_adjoint`); it commutes with `Ō` and is self-adjoint (`pairsPattern_commute_base`,
  `pairsPattern_adjoint`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

/-- **A product of pairwise commuting self-adjoint matrices is self-adjoint.** -/
theorem conjTranspose_list_prod_of_commute {α : Type*} [Fintype α] [DecidableEq α] (l : List (Matrix α α ℂ))
    (self : ∀ x ∈ l, xᴴ = x) (comm : ∀ x ∈ l, ∀ y ∈ l, Commute x y) : (l.prod)ᴴ = l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have tail : (l.prod)ᴴ = l.prod :=
      ih (fun y hy => self y (by simp [hy])) (fun y hy z hz => comm y (by simp [hy]) z (by simp [hz]))
    have head : Commute x l.prod :=
      Commute.list_prod_right l x fun y hy => comm x (by simp) y (by simp [hy])
    rw [List.prod_cons, Matrix.conjTranspose_mul, tail, self x (by simp)]
    exact head.eq.symm

variable {C : Type*} [Fintype C] [DecidableEq C]
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

variable {n : ℕ}

include self fix natural in
/-- **The tests of all the pairs are self-adjoint.** -/
theorem pairsTests_adjoint (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    (pairsTests R square braid p c)ᴴ = pairsTests R square braid p c := by
  have adjE (u v : Fin (n + 2 * p + 2)) :=
    physicalCopyPairTest_adjoint (n := n + 2 * p) R square braid self u v
  have cE (u v w z : Fin (n + 2 * p + 2)) :=
    physicalCopyPairTest_commute (n := n + 2 * p) R square braid self fix natural u v w z
  unfold pairsTests
  apply conjTranspose_list_prod_of_commute
  · intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    simp only [pairTests, Matrix.conjTranspose_mul, adjE]
    exact (cE _ _ _ _).eq
  · intro x hx y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact ((cE _ _ _ _).mul_right (cE _ _ _ _)).mul_left ((cE _ _ _ _).mul_right (cE _ _ _ _))

include self fix natural in
/-- **The tests of all the pairs commute with the localized regular projection.** -/
theorem pairsTests_commute_base (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    Commute (pairsTests R square braid p c)
      (localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * p + 2))
        (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural))) := by
  have cO (u v : Fin (n + 2 * p + 2)) :=
    localizedRegular_commute_pairTest R square braid self fix natural (n := n) (N := n + 2 * p) (by omega) u v
  unfold pairsTests
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact Commute.mul_left (cO _ _).symm (cO _ _).symm

/-- **The pattern of all the pairs**: the localized regular projection of the old wires times the tests of every pair
against the old slots of `c` (the range of the merges, `pairMerges_mul_adjoint`). -/
def pairsPattern (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    Matrix (Fin (n + 2 * p + 2) → C) (Fin (n + 2 * p + 2) → C) ℂ :=
  localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * p + 2))
      (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)) *
    pairsTests R square braid p c

/-- **The pattern of all the pairs commutes with the localized regular projection.** -/
theorem pairsPattern_commute_base (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    Commute (pairsPattern R square braid self fix natural p c)
      (localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * p + 2))
        (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural))) :=
  (Commute.refl _).mul_left (pairsTests_commute_base R square braid self fix natural p c)

/-- **The pattern of all the pairs is self-adjoint.** -/
theorem pairsPattern_adjoint (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    (pairsPattern R square braid self fix natural p c)ᴴ = pairsPattern R square braid self fix natural p c := by
  unfold pairsPattern
  rw [Matrix.conjTranspose_mul, pairsTests_adjoint R square braid self fix natural,
    localizedRegular_adjoint R square braid self fix natural (n := n) (N := n + 2 * p) (by omega)]
  exact (pairsTests_commute_base R square braid self fix natural p c).eq

end SymPlGH.CopyPartition
