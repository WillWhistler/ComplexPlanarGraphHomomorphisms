module

public import SymPlGH.Core.Physical.PhysicalLocalizedPatternCoproduct
public import SymPlGH.Core.Physical.PhysicalPairsPatternLaws

/-!
# The pattern of all the pairs is central for the physical product (Sections 13 and 15)

Section 13: for a pattern, `o : 1 → A` denotes its indicator. Its multiplication is a central
orthogonal projection even in the original algebra. Braided commutativity and naturality at `o` give
`m(o ⊗ I) = m(I ⊗ o)`; Section 15 (the summand of the position pairs `c`).

On a cable of `n + 2 * p + 2` wires, the first `n + 2` carrying the regular projection (localized as `Ō`), with the
physical coproduct `B` of the cable:

* `physicalCableCopy_list_prod_left`: a product of matrices passing `B` onto the first block passes it;
* `physicalCableCopy_pairsTests_left`: the tests of all the pairs pass `B` onto the first block;
* `physicalCableCopy_pairsPattern_left`: so does the pattern of all the pairs `Ō ε_c` (`pairsPattern`);
* `pairsPattern_central_left`: the physical product multiplies by the pattern on the first factor as after the
  product, `Bᴴ (Ō ε_c ⊗ 1) = Ō ε_c Bᴴ`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

/-- **A product of matrices passing the physical coproduct onto the first block passes it.** -/
theorem physicalCableCopy_list_prod_left {N : ℕ} (l : List (Matrix (Fin (N + 2) → C) (Fin (N + 2) → C) ℂ))
    (h : ∀ x ∈ l, (x ⊗ₖ (1 : Matrix (Fin (N + 2) → C) (Fin (N + 2) → C) ℂ)) *
        physicalCableCopy (n := N) R square braid = physicalCableCopy (n := N) R square braid * x) :
    (l.prod ⊗ₖ (1 : Matrix (Fin (N + 2) → C) (Fin (N + 2) → C) ℂ)) * physicalCableCopy (n := N) R square braid =
      physicalCableCopy (n := N) R square braid * l.prod := by
  induction l with
  | nil => rw [List.prod_nil, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  | cons x l ih =>
    rw [List.prod_cons]
    exact physicalCableCopy_mul_left R square braid (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

include self fix natural in
/-- **The tests of all the pairs pass the physical coproduct onto the first block.** -/
theorem physicalCableCopy_pairsTests_left (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    (pairsTests R square braid p c ⊗ₖ (1 : Matrix (Fin (n + 2 * p + 2) → C) (Fin (n + 2 * p + 2) → C) ℂ)) *
        physicalCableCopy (n := n + 2 * p) R square braid =
      physicalCableCopy (n := n + 2 * p) R square braid * pairsTests R square braid p c := by
  unfold pairsTests
  refine physicalCableCopy_list_prod_left R square braid _ fun x hx => ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact physicalCableCopy_mul_left R square braid
    (physicalCableCopy_pairTest (n := n + 2 * p) R square braid self fix natural _ _)
    (physicalCableCopy_pairTest (n := n + 2 * p) R square braid self fix natural _ _)

/-- **The pattern of all the pairs passes the physical coproduct onto the first block.** -/
theorem physicalCableCopy_pairsPattern_left (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    (pairsPattern R square braid self fix natural p c ⊗ₖ
        (1 : Matrix (Fin (n + 2 * p + 2) → C) (Fin (n + 2 * p + 2) → C) ℂ)) *
        physicalCableCopy (n := n + 2 * p) R square braid =
      physicalCableCopy (n := n + 2 * p) R square braid * pairsPattern R square braid self fix natural p c :=
  physicalCableCopy_mul_left R square braid
    (physicalCableCopy_localizedRegular_left R square braid self fix natural (n := n) (N := n + 2 * p) (by omega))
    (physicalCableCopy_pairsTests_left R square braid self fix natural p c)

/-- **The physical product multiplies by the pattern of all the pairs on the first factor as after the product.** -/
theorem pairsPattern_central_left (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    (physicalCableCopy (n := n + 2 * p) R square braid)ᴴ *
        (pairsPattern R square braid self fix natural p c ⊗ₖ
          (1 : Matrix (Fin (n + 2 * p + 2) → C) (Fin (n + 2 * p + 2) → C) ℂ)) =
      pairsPattern R square braid self fix natural p c * (physicalCableCopy (n := n + 2 * p) R square braid)ᴴ :=
  physicalCableCopy_adjoint_pattern_left R square braid
    (pairsPattern_adjoint R square braid self fix natural p c)
    (physicalCableCopy_pairsPattern_left R square braid self fix natural p c)

end SymPlGH.CopyPartition
