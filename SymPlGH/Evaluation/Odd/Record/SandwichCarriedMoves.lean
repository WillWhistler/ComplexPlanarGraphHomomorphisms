module

public import SymPlGH.Evaluation.Odd.Record.SandwichRowMoves

/-!
# The sandwiched factors carried by the transported index (Lemmas 15.17 and 13.19 and Theorem 13.16)

Lemma 15.17 (an old passage can move points, and the transported index is used at the far end of a
passage), Lemma 15.16 (on a copy an old passage can permute the points of a new code), Theorem 13.16 and Lemma 13.19.

Let the pins `Π_t` move through a passage by blocks `K_(t p)` and the images `J_h` of the points of a code by moves
`M_(h' h)`. The right-pinned images `J_h Π_t` move among themselves, `J_h Π_t ↦ Σ_(h', p) J_(h') Π_p ⊗ M_(h' h) K_(t p)`
(`RecordDatum.rightCutMat_rightPinned_moves`), with no condition on the sandwiches between distinct pins. When the pins
cross the images carried by coefficients `d`, `Π_s J_z = Σ_(x, s') d(s, z, x, s') J_x Π_(s')` (as in
`RecordDatum.pinsCross_carried_of_line`), and are orthogonal idempotents, the sandwiched factor is the combination
`Π_t J_h Π_t = Σ_x d(t, h, x, t) J_x Π_t` of right-pinned images (`RecordDatum.sandwich_eq_carried`); so it moves by
`Σ_x d(t, h, x, t) Σ_(h', p) J_(h') Π_p ⊗ M_(h' x) K_(t p)` (`RecordDatum.rightCutMat_sandwich_carried`), and a chart on
the sandwiched factors is a chart on the right-pinned images with the slices carried by `d`
(`RecordDatum.sandwichChart_eq_carried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

namespace RecordDatum

variable {Rg Y Pt H : Type} [Fintype Rg] [DecidableEq Rg] [Fintype Y] [DecidableEq Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype H]

/-- **Carried crossings compose on products**: if the pins cross `A_z` carried by `d` and `B_w` carried by `e`, they
cross `A_z B_w` carried by the composed coefficients `Σ_(s') d(s, z, x, s') e(s', w, y, s'')`. -/
theorem pinsCross_mul {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂] (Pin : Pt → Matrix Rg Rg ℂ)
    (A : Λ₁ → Matrix Rg Rg ℂ) (B : Λ₂ → Matrix Rg Rg ℂ) (d : Pt → Λ₁ → Λ₁ → Pt → ℂ) (e : Pt → Λ₂ → Λ₂ → Pt → ℂ)
    (hA : ∀ s z, Pin s * A z = ∑ x, ∑ s', d s z x s' • (A x * Pin s'))
    (hB : ∀ s w, Pin s * B w = ∑ y, ∑ s', e s w y s' • (B y * Pin s')) (s : Pt) (z : Λ₁) (w : Λ₂) :
    Pin s * (A z * B w) =
      ∑ xy : Λ₁ × Λ₂, ∑ s'', (∑ s', d s z xy.1 s' * e s' w xy.2 s'') • (A xy.1 * B xy.2 * Pin s'') := by
  rw [← Matrix.mul_assoc, hA, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Matrix.smul_mul, Matrix.mul_assoc, hB, Matrix.mul_sum, Matrix.mul_smul,
    Finset.smul_sum, smul_smul, ← Matrix.mul_assoc]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
