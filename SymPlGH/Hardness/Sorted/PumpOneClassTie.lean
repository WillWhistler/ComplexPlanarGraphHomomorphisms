module

public import SymPlGH.Hardness.Sorted.PumpClasses

/-!
# The column classes of a ratio cube are the classes of `∼`

See Lemma 28.8: `c ∼ d` when `w_cd` lies in the given range, and
the column classes are labelled by `j ∈ [a]`. For any factorization
`K(r,c) = U_r(cls c) V_{cls c}((lab r).1, c)` with the class data of
Section 28 (`RatioCube`), its classes are exactly the classes of `∼`
(`Equivalent`): a common class makes `w_cd` independent of `u`, and both
kinds of classes have `n = k 2^e` columns (`ClassData.card`,
`card_equivalent`). Hence the column tie of Section 28 (`colTie`, the
four-cycle with the chord `P₀`) reads the class tie `[cls c = cls d]` of
the ratio cube (`RatioCube.cls_eq_iff_equivalent`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset
open scoped ComplexConjugate BigOperators

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ}

namespace RatioCube

/-- A common class makes `w_cd` independent of the coordinate `u`. -/
theorem equivalent_of_cls_eq (R : RatioCube lab ρ K) {c d : ι} (h : R.cls c = R.cls d) :
    Equivalent lab K c d := by
  have hw : ∀ r, w K c d r = R.V (R.cls c) (lab r).1 c * conj (R.V (R.cls c) (lab r).1 d) := by
    intro r
    simp only [w]
    rw [R.fact r c, R.fact r d, ← h, map_mul]
    have := R.U_unit r (R.cls c)
    linear_combination (R.V (R.cls c) (lab r).1 c * conj (R.V (R.cls c) (lab r).1 d)) * this
  intro r r' hr
  rw [hw, hw, hr]

open scoped Classical in
/-- **The classes of a ratio cube are the classes of `∼`.** -/
theorem cls_eq_iff_equivalent (R : RatioCube lab ρ K) (hK : K.IsHadamard)
    (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (hfix : RatioDiagonal (cubeR lab ρ) K) (c d : ι) :
    R.cls c = R.cls d ↔ Equivalent lab K c d := by
  refine ⟨R.equivalent_of_cls_eq, fun h => ?_⟩
  have : Nonempty ι := ⟨c⟩
  have hρ1 : ∀ t, ρ t ^ 2 ≠ 1 := fun t h => by nlinarith [hρ t]
  let S₁ := univ.filter fun d' => R.cls d' = R.cls c
  let S₂ := univ.filter fun d' => Equivalent lab K c d'
  have sub : S₁ ⊆ S₂ := fun d' hd' => by
    simp only [S₁, S₂, mem_filter, mem_univ, true_and] at hd' ⊢
    exact R.equivalent_of_cls_eq hd'.symm
  have c₁ : S₁.card = k * 2 ^ e := by
    obtain ⟨Λ, D⟩ := R.data (R.cls c)
    exact D.card
  have c₂ : S₂.card = k * 2 ^ e := card_equivalent lab ρ hK hρ1 hfix c
  have eq : S₁ = S₂ := eq_of_subset_of_card_le sub (by rw [c₁, c₂])
  have hd : d ∈ S₂ := by simp [S₂, h]
  rw [← eq] at hd
  simp only [S₁, mem_filter, mem_univ, true_and] at hd
  exact hd.symm

end RatioCube

end SymPlGH.Hardness.Sorted.Channel
