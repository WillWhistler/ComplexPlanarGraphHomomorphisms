module

public import SymPlGH.Hardness.Sorted.CyclesUndo

/-!
# Lemma 27.15: back from general position, as an equivalence

A function `F` of `n` labels on the cube has matchgate product form (`Cycles.ProdMG`) when it is
`c ∏_i ψ_{g(i)}(α^{(i)})` with every `ψ_g` satisfying the matchgate identities. Lemma 27.15: if
`F' = (1 + t X_j X_{j+1})_g F` for a pair operation with `t ≠ ±1`, or
`F'(α₁, …, αₙ) = F(α₁ + p, α₂, …, αₙ)` for a tied label `p`, then `F` has this form if and only if
`F'` has.

* `ProdMG.opW_iff`: the pair operation. The form passes from `F` to `F'` through the factors
  (`Cycles.ProdMG.opW`); the inverse of the pair operation with `t` is `(1 - t²)^{-e_g}` times the
  pair operation with `-t` (`Cycles.opW_neg_opW`), which gives the way back.
* `ProdMG.shiftFirst_iff`: the translation by a tied label, which is its own inverse.
* `prodMG_iff_of_backStep`: Lemma 27.15 as printed, for either operation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.BackFromGeneralPosition

open PlanarHom.Boolean (Cube)
open SymPlGH.Hardness.Sorted.Cycles

variable {e : ℕ} {G : Type}

/-- **The pair operation with `t ≠ ±1` keeps matchgate product form in both directions.** -/
theorem ProdMG.opW_iff {group : Fin e → G} {n : ℕ} {F : List (Cube e) → ℂ} (g₀ : G) {j : ℕ}
    (hj : j + 2 ≤ n) {t : ℂ} (h1 : t ≠ 1) (h2 : t ≠ -1) :
    ProdMG group n (opW group g₀ j t F) ↔ ProdMG group n F := by
  refine ⟨fun h => ?_, fun h => h.opW g₀ hj t⟩
  have hne : (1 - t ^ 2) ^ mult group g₀ ≠ 0 := by
    refine pow_ne_zero _ ?_
    have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) (fun h => h2 (by linear_combination h))
  refine ((h.opW g₀ hj (-t)).smul ((1 - t ^ 2) ^ mult group g₀)⁻¹).congr fun as has => ?_
  rw [opW_neg_opW group g₀ hj t F as has, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **The translation of the first label by a tied label keeps matchgate product form in both
directions.** -/
theorem ProdMG.shiftFirst_iff {group : Fin e → G} {n : ℕ} {F : List (Cube e) → ℂ} {p : Cube e}
    (hp : IsConst group p) :
    ProdMG group n (fun as => F (shiftFirst p as)) ↔ ProdMG group n F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have same : ∀ {H : List (Cube e) → ℂ}, ∀ as : List (Cube e), as.length = 0 →
        H (shiftFirst p as) = H as := fun as has => by
      rw [List.length_eq_zero_iff.mp has]; rfl
    exact ⟨fun h => h.congr fun as has => (same as has).symm,
      fun h => h.congr fun as has => same as has⟩
  · refine ⟨fun h => (h.shiftFirst hn hp).congr fun as _ => ?_, fun h => h.shiftFirst hn hp⟩
    simp only [shiftFirst_shiftFirst]

/-- **Lemma 27.15 (back from general position).** Let `F` and `F'` be functions of `n` labels on
the cube such that `F' = (1 + t X_j X_{j+1})_{g₀} F` for a pair operation with `t ≠ ±1`, or
`F'(α₁, …, αₙ) = F(α₁ + p, α₂, …, αₙ)` for a tied label `p`. Then `F` has the form
`c ∏_i ψ_{g(i)}(α^{(i)})` with functions `ψ_g` that satisfy the matchgate identities if and only if
`F'` has. -/
theorem prodMG_iff_of_backStep {group : Fin e → G} {n : ℕ} {F F' : List (Cube e) → ℂ}
    (step : (∃ (g₀ : G) (j : ℕ) (t : ℂ), j + 2 ≤ n ∧ t ≠ 1 ∧ t ≠ -1 ∧
        ∀ as : List (Cube e), as.length = n → F' as = opW group g₀ j t F as) ∨
      (∃ p : Cube e, IsConst group p ∧
        ∀ as : List (Cube e), as.length = n → F' as = F (shiftFirst p as))) :
    ProdMG group n F ↔ ProdMG group n F' := by
  have congr_iff : ∀ {H H' : List (Cube e) → ℂ},
      (∀ as : List (Cube e), as.length = n → H' as = H as) →
        (ProdMG group n H ↔ ProdMG group n H') := fun hH =>
    ⟨fun h => h.congr hH, fun h => h.congr fun as has => (hH as has).symm⟩
  rcases step with ⟨g₀, j, t, hj, h1, h2, hF'⟩ | ⟨p, hp, hF'⟩
  · exact (ProdMG.opW_iff g₀ hj h1 h2).symm.trans (congr_iff hF')
  · exact (ProdMG.shiftFirst_iff hp).symm.trans (congr_iff hF')

end SymPlGH.Paper.BackFromGeneralPosition
