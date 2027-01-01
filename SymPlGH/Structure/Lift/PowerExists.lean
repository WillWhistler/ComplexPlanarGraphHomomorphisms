module

public import SymPlGH.Decision.Run.M1Math
public import SymPlGH.Structure.Lift.ProfileLevels

/-!
# A power for the integer lift exists

See Section 20: one positive integer `k` is chosen with `F_n(k) ≠ 0`
for every active residue on either shore, by trying successive integers; the
largest-level argument proves termination. For a zero-free table whose
entries are roots of unity times positive rationals, `LiftPower A k` holds
for all large `k` (`eventually_liftPower`): the phases are roots of unity, so
finitely many residues suffice, and at each active residue the profile value
is a level sum with a nonzero coefficient vector (`eventually_levelSum_ne_zero`).
-/

@[expose] public section

namespace SymPlGH.Structure

open Filter
open scoped BigOperators

variable {l r : ℕ}

/-- The phases of a specialized zero-free table are roots of unity. -/
theorem rowPhase_isOfFinOrder (A : Fin l → Fin r → ℂ) (hr : 0 < r) (hz : ∀ x y, A x y ≠ 0)
    (hsp : ∀ x y, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ A x y = φ * q) (x : Fin l) :
    IsOfFinOrder (rowPhase A x) := by
  rw [Decision.Run.M1.rowPhase_eq_moduli A (fun x y => ‖A x y‖) (fun _ _ => rfl) hz ⟨0, hr⟩ x]
  obtain ⟨φ1, q1, t1, p1, e1⟩ := hsp x ⟨0, hr⟩
  obtain ⟨φ2, q2, t2, p2, e2⟩ := hsp (rowRep A x) ⟨0, hr⟩
  have n1 : ‖φ1‖ = 1 := by
    obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 t1
    exact Complex.norm_eq_one_of_pow_eq_one hp hk.ne'
  have n2 : ‖φ2‖ = 1 := by
    obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 t2
    exact Complex.norm_eq_one_of_pow_eq_one hp hk.ne'
  have hφ2 : φ2 ≠ 0 := fun h => by rw [h, norm_zero] at n2; exact zero_ne_one n2
  have hq1 : (q1 : ℂ) ≠ 0 := by exact_mod_cast p1.ne'
  have hq2 : (q2 : ℂ) ≠ 0 := by exact_mod_cast p2.ne'
  have r1 : ((‖A x ⟨0, hr⟩‖ : ℝ) : ℂ) = q1 := by
    rw [e1, norm_mul, n1, one_mul, Complex.norm_ratCast, abs_of_pos (by exact_mod_cast p1)]
    push_cast; rfl
  have r2 : ((‖A (rowRep A x) ⟨0, hr⟩‖ : ℝ) : ℂ) = q2 := by
    rw [e2, norm_mul, n2, one_mul, Complex.norm_ratCast, abs_of_pos (by exact_mod_cast p2)]
    push_cast; rfl
  have : A x ⟨0, hr⟩ * ((‖A (rowRep A x) ⟨0, hr⟩‖ : ℝ) : ℂ) /
      (A (rowRep A x) ⟨0, hr⟩ * ((‖A x ⟨0, hr⟩‖ : ℝ) : ℂ)) = φ1 * φ2⁻¹ := by
    rw [r1, r2, e1, e2]
    field_simp
  rw [this]
  exact t1.mul ((isOfFinOrder_iff_pow_eq_one.1 t2).elim fun k ⟨hk, hp⟩ =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by rw [inv_pow, hp, inv_one]⟩)

/-- At every active residue the profile value is nonzero for all large powers. -/
theorem eventually_shore (A : Fin l → Fin r → ℂ) (hr : 0 < r) (hz : ∀ x y, A x y ≠ 0)
    (hsp : ∀ x y, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ A x y = φ * q) :
    ∀ᶠ k : ℕ in atTop, ∀ x n, RowActive A x n → rowProfileValue A x n k ≠ 0 := by
  classical
  -- a common period of the phases
  let N : ℕ := ∏ x, orderOf (rowPhase A x)
  have hNpos : 0 < N := Finset.prod_pos fun x _ =>
    (rowPhase_isOfFinOrder A hr hz hsp x).orderOf_pos
  have hph : ∀ x, rowPhase A x ^ N = 1 := fun x =>
    orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))
  have hlev : ∀ ℓ ∈ Finset.univ.image (rowLevel A), 0 < ℓ := by
    intro ℓ hℓ
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hℓ
    exact Finset.sum_pos (fun y _ => Complex.normSq_pos.2 (hz x y)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have each : ∀ (x : Fin l) (n : Fin N), ∀ᶠ k : ℕ in atTop,
      RowActive A x n → rowProfileValue A x n k ≠ 0 := by
    intro x n
    by_cases ha : RowActive A x n
    · have live : ∃ ℓ ∈ Finset.univ.image (rowLevel A), rowProfile A x n ℓ ≠ 0 := by
        by_contra h
        push Not at h
        apply ha
        funext ℓ
        by_cases hℓ : ℓ ∈ Finset.univ.image (rowLevel A)
        · exact h ℓ hℓ
        · exact Decision.Run.M1.rowProfile_supp A x n ℓ fun x'' e =>
            hℓ (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x''))
      filter_upwards [eventually_levelSum_ne_zero _ hlev _ live] with k hk
      intro _
      rwa [rowProfileValue_eq_levelSum]
    · exact Eventually.of_forall fun _ h => absurd h ha
  have all : ∀ᶠ k : ℕ in atTop, ∀ (x : Fin l) (n : Fin N),
      RowActive A x n → rowProfileValue A x n k ≠ 0 := by
    rw [eventually_all]; intro x
    rw [eventually_all]; exact each x
  filter_upwards [all] with k hk
  intro x n ha
  have h1 : RowActive A x (n % N) := by
    rwa [RowActive, Decision.Run.M1.rowProfile_mod A hph]
  have h2 := hk x ⟨n % N, Nat.mod_lt _ hNpos⟩ h1
  have hv : rowProfileValue A x (n % N) k = rowProfileValue A x n k := by
    unfold rowProfileValue
    refine Finset.sum_congr rfl fun x' _ => ?_
    split_ifs
    · rw [Decision.Run.M1.pow_mod_eq (hph x') n]
    · rfl
  rwa [← hv]

/-- **A power for the lift exists.** -/
theorem exists_liftPower {l r : ℕ} (A : Fin l → Fin r → ℂ) (hl : 0 < l) (hr : 0 < r)
    (hz : ∀ x y, A x y ≠ 0)
    (hsp : ∀ x y, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ A x y = φ * q) :
    ∃ k, LiftPower A k := by
  have hzT : ∀ y x, transposeTable A y x ≠ 0 := fun y x => hz x y
  have hspT : ∀ y x, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ transposeTable A y x = φ * q :=
    fun y x => hsp x y
  obtain ⟨k, hk⟩ := ((eventually_shore A hr hz hsp).and
    ((eventually_shore (transposeTable A) hl hzT hspT).and (eventually_ge_atTop 1))).exists
  exact ⟨k, by omega, hk.1, hk.2.1⟩

end SymPlGH.Structure
