module

public import SymPlGH.Paper.Witnesses.PinnedOrdinary

/-!
# Identities for evaluating formula (5) with pins

* `map_pinnedSiteIsingSum`: a ring map carries a pinned Ising sum to the
  pinned Ising sum of the image coupling.
* `exists_periodicCharacter`: the moment law of a shore of a presentation
  holds with a character that is periodic in the degree. The phases are
  roots of unity, so every moment depends on the degree only modulo a common
  period `N`, and the character at `d` may be taken at `d mod N`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Paper.Formula
open scoped BigOperators

/-! ### Ring maps and pinned Ising sums -/

theorem map_pinnedBitWeight {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (site : Bool)
    (pin : Option Bool) (c : Bool) :
    φ (pinnedBitWeight site pin c) = pinnedBitWeight site pin c := by
  unfold pinnedBitWeight
  cases pin with
  | some b => by_cases h : c = b <;> simp [h]
  | none => by_cases h : site = true ∧ c = true <;> simp [h]

/-- A ring map carries a pinned Ising sum to the pinned Ising sum with the
image coupling. -/
theorem map_pinnedSiteIsingSum {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E)
    (κ : K) (sites : V → Bool) (pins : V → Option Bool) :
    φ (pinnedSiteIsingSum G κ sites pins) = pinnedSiteIsingSum G (φ κ) sites pins := by
  unfold pinnedSiteIsingSum unaryIsingSum pinnedSiteWeight
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, map_prod, map_prod]
  congr 1
  · exact Finset.prod_congr rfl fun v _ => map_pinnedBitWeight φ _ _ _
  · refine Finset.prod_congr rfl fun ε _ => ?_
    split_ifs <;> simp

/-! ### Periodic characters -/

/-- A common period of finitely many roots of unity. -/
theorem exists_common_period {n : ℕ} (θ : Fin n → ℂ) (hθ : ∀ x, IsOfFinOrder (θ x)) :
    ∃ N, 0 < N ∧ ∀ x, θ x ^ N = 1 := by
  refine ⟨∏ x, orderOf (θ x), Finset.prod_pos fun x _ => (hθ x).orderOf_pos, fun x => ?_⟩
  exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))

theorem classMoment_eq_classMoment_mod {n : ℕ} {Cr Ax : Type} [DecidableEq Cr] (lab : Fin n → Cr)
    (word : Fin n → Ax → Bool) (θ : Fin n → ℂ) {N : ℕ} (hN : ∀ x, θ x ^ N = 1) (a : Cr)
    (s : Ax → Bool) (d : ℕ) :
    classMoment lab word θ a s d = classMoment lab word θ a s (d % N) := by
  classical
  unfold classMoment
  exact Finset.sum_congr rfl fun x _ => pow_eq_pow_mod d (hN x)

/-- **A periodic character for the left moment law.** -/
theorem exists_periodicCharacter {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A) :
    ∃ (N : ℕ) (b : ℕ → G.Axis → Bool), 0 < N ∧ (∀ d, b d = b (d % N)) ∧
      ∀ a s d, classMoment G.leftCore G.leftWord G.leftPhase a s d =
        classMoment G.leftCore G.leftWord G.leftPhase a (fun _ => false) d * wordSign (b d) s := by
  obtain ⟨N, hN, hθ⟩ := exists_common_period G.leftPhase G.leftPhase_torsion
  refine ⟨N, fun d => leftCharacter G (d % N), hN, fun d => by simp only [Nat.mod_mod],
      fun a s d => ?_⟩
  rw [classMoment_eq_classMoment_mod _ _ _ hθ a s d, classMoment_eq_classMoment_mod _ _ _ hθ a _ d]
  exact leftCharacter_law G a s (d % N)

/-- **A periodic character for the right moment law.** -/
theorem exists_periodicCharacter_right {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A) :
    ∃ (N : ℕ) (b : ℕ → G.Axis → Bool), 0 < N ∧ (∀ d, b d = b (d % N)) ∧
      ∀ a s d, classMoment G.rightCore G.rightWord G.rightPhase a s d =
        classMoment G.rightCore G.rightWord G.rightPhase a (fun _ => false) d *
          wordSign (b d) s := by
  obtain ⟨N, hN, hθ⟩ := exists_common_period G.rightPhase G.rightPhase_torsion
  refine ⟨N, fun d => rightCharacter G (d % N), hN, fun d => by simp only [Nat.mod_mod],
      fun a s d => ?_⟩
  rw [classMoment_eq_classMoment_mod _ _ _ hθ a s d, classMoment_eq_classMoment_mod _ _ _ hθ a _ d]
  exact rightCharacter_law G a s (d % N)

end SymPlGH.Paper.Witnesses
