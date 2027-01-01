module

public import SymPlGH.Paper.ProcedureLaws

/-!
# Step 9 at finitely many degrees

The profiles of root-of-unity phases are periodic in the degree, with period
any common multiple `N` of the orders of the phases (`colourProfile_mod`), so
the two laws hold at every degree as soon as they hold at the degrees
`0 ≤ d < N` (`colourProfileLaw_of_below`, `colourSignLaw_of_below`). The
product of the orders is such a period (`commonPeriod`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure
open scoped BigOperators

variable {X : Type} [Fintype X] {e m : ℕ} (word : X → Fin e → Bool)
  (index : X → Fin m) (mag θ : X → ℂ)

/-- The product of the orders of the phases, a common period. -/
def commonPeriod : ℕ := ∏ x, orderOf (θ x)

theorem commonPeriod_pos (hθ : ∀ x, IsOfFinOrder (θ x)) : 0 < commonPeriod θ :=
  Finset.prod_pos fun x _ => (hθ x).orderOf_pos

theorem pow_commonPeriod (x : X) : θ x ^ commonPeriod θ = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))

variable {N : ℕ}

theorem colourProfile_mod (hN : ∀ x, θ x ^ N = 1) (s : Fin e → Bool) (a : Fin m) (d : ℕ) :
    colourProfile word index mag θ s a d = colourProfile word index mag θ s a (d % N) := by
  classical
  funext v
  unfold colourProfile
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · conv_lhs => rw [← Nat.mod_add_div d N, pow_add, pow_mul, hN x, one_pow, mul_one]
  · rfl

/-- The profile law at the degrees below a period. -/
def ColourProfileLawBelow (N : ℕ) : Prop :=
  ∀ d < N, ∃ π : ℂ → ℂ, ∀ a : Fin m, ∃ ε : ℂ, (IsOfFinOrder ε ∨ ε = 0) ∧
    colourProfile word index mag θ (fun _ => false) a d = ε • π

/-- The sign law at the degrees below a period. -/
def ColourSignLawBelow (N : ℕ) : Prop :=
  ∀ d < N, ∃ b : Fin e → Bool, ∀ (s : Fin e → Bool) (a : Fin m),
    colourProfile word index mag θ s a d = wordSign b s • colourProfile word index mag θ
      (fun _ => false) a d

theorem colourProfileLaw_of_below (hN0 : 0 < N) (hN : ∀ x, θ x ^ N = 1)
    (h : ColourProfileLawBelow word index mag θ N) : ColourProfileLaw word index mag θ := by
  intro d
  obtain ⟨π, hπ⟩ := h (d % N) (Nat.mod_lt d hN0)
  exact ⟨π, fun a => by rw [colourProfile_mod word index mag θ hN]; exact hπ a⟩

theorem colourSignLaw_of_below (hN0 : 0 < N) (hN : ∀ x, θ x ^ N = 1)
    (h : ColourSignLawBelow word index mag θ N) : ColourSignLaw word index mag θ := by
  intro d
  obtain ⟨b, hb⟩ := h (d % N) (Nat.mod_lt d hN0)
  exact ⟨b, fun s a => by
    rw [colourProfile_mod word index mag θ hN,
      colourProfile_mod word index mag θ hN (fun _ => false)]
    exact hb s a⟩

/-- **Finitely many degrees suffice**: for root-of-unity phases, the laws at the
degrees below the common period are the laws at every degree. -/
theorem colourLaws_iff_below (hθ : ∀ x, IsOfFinOrder (θ x)) :
    (ColourProfileLaw word index mag θ ∧ ColourSignLaw word index mag θ) ↔
      (ColourProfileLawBelow word index mag θ (commonPeriod θ) ∧
        ColourSignLawBelow word index mag θ (commonPeriod θ)) := by
  constructor
  · rintro ⟨hP, hS⟩
    exact ⟨fun d _ => hP d, fun d _ => hS d⟩
  · rintro ⟨hP, hS⟩
    exact ⟨colourProfileLaw_of_below word index mag θ (commonPeriod_pos θ hθ)
      (pow_commonPeriod θ) hP,
      colourSignLaw_of_below word index mag θ (commonPeriod_pos θ hθ) (pow_commonPeriod θ) hS⟩

end SymPlGH.Paper.Procedure
