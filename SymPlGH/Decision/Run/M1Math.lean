module

public import SymPlGH.Structure.Edge
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The class tests of the integer lift in finite form

Section 40, Stage 2 (the two ranks and every profile are checked by the cross
equations of Section 20 over one period `T(D)` for the degree bound `D` of the described numbers). The tests
`RankTest` and `RowProfileLaw` of `Lift/Tests` quantify over all residues and over coefficient
vectors and roots of unity. This file reduces them to finitely many equations:

* `lawAt_iff`: at one residue, test holds exactly when either all
  profiles vanish at the row levels, or some profile `P x₀` is nonzero at a
  level `ℓ₁` and every profile satisfies the cross equations
  `P x ℓ · P x₀ ℓ₁ = P x ℓ₁ · P x₀ ℓ` with `(P x ℓ₁ / P x₀ ℓ₁)^N ∈ {1}` or
  `P x ℓ₁ = 0`, provided torsion ratios have `N`-th power one;
* `rowProfileLaw_iff`: when the phases have `N`-th power one, the residues
  `n < N` suffice;
* `rowPhase_eq_moduli`: the phase of a row is
  `A x y₀ ρ_{m y₀} / (A m y₀ ρ_{x y₀})`, `m` the representative, when the
  moduli `ρ` of the entries are known;
* `rank_eq_count_iff`: the rank equals the number of row classes exactly
  when the representative rows are independent.
-/

@[expose] public section

namespace SymPlGH.Decision.Run.M1

open SymPlGH.Structure
open scoped ComplexConjugate BigOperators

variable {l r : ℕ}

/-! ### One residue -/

/-- The profile test at one residue in finite form. -/
def LawAt (P : Fin l → ℝ → ℂ) (lev : Fin l → ℝ) (N : ℕ) : Prop :=
  (∀ x x'', P x (lev x'') = 0) ∨
    ∃ x₀ x₁, P x₀ (lev x₁) ≠ 0 ∧ ∀ x,
      (∀ x'', P x (lev x'') * P x₀ (lev x₁) = P x (lev x₁) * P x₀ (lev x'')) ∧
      (P x (lev x₁) = 0 ∨ (P x (lev x₁) / P x₀ (lev x₁)) ^ N = 1)

/-- Under the support and torsion conditions, the profile law holds exactly when all profiles
    vanish or they are torsion-or-zero multiples of one nonzero function. -/
theorem lawAt_iff (P : Fin l → ℝ → ℂ) (lev : Fin l → ℝ) (N : ℕ) (hN : 0 < N)
    (hsupp : ∀ x ℓ, (∀ x'', ℓ ≠ lev x'') → P x ℓ = 0)
    (htor : ∀ x x₀ ℓ, IsOfFinOrder (P x ℓ / P x₀ ℓ) → (P x ℓ / P x₀ ℓ) ^ N = 1) :
    LawAt P lev N ↔ ((∀ x, P x = 0) ∨
      ∃ c : ℝ → ℂ, c ≠ 0 ∧ ∀ x, ∃ ω : ℂ, IsTorsionOrZero ω ∧ P x = ω • c) := by
  constructor
  · rintro (h | ⟨x₀, x₁, hne, hall⟩)
    · left
      intro x
      funext ℓ
      by_cases hl : ∃ x'', ℓ = lev x''
      · obtain ⟨x'', rfl⟩ := hl
        exact h x x''
      · exact hsupp x ℓ fun x'' e => hl ⟨x'', e⟩
    · right
      refine ⟨P x₀, fun h0 => hne (by rw [h0]; rfl), fun x =>
        ⟨P x (lev x₁) / P x₀ (lev x₁), ?_, ?_⟩⟩
      · rcases (hall x).2 with h | h
        · left; rw [h, zero_div]
        · right; exact ⟨N, hN, h⟩
      · funext ℓ
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hl : ∃ x'', ℓ = lev x''
        · obtain ⟨x'', rfl⟩ := hl
          have := (hall x).1 x''
          field_simp
          linear_combination this
        · rw [hsupp x ℓ fun x'' e => hl ⟨x'', e⟩, hsupp x₀ ℓ fun x'' e => hl ⟨x'', e⟩, mul_zero]
  · rintro (h | ⟨c, -, hω⟩)
    · left
      intro x x''
      rw [h x]; rfl
    · by_cases hz : ∀ x x'', P x (lev x'') = 0
      · exact Or.inl hz
      push Not at hz
      obtain ⟨x₀, x₁, hne⟩ := hz
      right
      refine ⟨x₀, x₁, hne, fun x => ?_⟩
      choose ω hωt hωe using hω
      have e : ∀ y ℓ, P y ℓ = ω y * c ℓ := fun y ℓ => by rw [hωe y]; rfl
      refine ⟨fun x'' => by rw [e, e, e, e]; ring, ?_⟩
      by_cases h0 : P x (lev x₁) = 0
      · exact Or.inl h0
      right
      have hc : c (lev x₁) ≠ 0 := fun h => hne (by rw [e, h, mul_zero])
      have hω₀ : ω x₀ ≠ 0 := fun h => hne (by rw [e, h, zero_mul])
      have hωx : ω x ≠ 0 := fun h => h0 (by rw [e, h, zero_mul])
      have ratio : P x (lev x₁) / P x₀ (lev x₁) = ω x / ω x₀ := by
        rw [e, e, mul_div_mul_right _ _ hc]
      apply htor x x₀ (lev x₁)
      rw [ratio, div_eq_mul_inv]
      obtain ⟨k, hk, hpk⟩ := (hωt x).resolve_left hωx
      obtain ⟨k', hk', hpk'⟩ := (hωt x₀).resolve_left hω₀
      exact (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, hpk⟩).mul
        (isOfFinOrder_iff_pow_eq_one.2 ⟨k', hk', by rw [inv_pow, hpk', inv_one]⟩)

/-! ### Finitely many residues -/

/-- If `z^N = 1` then `z^(n mod N) = z^n`. -/
theorem pow_mod_eq {z : ℂ} {N : ℕ} (h : z ^ N = 1) (n : ℕ) : z ^ (n % N) = z ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n N, pow_add, pow_mul, h, one_pow, mul_one]

/-- If all row phases are `N`-th roots of unity, the row profile depends on `n` modulo `N`. -/
theorem rowProfile_mod (A : Fin l → Fin r → ℂ) {N : ℕ} (hph : ∀ x, rowPhase A x ^ N = 1)
    (x : Fin l) (n : ℕ) : rowProfile A x (n % N) = rowProfile A x n := by
  classical
  unfold rowProfile
  funext ℓ
  refine Finset.sum_congr rfl fun x' _ => ?_
  split_ifs
  · exact pow_mod_eq (hph x') n
  · rfl

/-- The row profile vanishes at every level that is not a row level. -/
theorem rowProfile_supp (A : Fin l → Fin r → ℂ) (x : Fin l) (n : ℕ) (ℓ : ℝ)
    (h : ∀ x'', ℓ ≠ rowLevel A x'') : rowProfile A x n ℓ = 0 := by
  classical
  unfold rowProfile
  refine Finset.sum_eq_zero fun x' _ => ?_
  exact ite_eq_right_iff.2 fun hh => absurd hh.2.symm (h x')

/-- **The profile test on finitely many residues.** -/
theorem rowProfileLaw_iff (A : Fin l → Fin r → ℂ) (N : ℕ) (hN : 0 < N)
    (hph : ∀ x, rowPhase A x ^ N = 1)
    (htor : ∀ n x x₀ ℓ, IsOfFinOrder (rowProfile A x n ℓ / rowProfile A x₀ n ℓ) →
      (rowProfile A x n ℓ / rowProfile A x₀ n ℓ) ^ N = 1) :
    RowProfileLaw A ↔ ∀ n < N, LawAt (fun x => rowProfile A x n) (rowLevel A) N := by
  have key : ∀ n, LawAt (fun x => rowProfile A x n) (rowLevel A) N ↔
      ((∀ x, rowProfile A x n = 0) ∨ ∃ c : ℝ → ℂ, c ≠ 0 ∧ ∀ x, ∃ ω : ℂ, IsTorsionOrZero ω ∧
        rowProfile A x n = ω • c) := fun n =>
    lawAt_iff _ _ N hN (fun x ℓ h => rowProfile_supp A x n ℓ h) (htor n)
  constructor
  · intro h n _
    exact (key n).2 (h n)
  · intro h n
    have := (key (n % N)).1 (h _ (Nat.mod_lt _ hN))
    simpa only [rowProfile_mod A hph] using this

/-! ### Phases from the moduli -/

/-- The level of a row is the sum of the squared moduli of its entries. -/
theorem rowLevel_eq_moduli (A : Fin l → Fin r → ℂ) (ρ : Fin l → Fin r → ℝ)
    (hρ : ∀ x y, ‖A x y‖ = ρ x y) (x : Fin l) : rowLevel A x = ∑ y, ρ x y ^ 2 := by
  unfold rowLevel
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.normSq_eq_norm_sq, hρ]

/-- **The phase of a row from the moduli.** -/
theorem rowPhase_eq_moduli (A : Fin l → Fin r → ℂ) (ρ : Fin l → Fin r → ℝ)
    (hρ : ∀ x y, ‖A x y‖ = ρ x y) (hA : ∀ x y, A x y ≠ 0) (y0 : Fin r) (x : Fin l) :
    rowPhase A x = A x y0 * (ρ (rowRep A x) y0 : ℂ) / (A (rowRep A x) y0 * (ρ x y0 : ℂ)) := by
  set m := rowRep A x
  obtain ⟨κ, hκ, hrow⟩ := rowsProportional_rowRep A x
  have hlevm : (rowLevel A m : ℂ) = ∑ y, A m y * conj (A m y) := by
    unfold rowLevel
    push_cast
    exact Finset.sum_congr rfl fun y _ => (Complex.mul_conj _).symm
  have hpos : 0 < rowLevel A m :=
    Finset.sum_pos' (fun y _ => Complex.normSq_nonneg _)
      ⟨y0, Finset.mem_univ _, Complex.normSq_pos.2 (hA m y0)⟩
  have ratio : rowRatio A x m = κ := by
    unfold rowRatio
    simp only [hrow, mul_assoc, ← Finset.mul_sum]
    rw [← hlevm, mul_div_assoc, div_self (by exact_mod_cast hpos.ne'), mul_one]
  have hlevx : rowLevel A x = Complex.normSq κ * rowLevel A m := by
    unfold rowLevel
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hrow, Complex.normSq_mul]
  have hκpos : 0 < Complex.normSq κ := Complex.normSq_pos.2 hκ
  have root : Real.sqrt (rowLevel A m / rowLevel A x) = ‖κ‖⁻¹ := by
    rw [hlevx, div_mul_cancel_right₀ hpos.ne', Real.sqrt_inv, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hnorm : ‖κ‖ = ρ x y0 / ρ m y0 := by
    have h := congrArg norm (hrow y0)
    rw [norm_mul, hρ, hρ] at h
    have : ρ m y0 ≠ 0 := by rw [← hρ]; exact norm_ne_zero_iff.2 (hA m y0)
    field_simp
    linarith
  have hκ' : κ = A x y0 / A m y0 := by rw [hrow y0, mul_div_assoc, div_self (hA m y0), mul_one]
  unfold rowPhase
  rw [ratio, root, hnorm, hκ']
  have h1 : (ρ m y0 : ℂ) ≠ 0 := by
    have : ρ m y0 ≠ 0 := by rw [← hρ]; exact norm_ne_zero_iff.2 (hA m y0)
    exact_mod_cast this
  have h2 : (ρ x y0 : ℂ) ≠ 0 := by
    have : ρ x y0 ≠ 0 := by rw [← hρ]; exact norm_ne_zero_iff.2 (hA x y0)
    exact_mod_cast this
  push_cast
  field_simp [hA m y0]

/-! ### The rank -/

/-- **Rank and classes.** -/
theorem rank_eq_count_iff (A : Fin l → Fin r → ℂ) :
    (Matrix.of A).rank = rowClassCount A ↔
      ∀ c : Fin l → ℂ, (∀ x, c x ≠ 0 → rowRep A x = x) → (∀ y, ∑ x, c x * A x y = 0) → c = 0 := by
  classical
  let R := {x : Fin l // rowRep A x = x}
  let v : R → Fin r → ℂ := fun x => A x.1
  have hcount : rowClassCount A = Fintype.card R := by
    unfold rowClassCount
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨y, rfl⟩
      exact rowRep_eq_of_proportional (rowsProportional_symm (rowsProportional_rowRep A y))
    · intro h; exact ⟨x, h⟩
  have hspan : Submodule.span ℂ (Set.range (Matrix.of A).row) = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      obtain ⟨κ, -, hrow⟩ := rowsProportional_rowRep A x
      have hm : rowRep A (rowRep A x) = rowRep A x :=
        rowRep_eq_of_proportional (rowsProportional_symm (rowsProportional_rowRep A x))
      have : (Matrix.of A).row x = κ • v ⟨rowRep A x, hm⟩ := by
        funext y; simp [Matrix.row, v, hrow y]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x.1, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, hspan, hcount]
  rw [show Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = (Set.range v).finrank ℂ from rfl,
    eq_comm, ← linearIndependent_iff_card_eq_finrank_span, Fintype.linearIndependent_iff]
  have hsub : ∀ f : Fin l → ℂ, (∀ x, ¬ rowRep A x = x → f x = 0) →
      ∑ x, f x = ∑ x : R, f x.1 := by
    intro f hf
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => rowRep A x = x) f,
      Finset.sum_eq_zero (s := Finset.univ) (f := fun x : {x // ¬ rowRep A x = x} => f x.1)
        (fun x _ => hf x.1 x.2), add_zero]
  constructor
  · intro h c hc hsum
    funext x
    by_cases hx : c x = 0
    · exact hx
    have hxR := hc x hx
    refine h (fun i => c i.1) ?_ ⟨x, hxR⟩
    funext y
    rw [Finset.sum_apply, Pi.zero_apply, ← hsum y, hsub (fun x => c x * A x y) (fun x hx' => by
      by_contra hne
      exact hx' (hc x (left_ne_zero_of_mul hne)))]
    rfl
  · intro h g hg i
    let c : Fin l → ℂ := fun x => if hx : rowRep A x = x then g ⟨x, hx⟩ else 0
    have hc0 := h c (fun x hx => by
      by_contra h'
      exact hx (by simp [c, h'])) (fun y => by
      have := congrFun hg y
      rw [Finset.sum_apply] at this
      rw [hsub (fun x => c x * A x y) (fun x hx => by simp [c, hx])]
      rw [Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [c, x.2, v])
    have := congrFun hc0 i.1
    simpa [c, i.2] using this

end SymPlGH.Decision.Run.M1
