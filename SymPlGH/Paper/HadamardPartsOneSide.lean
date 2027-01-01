module

public import SymPlGH.Paper.NormalForm.TypesForm

/-!
# Hadamard parts of two normal forms: the comparison on one side

Two steps of the proof of Lemma 3.2(ii) that do not depend on the block.

* **The transfer** (`isHadamardPart_transfer`, `isBlockHadamardPart_transfer`). Let two Hadamard
  factors be related by `H(a, a') = γ_a γ'_{a'} H̃(α a, α' a')` with roots of unity `γ`, `γ'` and
  bijections `α`, `α'` of the indices, and let the multipliers be related degree by degree by
  `ε̃_{α a}(d) = β_d γ_a^d ε_a(d)`, with `β_d ≠ 0`, off the vanishing degrees, which are the same.
  Then every Hadamard part for `H` is, with the indices renamed by `α` (and `α'`) and the phases
  multiplied by `γ` (and `γ'`), a Hadamard part for `H̃`.
* **One side** (`side_relation`). Let the colours of one side carry two normal-form labellings,
  such that the class with bit vector `0` and index `α a` of the second is the class with the bit
  vector `s_u` and the index `a` of the first, two colours have one magnitude in the first exactly
  when they have one in the second, and on the classes of bit vector `s_u` the product of the
  magnitude and the phase in the second is `Ω γ_a` times that in the first. Then the two
  labellings have the same vanishing degrees, and their multipliers are related by
  `ε̃_{α a}(d) = β_d γ_a^d ε_a(d)` with `β_d ≠ 0` off the vanishing degrees.
-/

@[expose] public section

namespace SymPlGH.Paper.PartsTwoForms

open SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

theorem isOfFinOrder_div {x y : K} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    IsOfFinOrder (x / y) := by
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  obtain ⟨k, hk, hyk⟩ := isOfFinOrder_iff_pow_eq_one.1 hy
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n * k, Nat.mul_pos hn hk, ?_⟩
  rw [div_pow, pow_mul, hxn, one_pow, mul_comm, pow_mul, hyk, one_pow, div_one]

theorem isOfFinOrder_mul {x y : K} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    IsOfFinOrder (x * y) := by
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  obtain ⟨k, hk, hyk⟩ := isOfFinOrder_iff_pow_eq_one.1 hy
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n * k, Nat.mul_pos hn hk, ?_⟩
  rw [mul_pow, pow_mul, hxn, one_pow, mul_comm n k, pow_mul, hyk, one_pow, one_mul]

theorem ne_zero_of_isOfFinOrder {x : K} (hx : IsOfFinOrder x) : x ≠ 0 := by
  intro h0
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  rw [h0, zero_pow hn.ne'] at hxn
  exact zero_ne_one hxn

/-! ### The transfer -/

section Transfer

/-- The power sums after renaming the indices by `α` and multiplying the phases by `γ`. -/
theorem powerSum_rename {C I I' : Type} [Fintype C] [DecidableEq I] [DecidableEq I']
    (α : I ≃ I') (γ : I → K) (ind : C → I) (ψ : C → K) (a : I) (d : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x => α (ind x) = α a), (ψ x * γ (ind x)) ^ d =
      γ a ^ d * ∑ x ∈ Finset.univ.filter (fun x => ind x = a), ψ x ^ d := by
  rw [Finset.mul_sum]
  have hf : Finset.univ.filter (fun x => α (ind x) = α a) =
      Finset.univ.filter (fun x => ind x = a) := by
    ext x; simp
  rw [hf]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2, mul_pow, mul_comm]

open Classical in
/-- The constants of the transferred power sums. -/
noncomputable def transferConstant (Z : Set ℕ) (c : ℕ → K) (β : ℕ → K) (d : ℕ) : K :=
  if d ∈ Z then 0 else c d / β d

/-- **The transfer, symmetric form.** -/
theorem isHadamardPart_transfer {C I I' : Type} [Fintype C] [Fintype I] [DecidableEq I]
    [Fintype I'] [DecidableEq I'] {H : Matrix I I K} {H' : Matrix I' I' K} {ε : I → ℕ → K}
    {ε' : I' → ℕ → K} {Z Z' : Set ℕ} (α : I ≃ I') (γ : I → K) (hγ : ∀ a, IsOfFinOrder (γ a))
    (hH : ∀ a b, H a b = γ a * γ b * H' (α a) (α b)) (hZ : ∀ d, d ∈ Z ↔ d ∈ Z')
    (hε : ∀ d, d ∉ Z → ∃ β : K, β ≠ 0 ∧ ∀ a, ε' (α a) d = β * γ a ^ d * ε a d)
    {D : Matrix C C K} (T : TwinnedExpansion H D) {c : ℕ → K} (hc : ∀ d, d ∉ Z → c d ≠ 0)
    (hZT : ∀ d ∈ Z, ∀ b, T.powerSum b d = 0) (hT : ∀ b d, T.powerSum b d = c d * ε b d) :
    ∃ T' : TwinnedExpansion H' D, (∀ x, T'.index x = α (T.index x)) ∧
      ∃ c' : ℕ → K, (∀ d, d ∉ Z' → c' d ≠ 0) ∧ (∀ d ∈ Z', ∀ b, T'.powerSum b d = 0) ∧
        ∀ b d, T'.powerSum b d = c' d * ε' b d := by
  classical
  let T' : TwinnedExpansion H' D :=
    { index := fun x => α (T.index x)
      index_surjective := α.surjective.comp T.index_surjective
      scale := T.scale
      scale_ne_zero := T.scale_ne_zero
      phase := fun x => T.phase x * γ (T.index x)
      phase_finOrder := fun x => isOfFinOrder_mul (T.phase_finOrder x) (hγ _)
      entry := fun x y => by rw [T.entry, hH]; ring }
  have hps : ∀ a d, T'.powerSum (α a) d = γ a ^ d * T.powerSum a d := fun a d =>
    powerSum_rename α γ T.index T.phase a d
  let β : ℕ → K := fun d => if h : d ∉ Z then (hε d h).choose else 1
  have hβ : ∀ d (h : d ∉ Z), β d ≠ 0 ∧ ∀ a, ε' (α a) d = β d * γ a ^ d * ε a d := by
    intro d h
    simp only [β, dif_pos h]
    exact (hε d h).choose_spec
  refine ⟨T', fun x => rfl, transferConstant Z c β, fun d hd => ?_, fun d hd b => ?_,
    fun b d => ?_⟩
  · have hd' : d ∉ Z := fun h => hd ((hZ d).1 h)
    simp only [transferConstant, if_neg hd']
    exact div_ne_zero (hc d hd') (hβ d hd').1
  · obtain ⟨a, rfl⟩ := α.surjective b
    rw [hps, hZT d ((hZ d).2 hd) a, mul_zero]
  · obtain ⟨a, rfl⟩ := α.surjective b
    rw [hps, hT a d]
    by_cases hd : d ∈ Z
    · simp only [transferConstant, if_pos hd, zero_mul]
      rw [← hT a d, hZT d hd a, mul_zero]
    · simp only [transferConstant, if_neg hd]
      rw [(hβ d hd).2 a]
      have := (hβ d hd).1
      field_simp

/-- **The transfer, bipartite form.** -/
theorem isBlockHadamardPart_transfer {L R I J I' J' : Type} [Fintype L] [Fintype R] [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype I'] [DecidableEq I'] [Fintype J']
    [DecidableEq J'] {H : Matrix I J K} {H' : Matrix I' J' K} {ε : I → ℕ → K} {ν : J → ℕ → K}
    {ε' : I' → ℕ → K} {ν' : J' → ℕ → K} {Z W Z' W' : Set ℕ} (α : I ≃ I') (α' : J ≃ J')
    (γ : I → K) (γ' : J → K) (hγ : ∀ a, IsOfFinOrder (γ a)) (hγ' : ∀ a, IsOfFinOrder (γ' a))
    (hH : ∀ a b, H a b = γ a * γ' b * H' (α a) (α' b)) (hZ : ∀ d, d ∈ Z ↔ d ∈ Z')
    (hW : ∀ d, d ∈ W ↔ d ∈ W')
    (hε : ∀ d, d ∉ Z → ∃ β : K, β ≠ 0 ∧ ∀ a, ε' (α a) d = β * γ a ^ d * ε a d)
    (hν : ∀ d, d ∉ W → ∃ β : K, β ≠ 0 ∧ ∀ a, ν' (α' a) d = β * γ' a ^ d * ν a d)
    {D : Matrix L R K} (T : TwinnedBlockExpansion H D) {c e : ℕ → K}
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hZT : ∀ d ∈ Z, ∀ i, T.rowPowerSum i d = 0)
    (hT : ∀ i d, T.rowPowerSum i d = c d * ε i d)
    (he : ∀ d, d ∉ W → e d ≠ 0) (hWT : ∀ d ∈ W, ∀ j, T.colPowerSum j d = 0)
    (hT' : ∀ j d, T.colPowerSum j d = e d * ν j d) :
    ∃ T' : TwinnedBlockExpansion H' D, (∀ x, T'.rowIndex x = α (T.rowIndex x)) ∧
      (∀ y, T'.colIndex y = α' (T.colIndex y)) ∧ ∃ c' e' : ℕ → K,
        ((∀ d, d ∉ Z' → c' d ≠ 0) ∧ (∀ d ∈ Z', ∀ i, T'.rowPowerSum i d = 0) ∧
          ∀ i d, T'.rowPowerSum i d = c' d * ε' i d) ∧
        ((∀ d, d ∉ W' → e' d ≠ 0) ∧ (∀ d ∈ W', ∀ j, T'.colPowerSum j d = 0) ∧
          ∀ j d, T'.colPowerSum j d = e' d * ν' j d) := by
  classical
  let T' : TwinnedBlockExpansion H' D :=
    { rowIndex := fun x => α (T.rowIndex x)
      colIndex := fun y => α' (T.colIndex y)
      rowIndex_surjective := α.surjective.comp T.rowIndex_surjective
      colIndex_surjective := α'.surjective.comp T.colIndex_surjective
      scale := T.scale
      scale_ne_zero := T.scale_ne_zero
      rowPhase := fun x => T.rowPhase x * γ (T.rowIndex x)
      colPhase := fun y => T.colPhase y * γ' (T.colIndex y)
      rowPhase_finOrder := fun x => isOfFinOrder_mul (T.rowPhase_finOrder x) (hγ _)
      colPhase_finOrder := fun y => isOfFinOrder_mul (T.colPhase_finOrder y) (hγ' _)
      entry := fun x y => by rw [T.entry, hH]; ring }
  have hps : ∀ a d, T'.rowPowerSum (α a) d = γ a ^ d * T.rowPowerSum a d := fun a d =>
    powerSum_rename α γ T.rowIndex T.rowPhase a d
  have hps' : ∀ a d, T'.colPowerSum (α' a) d = γ' a ^ d * T.colPowerSum a d := fun a d =>
    powerSum_rename α' γ' T.colIndex T.colPhase a d
  let β : ℕ → K := fun d => if h : d ∉ Z then (hε d h).choose else 1
  have hβ : ∀ d (h : d ∉ Z), β d ≠ 0 ∧ ∀ a, ε' (α a) d = β d * γ a ^ d * ε a d := by
    intro d h
    simp only [β, dif_pos h]
    exact (hε d h).choose_spec
  let β' : ℕ → K := fun d => if h : d ∉ W then (hν d h).choose else 1
  have hβ' : ∀ d (h : d ∉ W), β' d ≠ 0 ∧ ∀ a, ν' (α' a) d = β' d * γ' a ^ d * ν a d := by
    intro d h
    simp only [β', dif_pos h]
    exact (hν d h).choose_spec
  refine ⟨T', fun x => rfl, fun y => rfl, transferConstant Z c β, transferConstant W e β',
    ⟨fun d hd => ?_, fun d hd b => ?_, fun b d => ?_⟩, ⟨fun d hd => ?_, fun d hd b => ?_,
    fun b d => ?_⟩⟩
  · have hd' : d ∉ Z := fun h => hd ((hZ d).1 h)
    simp only [transferConstant, if_neg hd']
    exact div_ne_zero (hc d hd') (hβ d hd').1
  · obtain ⟨a, rfl⟩ := α.surjective b
    rw [hps, hZT d ((hZ d).2 hd) a, mul_zero]
  · obtain ⟨a, rfl⟩ := α.surjective b
    rw [hps, hT a d]
    by_cases hd : d ∈ Z
    · simp only [transferConstant, if_pos hd, zero_mul]
      rw [← hT a d, hZT d hd a, mul_zero]
    · simp only [transferConstant, if_neg hd]
      rw [(hβ d hd).2 a]
      have := (hβ d hd).1
      field_simp
  · have hd' : d ∉ W := fun h => hd ((hW d).1 h)
    simp only [transferConstant, if_neg hd']
    exact div_ne_zero (he d hd') (hβ' d hd').1
  · obtain ⟨a, rfl⟩ := α'.surjective b
    rw [hps', hWT d ((hW d).2 hd) a, mul_zero]
  · obtain ⟨a, rfl⟩ := α'.surjective b
    rw [hps', hT' a d]
    by_cases hd : d ∈ W
    · simp only [transferConstant, if_pos hd, zero_mul]
      rw [← hT' a d, hWT d hd a, mul_zero]
    · simp only [transferConstant, if_neg hd]
      rw [(hβ' d hd).2 a]
      have := (hβ' d hd).1
      field_simp

end Transfer

/-! ### One side -/

section Side

open Classical

variable {X : Type} [Fintype X] {e e' m m' t t' : ℕ}

/-- A sum over the twins of one class as a sum over the colours. -/
theorem sum_twins_eq_sum_colours (c : X ≃ (Fin e → Fin 2) × Fin m × Fin t)
    (s : Fin e → Fin 2) (a : Fin m) (h : Fin t → K) :
    ∑ k, h k = ∑ x, if (c x).1 = s ∧ (c x).2.1 = a then h (c x).2.2 else 0 := by
  rw [Equiv.sum_comp c (fun p => if p.1 = s ∧ p.2.1 = a then h p.2.2 else 0)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro s' _ hs
    simp [hs]
  · simp

/-- **One side of two normal forms.** -/
theorem side_relation (c : X ≃ (Fin e → Fin 2) × Fin m × Fin t)
    (c' : X ≃ (Fin e' → Fin 2) × Fin m' × Fin t') (hm : 0 < m)
    (ρ : Fin t → K) (ρ' : Fin t' → K) (hρ : ∀ k, ρ k ≠ 0) (hρ' : ∀ k, ρ' k ≠ 0)
    (θ : (Fin e → Fin 2) → Fin m → Fin t → K) (θ' : (Fin e' → Fin 2) → Fin m' → Fin t' → K)
    (hP : ProfileLaw θ ρ) (hP' : ProfileLaw θ' ρ') (hS : SignLaw θ ρ)
    (α : Fin m ≃ Fin m') (su : Fin e → Fin 2)
    (hcls : ∀ x a, ((c' x).1 = 0 ∧ (c' x).2.1 = α a) ↔ ((c x).1 = su ∧ (c x).2.1 = a))
    (hmag : ∀ x x', ρ (c x).2.2 = ρ (c x').2.2 ↔ ρ' (c' x).2.2 = ρ' (c' x').2.2)
    (γ : Fin m → K) (hγ : ∀ a, γ a ≠ 0) (Ω : K) (hΩ : Ω ≠ 0)
    (hrel : ∀ x, (c x).1 = su → ρ' (c' x).2.2 * θ' (c' x).1 (c' x).2.1 (c' x).2.2 =
      Ω * γ (c x).2.1 * (ρ (c x).2.2 * θ (c x).1 (c x).2.1 (c x).2.2)) :
    (∀ d, d ∈ vanishingDegrees θ ρ ↔ d ∈ vanishingDegrees θ' ρ') ∧
      ∀ d, d ∉ vanishingDegrees θ ρ → ∃ β : K, β ≠ 0 ∧
        ∀ a, hP'.multiplier (α a) d = β * γ a ^ d * hP.multiplier a d := by
  set a₀ : Fin m := ⟨0, hm⟩
  -- the magnitude correspondence
  let fK : Fin t → K := fun k => ρ' (c' (c.symm (0, a₀, k))).2.2
  have hfK : ∀ x, ρ' (c' x).2.2 = fK (c x).2.2 := by
    intro x
    refine (hmag x (c.symm (0, a₀, (c x).2.2))).1 ?_
    simp
  have hfK_inj : ∀ k k', fK k = fK k' → ρ k = ρ k' := by
    intro k k' h
    have := (hmag (c.symm (0, a₀, k)) (c.symm (0, a₀, k'))).2 h
    simpa using this
  have hfK_of : ∀ k k', ρ k = ρ k' → fK k = fK k' := by
    intro k k' h
    exact (hmag (c.symm (0, a₀, k)) (c.symm (0, a₀, k'))).1 (by simpa using h)
  have hfK0 : ∀ k, fK k ≠ 0 := fun k => hρ' _
  let g : K → K := fun r => if h : ∃ k, ρ k = r then fK h.choose else 0
  have hg : ∀ k, g (ρ k) = fK k := by
    intro k
    have h : ∃ k', ρ k' = ρ k := ⟨k, rfl⟩
    simp only [g, dif_pos h]
    exact hfK_of _ _ h.choose_spec
  -- the linear map on profiles
  let Λ : ℕ → (K → K) → K → K := fun d v r' =>
    ∑ r ∈ Finset.univ.image ρ, if g r = r' then (r / r') ^ d * v r else 0
  have hΛsmul : ∀ d (z : K) (v : K → K), Λ d (z • v) = z • Λ d v := by
    intro d z v
    funext r'
    simp only [Λ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  have hΛP : ∀ s a d r', Λ d (phaseProfile θ ρ s a d) r' =
      ∑ k, if fK k = r' then (ρ k / r') ^ d * θ s a k ^ d else 0 := by
    intro s a d r'
    have hterm : ∀ r, (if g r = r' then (r / r') ^ d * phaseProfile θ ρ s a d r else 0) =
        ∑ k, if g r = r' then (r / r') ^ d * (if ρ k = r then θ s a k ^ d else 0) else 0 := by
      intro r
      split_ifs
      · simp only [phaseProfile, Finset.mul_sum]
      · simp
    simp only [Λ]
    rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (ρ k)]
    · simp [hg]
    · intro r _ hr
      simp [Ne.symm hr]
    · intro h
      exact absurd (Finset.mem_image_of_mem ρ (Finset.mem_univ k)) h
  -- a profile is zero when its image is zero
  have hΛinj : ∀ s a d, Λ d (phaseProfile θ ρ s a d) = 0 → phaseProfile θ ρ s a d = 0 := by
    intro s a d h0
    funext r
    by_cases hr : ∃ k, ρ k = r
    · obtain ⟨k, rfl⟩ := hr
      have h1 := congrFun h0 (fK k)
      have h2 : Λ d (phaseProfile θ ρ s a d) (fK k) =
          (ρ k / fK k) ^ d * phaseProfile θ ρ s a d (ρ k) := by
        simp only [Λ]
        rw [Finset.sum_eq_single (ρ k)]
        · rw [if_pos (hg k)]
        · intro r hr hne
          obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hr
          rw [if_neg]
          intro h
          exact hne (hfK_inj _ _ (by rw [← hg k']; exact h))
        · intro h
          exact absurd (Finset.mem_image_of_mem ρ (Finset.mem_univ k)) h
      rw [h2, Pi.zero_apply] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (pow_ne_zero _ (div_ne_zero (hρ k) (hfK0 k)))
      · exact h
    · push Not at hr
      simp only [phaseProfile, Pi.zero_apply]
      exact Finset.sum_eq_zero fun k _ => if_neg (hr k)
  -- the profile of the second labelling
  have hP'eq : ∀ a d, phaseProfile θ' ρ' 0 (α a) d =
      ((Ω * γ a) ^ d) • Λ d (phaseProfile θ ρ su a d) := by
    intro a d
    funext r'
    rw [Pi.smul_apply, smul_eq_mul, hΛP]
    simp only [phaseProfile]
    rw [sum_twins_eq_sum_colours c' 0 (α a), sum_twins_eq_sum_colours c su a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (c x).1 = su ∧ (c x).2.1 = a
    · have hc' := (hcls x a).2 hx
      rw [if_pos hc', if_pos hx]
      have hr := hrel x hx.1
      rw [hc'.1, hc'.2, hx.1, hx.2, hfK x] at hr
      rw [hfK x]
      by_cases hk : fK (c x).2.2 = r'
      · rw [if_pos hk, if_pos hk]
        have hθ' : θ' 0 (α a) (c' x).2.2 =
            Ω * γ a * ρ (c x).2.2 * θ su a (c x).2.2 / fK (c x).2.2 := by
          rw [eq_div_iff (hfK0 _), mul_comm, hr]; ring
        rw [hθ', ← hk, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
        ring
      · rw [if_neg hk, if_neg hk, mul_zero]
    · rw [if_neg (fun h => hx ((hcls x a).1 h)), if_neg hx, mul_zero]
  -- with the sign law
  let sg : ℕ → K := fun d => signCharacter (hS d).choose su
  have hsg : ∀ d, sg d ≠ 0 := fun d => signCharacter_ne_zero _ _
  have hP'eq' : ∀ a d, phaseProfile θ' ρ' 0 (α a) d =
      (γ a ^ d) • ((Ω ^ d * sg d) • Λ d (phaseProfile θ ρ 0 a d)) := by
    intro a d
    rw [hP'eq, (hS d).choose_spec su a, hΛsmul, smul_smul, smul_smul]
    congr 1
    simp only [sg]
    ring
  have hscal : ∀ a d, γ a ^ d * (Ω ^ d * sg d) ≠ 0 := fun a d =>
    mul_ne_zero (pow_ne_zero _ (hγ a)) (mul_ne_zero (pow_ne_zero _ hΩ) (hsg d))
  have hzero : ∀ a d, phaseProfile θ' ρ' 0 (α a) d = 0 ↔ phaseProfile θ ρ 0 a d = 0 := by
    intro a d
    rw [hP'eq', smul_smul]
    constructor
    · intro h
      apply hΛinj
      funext r
      have := congrFun h r
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (hscal a d)
    · intro h
      rw [h]
      funext r
      simp [Λ]
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · simp only [vanishingDegrees, Set.mem_setOf_eq]
    constructor
    · intro h b
      obtain ⟨a, rfl⟩ := α.surjective b
      exact (hzero a d).2 (h a)
    · intro h a
      exact (hzero a d).1 (h (α a))
  · simp only [vanishingDegrees, Set.mem_setOf_eq] at hd
    push Not at hd
    obtain ⟨a₁, ha₁⟩ := hd
    set V : K → K := (Ω ^ d * sg d) • Λ d (hP.vector d) with hVdef
    have hrep : ∀ a, hP'.multiplier (α a) d • hP'.vector d = (γ a ^ d * hP.multiplier a d) • V := by
      intro a
      rw [← hP'.profile_eq, hP'eq', hP.profile_eq, hΛsmul, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    -- a point where `V` is not zero
    have hV : V ≠ 0 := by
      intro hV0
      apply ha₁
      apply hΛinj
      rw [hP.profile_eq, hΛsmul]
      have : Λ d (hP.vector d) = 0 := by
        funext r
        have := congrFun hV0 r
        simp only [V, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero _ hΩ) (hsg d))
      rw [this, smul_zero]
    obtain ⟨r₀, hr₀⟩ : ∃ r, V r ≠ 0 := by
      by_contra h
      push Not at h
      exact hV (funext h)
    have hε₁ : hP.multiplier a₁ d ≠ 0 := by
      intro h0
      apply ha₁
      rw [hP.profile_eq, h0, zero_smul]
    have hpt : ∀ a, hP'.multiplier (α a) d * hP'.vector d r₀ = γ a ^ d * hP.multiplier a d * V r₀ := by
      intro a
      have := congrFun (hrep a) r₀
      simpa only [Pi.smul_apply, smul_eq_mul] using this
    have hε'₁ : hP'.multiplier (α a₁) d ≠ 0 := by
      intro h0
      have := hpt a₁
      rw [h0, zero_mul] at this
      exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hγ a₁)) hε₁) hr₀) this.symm
    have hπ' : hP'.vector d r₀ ≠ 0 := by
      intro h0
      have := hpt a₁
      rw [h0, mul_zero] at this
      exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hγ a₁)) hε₁) hr₀) this.symm
    refine ⟨V r₀ / hP'.vector d r₀, div_ne_zero hr₀ hπ', fun a => ?_⟩
    have := hpt a
    field_simp
    linear_combination this

end Side

end SymPlGH.Paper.PartsTwoForms
