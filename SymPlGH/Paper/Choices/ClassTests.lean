module

public import SymPlGH.Paper.Choices.TransportedPresentation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The class tests at the second purification

Section 47. In the setting of `TransportInput` (the first
purification `B` passes the class tests, its lift has a presentation, and a
comparison `J` goes from `B` to the second purification `B'`):

* rows of `B'` are proportional exactly when the rows of `B` are
  (`proportional_iff`), so the canonical representatives agree;
* the twin phase of `B'` is that of `B` times `ε_o / ε_x`, with `o` the
  representative and `ε` the level-dependent phase of `J(w)`
  (`rowPhase_eq`);
* the levels of `B'` are an injective function of the levels of `B`
  (`level'_iff`);
* hence the profile of `B'` at the new level `l'_z` is
  `(ε_o/ε_z)^n` times the profile of `B` at `l_z` (`rowProfile_eq`), the
  profile law passes to `B'` (`row_profile_law'`), and a residue is active for
  `B'` exactly when it is active for `B` (`rowActive_iff`);
* the rank test passes to `B'` from the rank test of its lift
  (`rankTest_of_copyTable`).
-/

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure SymPlGH.Paper.Formula
open scoped BigOperators

variable {l r : ℕ}

/-- The rank test passes from a lift back to the table it copies. -/
theorem rankTest_of_copyTable {m n : ℕ} (A : Fin l → Fin r → ℂ) (E : Fin m → Fin l)
    (E' : Fin n → Fin r) (w : Fin l → ℂ) (w' : Fin r → ℂ) (onto : Function.Surjective E)
    (onto' : Function.Surjective E') (hw : ∀ x, w x ≠ 0) (hw' : ∀ y, w' y ≠ 0)
    (h : RankTest (copyTable A E E' w w')) : RankTest A := by
  obtain ⟨h1, h2⟩ := h
  have rows := rowClassCount_copyTable A E E' w w' onto onto' hw hw'
  have cols := rowClassCount_copyTable (transposeTable A) E' E w' w onto' onto hw' hw
  rw [← copyTable_transpose] at cols
  refine ⟨?_, ?_⟩
  · rw [← rows, ← cols]; exact h1
  · rw [← rank_copyTable A E E' w w' onto onto' hw hw', ← rows]; exact h2


namespace TransportInput

variable {B B' : Fin l → Fin r → ℂ} (I : TransportInput B B')

/-- A copy of each colour in the second lift. -/
abbrev κι : Fin l → Fin I.L'.m := Function.surjInv I.L'.onto

theorem L't_ne_zero (x : Fin l) : (I.L'.t x : ℂ) ≠ 0 := by exact_mod_cast (I.L'.t_pos x).ne'

theorem L't'_ne_zero (y : Fin r) : (I.L'.t' y : ℂ) ≠ 0 := by exact_mod_cast (I.L'.t'_pos y).ne'

include I in
/-- Rows of the second purification are proportional exactly when the rows of
the first are. -/
theorem proportional_iff (x x' : Fin l) :
    RowsProportional B' x x' ↔ RowsProportional B x x' := by
  have hx : I.L'.E (I.κι x) = x := Function.surjInv_eq I.L'.onto x
  have hx' : I.L'.E (I.κι x') = x' := Function.surjInv_eq I.L'.onto x'
  have h1 := rowsProportional_copyTable_iff B' I.L'.E I.L'.E' (fun x => (I.L'.t x : ℂ))
    (fun y => (I.L'.t' y : ℂ)) I.L'.onto' I.L't_ne_zero I.L't'_ne_zero (I.κι x) (I.κι x')
  rw [hx, hx'] at h1
  have h2 := I.presentation.rowsProportional_iff (I.κι x) (I.κι x')
  have h3 := labels_iff_proportional I.G₀ I.L.onto' I.w_ne_zero I.w'_ne_zero (I.ι x) (I.ι x')
  rw [Function.surjInv_eq I.L.onto, Function.surjInv_eq I.L.onto] at h3
  rw [← h1]
  refine h2.trans ?_
  change (I.G₀.leftCore (I.ι (I.L'.E (I.κι x))) = I.G₀.leftCore (I.ι (I.L'.E (I.κι x'))) ∧
    I.G₀.leftWord (I.ι (I.L'.E (I.κι x))) = I.G₀.leftWord (I.ι (I.L'.E (I.κι x')))) ↔ _
  rw [hx, hx']
  exact h3

include I in
theorem rowRep_eq (x : Fin l) : rowRep B' x = rowRep B x := by
  classical
  unfold rowRep
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact I.proportional_iff x z

/-- The image of an element of the group of modulus one under `J` has
modulus one only if the element has. -/
theorem norm_eq_one_of_J {z : ℂ} (hz : IsPurified I.T.π z) (h : ‖I.J z‖ = 1) : ‖z‖ = 1 := by
  obtain ⟨ζ, hζ, u, rfl⟩ := hz
  change ‖transport I.T.π I.T.γ _‖ = 1 at h
  rw [transport_eq I.T.injective I.T.positive hζ, norm_mul, IsOfFinOrder.norm_eq_one hζ,
    one_mul] at h
  have hu := I.T.norm_eq_one u h
  subst hu
  simp [IsOfFinOrder.norm_eq_one hζ]

theorem w_pos (x : Fin l) : 0 < I.L.t x / I.L.t I.x₀ := div_pos (I.L.t_pos x) (I.L.t_pos _)

include I in
/-- The levels of the second purification are an injective function of the
levels of the first (Section 47: `P` is injective). -/
theorem level'_iff (x x' : Fin l) : rowLevel B' x = rowLevel B' x' ↔ rowLevel B x =
    rowLevel B x' := by
  refine ⟨fun h => ?_, I.level'_of_level⟩
  have e := I.rowLevel_mul x x'
  rw [h] at e
  have hl := rowLevel_pos I.T.ne_zero I.hr x'
  have sq : ‖I.J (I.w x)‖ ^ 2 = ‖I.J (I.w x')‖ ^ 2 := mul_left_cancel₀ hl.ne' e
  have hn : ‖I.J (I.w x)‖ = ‖I.J (I.w x')‖ := by
    have := I.norm_J_w_pos x; have := I.norm_J_w_pos x'
    nlinarith [sq_nonneg (‖I.J (I.w x)‖ - ‖I.J (I.w x')‖),
      sq_nonneg (‖I.J (I.w x)‖ + ‖I.J (I.w x')‖)]
  have hq : ‖I.J (I.w x / I.w x')‖ = 1 := by
    show ‖transport I.T.π I.T.γ (I.w x / I.w x')‖ = 1
    rw [transport_div I.T.injective I.T.positive (I.hw x) (I.hw x'), norm_div]
    change ‖I.J (I.w x)‖ / ‖I.J (I.w x')‖ = 1
    rw [hn, div_self (I.norm_J_w_pos x').ne']
  have h1 := I.norm_eq_one_of_J (isPurified_div I.T.π (I.hw x) (I.hw x')) hq
  have hwx : I.w x = I.w x' := by
    have hw' := I.w_ne_zero x'
    rw [norm_div] at h1
    have : ‖I.w x‖ = ‖I.w x'‖ := by
      field_simp at h1; linarith
    unfold w normFactor at this ⊢
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (I.w_pos x), abs_of_pos (I.w_pos x')] at this
    rw [this]
  rw [I.w_eq, I.w_eq] at hwx
  have h2 := congrArg Complex.re hwx
  simp only [Complex.ofReal_re] at h2
  have l0 := rowLevel_pos I.live I.hr I.x₀
  have lx := rowLevel_pos I.live I.hr x
  have lx' := rowLevel_pos I.live I.hr x'
  have h3 := congrArg (· ^ 2) h2
  rw [Real.sq_sqrt (div_pos l0 lx).le, Real.sq_sqrt (div_pos l0 lx').le] at h3
  field_simp at h3
  nlinarith [h3]

/-- The twin phase of the second purification (Section 47: `θ'_x / θ'_{x_i}`
in (3)). -/
theorem rowPhase_eq (x : Fin l) :
    rowPhase B' x = rowPhase B x * (I.ε (rowRep B x) / I.ε x) := by
  set o := rowRep B x
  obtain ⟨μ, hμ, rows⟩ := rowsProportional_rowRep B x
  set y : Fin r := I.y₀
  have hμp : IsPurified I.T.π μ := by
    have e : μ = B x y / B o y := by
      rw [rows y, mul_div_assoc, div_self (I.live o y), mul_one]
    rw [e]
    exact isPurified_div I.T.π (I.T.purified x y) (I.T.purified o y)
  have rows' : ∀ y, B' x y = I.J μ * B' (rowRep B' x) y := by
    intro y
    rw [I.rowRep_eq, ← I.T.entry, ← I.T.entry, rows y,
      transport_mul I.T.injective I.T.positive hμp (I.T.purified o y)]
  have lev' := rowLevel_pos I.T.ne_zero I.hr (rowRep B' x)
  have lev := rowLevel_pos I.live I.hr o
  rw [rowPhase_eq_of_ratio B' x rows' lev', rowPhase_eq_of_ratio B x rows lev]
  -- `|μ| = w_o / w_x`
  have levx : rowLevel B x = Complex.normSq μ * rowLevel B o := by
    unfold rowLevel
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [rows y, map_mul]
  have l0 := rowLevel_pos I.live I.hr I.x₀
  have lx := rowLevel_pos I.live I.hr x
  have hreal : ‖μ‖ = Real.sqrt (rowLevel B I.x₀ / rowLevel B o) /
      Real.sqrt (rowLevel B I.x₀ / rowLevel B x) := by
    have p2 : 0 ≤ Real.sqrt (rowLevel B I.x₀ / rowLevel B o) /
        Real.sqrt (rowLevel B I.x₀ / rowLevel B x) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine (pow_left_inj₀ (norm_nonneg μ) p2 two_ne_zero).mp ?_
    rw [div_pow, Real.sq_sqrt (div_pos l0 lev).le, Real.sq_sqrt (div_pos l0 lx).le,
      ← Complex.normSq_eq_norm_sq]
    have hm : Complex.normSq μ = rowLevel B x / rowLevel B o := by
      rw [levx, mul_div_assoc, div_self lev.ne', mul_one]
    rw [hm]
    field_simp
  have hnorm : ((‖μ‖ : ℝ) : ℂ) = I.w o / I.w x := by
    rw [I.w_eq, I.w_eq, hreal, Complex.ofReal_div]
  obtain ⟨ζ, hζ, u, hu⟩ := hμp
  have hμn : ‖μ‖ = ((I.T.π u : ℚˣ) : ℚ) := by
    rw [hu, norm_mul, IsOfFinOrder.norm_eq_one hζ, one_mul, Complex.norm_ratCast]
    exact abs_of_pos (by exact_mod_cast I.T.positive u)
  have hρ : μ = ζ * ((‖μ‖ : ℝ) : ℂ) := by
    rw [hμn, hu]
    push_cast
    rfl
  have hμ0 : (‖μ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hμ)
  have hJμ : I.J μ = ζ * (I.J (I.w o) / I.J (I.w x)) := by
    show transport I.T.π I.T.γ μ = ζ * (transport I.T.π I.T.γ (I.w o) /
      transport I.T.π I.T.γ (I.w x))
    rw [hρ, transport_mul I.T.injective I.T.positive (isPurified_of_isOfFinOrder I.T.π hζ)
      (isPurified_norm I.T.positive (by rw [hu]; exact ⟨ζ, hζ, u, rfl⟩)),
      transport_isOfFinOrder I.T.injective I.T.positive hζ, hnorm,
      transport_div I.T.injective I.T.positive (I.hw o) (I.hw x)]
  have ha := I.norm_J_w_pos o
  have hb := I.norm_J_w_pos x
  have hJa : I.J (I.w o) ≠ 0 := transport_ne_zero I.T.injective I.T.positive (I.hw o)
  have hJb : I.J (I.w x) ≠ 0 := transport_ne_zero I.T.injective I.T.positive (I.hw x)
  have hnJ : ‖I.J μ‖ = ‖I.J (I.w o)‖ / ‖I.J (I.w x)‖ := by
    rw [hJμ, norm_mul, IsOfFinOrder.norm_eq_one hζ, one_mul, norm_div]
  have hphase : μ * ((‖μ‖⁻¹ : ℝ) : ℂ) = ζ := by
    rw [Complex.ofReal_inv]
    nth_rewrite 1 [hρ]
    field_simp
  rw [hphase, hnJ, hJμ]
  unfold ε
  have ha' : (‖I.J (I.w o)‖ : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (‖I.J (I.w x)‖ : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  field_simp

theorem ε_level {x x' : Fin l} (h : rowLevel B x = rowLevel B x') : I.ε x = I.ε x' := by
  unfold ε
  rw [I.w_level h]

open Classical in
/-- Section 47: the profile of the second purification at the new level of
`z` is `(ε_o/ε_z)^n` times the profile of the first at the level of `z`. -/
theorem rowProfile_eq (x z : Fin l) (n : ℕ) :
    rowProfile B' x n (rowLevel B' z) =
      (I.ε (rowRep B x) / I.ε z) ^ n * rowProfile B x n (rowLevel B z) := by
  unfold rowProfile
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases hp : RowsProportional B x' x
  · by_cases hl : rowLevel B x' = rowLevel B z
    · have hp' : RowsProportional B' x' x := (I.proportional_iff x' x).mpr hp
      have hl' : rowLevel B' x' = rowLevel B' z := (I.level'_iff x' z).mpr hl
      simp only [hp, hl, hp', hl', and_self, ↓reduceIte]
      rw [I.rowPhase_eq, rowRep_eq_of_proportional hp, I.ε_level hl]
      ring
    · have hl' : ¬ rowLevel B' x' = rowLevel B' z := fun h => hl ((I.level'_iff x' z).mp h)
      simp [hl, hl']
  · have hp' : ¬ RowsProportional B' x' x := fun h => hp ((I.proportional_iff x' x).mp h)
    simp [hp, hp']

open Classical in
/-- Away from the levels every profile vanishes. -/
theorem rowProfile_off {A : Fin l → Fin r → ℂ} (x : Fin l) (n : ℕ) {v : ℝ}
    (hv : ∀ z, rowLevel A z ≠ v) : rowProfile A x n v = 0 := by
  unfold rowProfile
  refine Finset.sum_eq_zero fun x' _ => ?_
  simp [hv x']

include I in
theorem rowProfile_zero_iff (x : Fin l) (n : ℕ) :
    rowProfile B' x n = 0 ↔ rowProfile B x n = 0 := by
  constructor
  · intro h
    funext v
    by_cases hv : ∃ z, rowLevel B z = v
    · obtain ⟨z, rfl⟩ := hv
      have e := I.rowProfile_eq x z n
      have hne : (I.ε (rowRep B x) / I.ε z) ^ n ≠ 0 :=
        pow_ne_zero _ (div_ne_zero (I.ε_ne_zero _) (I.ε_ne_zero _))
      have e0 : (I.ε (rowRep B x) / I.ε z) ^ n * rowProfile B x n (rowLevel B z) = 0 := by
        rw [← e, h]
        rfl
      exact (mul_eq_zero.mp e0).resolve_left hne
    · push Not at hv
      exact rowProfile_off x n hv
  · intro h
    funext v
    by_cases hv : ∃ z, rowLevel B' z = v
    · obtain ⟨z, rfl⟩ := hv
      rw [I.rowProfile_eq x z n, h]
      simp
    · push Not at hv
      exact rowProfile_off x n hv

include I in
/-- A residue is active for the second purification exactly when it is for
the first. -/
theorem rowActive_iff (x : Fin l) (n : ℕ) : RowActive B' x n ↔ RowActive B x n :=
  (I.rowProfile_zero_iff x n).not

theorem isTorsionOrZero_mul {ε ω : ℂ} (hε : IsOfFinOrder ε) (hω : IsTorsionOrZero ω) :
    IsTorsionOrZero (ε * ω) := by
  rcases hω with h | ⟨k, hk, hpow⟩
  · left; rw [h, mul_zero]
  · right
    obtain ⟨m, hm, hεm⟩ := isOfFinOrder_iff_pow_eq_one.mp hε
    refine ⟨m * k, Nat.mul_pos hm hk, ?_⟩
    rw [mul_pow, pow_mul, hεm, one_pow, one_mul, mul_comm, pow_mul, hpow, one_pow]

open Classical in
include I in
/-- **The profile law passes to the second purification** (Section 47). -/
theorem row_profile_law' : RowProfileLaw B' := by
  intro n
  by_cases hall : ∀ x, rowProfile B x n = 0
  · left
    intro x
    exact (I.rowProfile_zero_iff x n).mpr (hall x)
  right
  push Not at hall
  obtain ⟨x₁, hx₁⟩ := hall
  rcases I.pass.2.1 n with zero | ⟨c, -, hω⟩
  · exact absurd (zero x₁) hx₁
  choose ω hωt hωe using hω
  let c' : ℝ → ℂ := fun v => if h : ∃ z, rowLevel B' z = v then
    (I.ε (Classical.choose h))⁻¹ ^ n * c (rowLevel B (Classical.choose h)) else 0
  have hc' : ∀ z, c' (rowLevel B' z) = (I.ε z)⁻¹ ^ n * c (rowLevel B z) := by
    intro z
    have h : ∃ z', rowLevel B' z' = rowLevel B' z := ⟨z, rfl⟩
    simp only [c', h, ↓reduceDIte]
    have hl := (I.level'_iff _ z).mp (Classical.choose_spec h)
    rw [hl, I.ε_level hl]
  have formula : ∀ x, rowProfile B' x n = (I.ε (rowRep B x) ^ n * ω x) • c' := by
    intro x
    funext v
    by_cases hv : ∃ z, rowLevel B' z = v
    · obtain ⟨z, rfl⟩ := hv
      rw [I.rowProfile_eq x z n, hωe x, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hc' z, div_pow, inv_pow]
      ring
    · push Not at hv
      rw [rowProfile_off x n hv, Pi.smul_apply, smul_eq_mul]
      simp [c', show ¬ ∃ z, rowLevel B' z = v from fun ⟨z, hz⟩ => hv z hz]
  refine ⟨c', ?_, fun x => ⟨I.ε (rowRep B x) ^ n * ω x,
    isTorsionOrZero_mul ((I.ε_torsion _).pow) (hωt x), formula x⟩⟩
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx₁
  have lvl : ∃ z, rowLevel B z = v₀ := by
    by_contra hno
    push Not at hno
    exact hv₀ (rowProfile_off x₁ n hno)
  obtain ⟨z, rfl⟩ := lvl
  have hcz : c (rowLevel B z) ≠ 0 := by
    intro h0
    apply hv₀
    rw [hωe x₁, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
    rfl
  intro h0
  have := congrFun h0 (rowLevel B' z)
  rw [hc' z] at this
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (I.ε_ne_zero z))) hcz this


end TransportInput

end SymPlGH.Paper.Choices
