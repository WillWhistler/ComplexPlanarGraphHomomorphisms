module

public import SymPlGH.Paper.NormalForm.HardnessPositive
public import SymPlGH.Paper.NormalForm.HardnessOrdinary
public import SymPlGH.Paper.NormalForm.Value
public import SymPlGH.Paper.Choices.RankTest
public import SymPlGH.Paper.Bits

@[expose] public section

attribute [local simp] Function.swap

/-!
# A normal form with positive rational magnitudes passes the reduction

Sections 20 and 40 against a normal form (in the proof of
Theorem 40.1). Let `B` be a zero-free
symmetric table with a normal form `F` whose magnitudes are positive rationals
`r_k`, every entry a root of unity times a positive rational.

* The level of a colour is `r_k²` times one constant (`NormalForm.rowLevel_eq`):
  the roots of unity have modulus one, and the sum over the other end of
  `∏_j |κ_j|^{2[s_j ≠ s'_j]}` is `∏_j (1 + |κ_j|²)` for every `s`.
* The levels are rational; with a common denominator `D` the lift repeats the
  colour `x` exactly `(D l_x)^k` times, at a power `k` admissible for `B`, with
  endpoint factors `l_x^{-1/2}` (`liftOf`).
* The lift is `D(i, j) = (λ / C) θ_x θ_y H(a_x, a_y) ∏_j κ_j^{[s_j(x) ≠ s_j(y)]}`
  on the copies, a reduced ordinary presentation (`liftPresentation`): the
  couplings are not `0, ±1, ±i`, the moment law is the sign law summed with
  the multiplicities, which depend on the magnitude only.
* Hence the rank test (it passes for every presented table and goes back from
  the lift), and the profile law: the twin phase of `x` is `θ_x / θ_o`, so the
  coefficient vector of Theorem 20.2 at the class `(s, a)` is `θ_o^{-n}` times its
  profile, a root of unity or zero times one vector by the two laws.
-/

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate

/-! ### Sums weighted by a function of the magnitude -/

theorem sum_weight_eq_profile {e m t : ℕ} (P : (Fin e → Fin 2) → Fin m → Fin t → ℂ)
    (M : Fin t → ℂ) (G : ℂ → ℂ) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    ∑ k, G (M k) * P s a k ^ d =
      ∑ v ∈ Finset.univ.image M, G v * phaseProfile P M s a d v := by
  classical
  unfold phaseProfile
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (M k)]
  · rw [ite_eq_left rfl]
  · intro v _ hv
    rw [ite_eq_right (fun h => hv h.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_image_of_mem M (Finset.mem_univ k)) h

theorem normSq_of_isOfFinOrder {z : ℂ} (h : IsOfFinOrder z) : Complex.normSq z = 1 := by
  rw [Complex.normSq_eq_norm_sq, IsOfFinOrder.norm_eq_one h, one_pow]

/-- `∑_{s'} |∏_j κ_j^{[s_j ≠ s'_j]}|² = ∏_j (1 + |κ_j|²)` for every `s`. -/
theorem sum_normSq_gridFactor {e : ℕ} (κ : Fin e → ℂ) (s : Fin e → Fin 2) :
    ∑ s', Complex.normSq (gridFactor κ s s') = ∏ j, (1 + Complex.normSq (κ j)) := by
  unfold gridFactor
  simp only [map_prod]
  rw [show (∑ x : Fin e → Fin 2, ∏ i, Complex.normSq (if s i = x i then (1 : ℂ) else κ i)) =
      ∏ i, ∑ b : Fin 2, Complex.normSq (if s i = b then (1 : ℂ) else κ i) from
    (Fintype.prod_sum (fun i b => Complex.normSq (if s i = b then (1 : ℂ) else κ i))).symm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  rcases Fin.exists_fin_two.mp ⟨s j, rfl⟩ with h | h <;> rw [h] <;> simp [add_comm]

namespace NormalForm

variable {q : ℕ} {B : Fin q → Fin q → ℂ} (F : NormalForm B)

/-- The constant `|λ|² ∏_j (1 + |κ_j|²) m ∑_k |ρ_k|²` of the levels. -/
def levelConst : ℝ :=
  Complex.normSq F.scale * (∏ j, (1 + Complex.normSq (F.coupling j))) * F.order *
    ∑ k, Complex.normSq (F.magnitude k)

theorem levelConst_pos : 0 < F.levelConst := by
  unfold levelConst
  have h1 : 0 < Complex.normSq F.scale := Complex.normSq_pos.mpr F.scale_ne_zero
  have h2 : 0 < ∏ j, (1 + Complex.normSq (F.coupling j)) :=
    Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)
  have h3 : (0 : ℝ) < F.order := by exact_mod_cast F.order_pos
  have h4 : 0 < ∑ k, Complex.normSq (F.magnitude k) :=
    Finset.sum_pos (fun k _ => Complex.normSq_pos.mpr (F.magnitude_reduced.1 k))
      ⟨⟨0, F.twins_pos⟩, Finset.mem_univ _⟩
  positivity

/-- **The level of a colour** is `|ρ_k|²` times `levelConst`. -/
theorem rowLevel_eq (x : Fin q) :
    rowLevel B x = Complex.normSq (F.magnitude (F.colour x).2.2) * F.levelConst := by
  unfold rowLevel
  have hB : ∀ y, Complex.normSq (B x y) = Complex.normSq F.scale *
      Complex.normSq (F.magnitude (F.colour x).2.2) *
      (Complex.normSq (gridFactor F.coupling (F.colour x).1 (F.colour y).1) *
        Complex.normSq (F.magnitude (F.colour y).2.2)) := by
    intro y
    rw [F.entry_apply]
    simp only [map_mul, normSq_of_isOfFinOrder (F.hadamard_isRootHadamard.1 _ _),
      normSq_of_isOfFinOrder (F.phase_root _ _ _)]
    ring
  simp only [hB]
  rw [← Finset.mul_sum, ← F.colour.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have inner : ∀ s' : Fin F.bits → Fin 2, (∑ a' : Fin F.order, ∑ k' : Fin F.twins,
      Complex.normSq (gridFactor F.coupling (F.colour x).1 s') * Complex.normSq (F.magnitude k')) =
      Complex.normSq (gridFactor F.coupling (F.colour x).1 s') *
        (F.order * ∑ k', Complex.normSq (F.magnitude k')) := by
    intro s'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  simp only [inner]
  rw [← Finset.sum_mul, sum_normSq_gridFactor]
  unfold levelConst
  ring

theorem rowLevel_eq_iff (hpos : ∀ k, ∃ r : ℚ, 0 < r ∧ F.magnitude k = r) (x x' : Fin q) :
    rowLevel B x = rowLevel B x' ↔ F.magnitude (F.colour x).2.2 =
      F.magnitude (F.colour x').2.2 := by
  rw [F.rowLevel_eq, F.rowLevel_eq]
  have hc := F.levelConst_pos
  obtain ⟨r, hr, e⟩ := hpos (F.colour x).2.2
  obtain ⟨r', hr', e'⟩ := hpos (F.colour x').2.2
  rw [e, e', Complex.normSq_ratCast, Complex.normSq_ratCast]
  constructor
  · intro h
    have h2 : ((r : ℝ)) * r = (r' : ℝ) * r' := mul_right_cancel₀ hc.ne' h
    have : (r : ℝ) = r' := by nlinarith [(by exact_mod_cast hr : (0 : ℝ) < r),
      (by exact_mod_cast hr' : (0 : ℝ) < r')]
    have : r = r' := by exact_mod_cast this
    rw [this]
  · intro h
    have : r = r' := by exact_mod_cast h
    rw [this]

end NormalForm

/-! ### The lift of a table with rational levels -/

section Lift

variable {l r : ℕ} {B : Fin l → Fin r → ℂ}

theorem exists_rat_level (hq : 0 < r)
    (sp : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c) (x : Fin l) :
    ∃ L : ℚ, 0 < L ∧ rowLevel B x = L := by
  choose φ c hφ hc hB using sp
  refine ⟨∑ y, c x y ^ 2, Finset.sum_pos (fun y _ => pow_pos (hc x y) 2)
    ⟨⟨0, hq⟩, Finset.mem_univ _⟩, ?_⟩
  unfold rowLevel
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hB, map_mul, normSq_of_isOfFinOrder (hφ x y), one_mul, Complex.normSq_ratCast]
  ring

/-- The rational level of a colour. -/
def ratLevel (hq : 0 < r) (sp : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c)
    (x : Fin l) : ℚ :=
  (exists_rat_level hq sp x).choose

variable (hq : 0 < r) (sp : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c)

theorem ratLevel_pos (x : Fin l) : 0 < ratLevel hq sp x := (exists_rat_level hq sp x).choose_spec.1

theorem rowLevel_ratLevel (x : Fin l) : rowLevel B x = ratLevel hq sp x :=
  (exists_rat_level hq sp x).choose_spec.2

/-- A common denominator of the levels. -/
def levelDen : ℕ := ∏ x, (ratLevel hq sp x).den

theorem levelDen_pos : 0 < levelDen hq sp :=
  Finset.prod_pos fun x _ => (ratLevel hq sp x).den_pos

/-- The level times the common denominator, a positive integer. -/
def natLevel (x : Fin l) : ℕ :=
  (levelDen hq sp / (ratLevel hq sp x).den) * (ratLevel hq sp x).num.toNat

theorem natLevel_cast (x : Fin l) :
    (natLevel hq sp x : ℚ) = levelDen hq sp * ratLevel hq sp x := by
  set L := ratLevel hq sp x
  have hdvd : L.den ∣ levelDen hq sp := Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
  have hnum : 0 ≤ L.num := (Rat.num_pos.mpr (ratLevel_pos hq sp x)).le
  have hD : ((levelDen hq sp : ℕ) : ℚ) = ((levelDen hq sp / L.den : ℕ) : ℚ) * L.den := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  have hn : ((L.num.toNat : ℕ) : ℚ) = (L.num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
  have hden : (L.den : ℚ) ≠ 0 := by exact_mod_cast L.den_ne_zero
  have hq' : L * L.den = L.num := (eq_div_iff hden).mp (Rat.num_div_den L).symm
  unfold natLevel
  rw [Nat.cast_mul, hn, ← hq', hD]
  ring

theorem natLevel_pos (x : Fin l) : 0 < natLevel hq sp x := by
  have h := natLevel_cast hq sp x
  have hp : (0 : ℚ) < levelDen hq sp * ratLevel hq sp x :=
    mul_pos (by exact_mod_cast levelDen_pos hq sp) (ratLevel_pos hq sp x)
  rw [← h] at hp
  exact_mod_cast hp

/-- The copies of the lift: `(D l_x)^k` copies of the colour `x`. -/
abbrev Copies (k : ℕ) : Type := Σ x : Fin l, Fin (natLevel hq sp x ^ k)


theorem card_copies (k : ℕ) (x : Fin l) :
    (Finset.univ.filter fun i => ((Fintype.equivFin (Copies hq sp k)).symm i).1 = x).card =
      natLevel hq sp x ^ k := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr ((Fintype.equivFin (Copies hq sp k)).symm.subtypeEquiv
    (p := fun i => ((Fintype.equivFin (Copies hq sp k)).symm i).1 = x)
    (q := fun c : Copies hq sp k => c.1 = x) fun i => Iff.rfl),
    Fintype.card_congr (Equiv.sigmaSubtype x), Fintype.card_fin]

theorem natLevel_complex (x : Fin l) :
    ((natLevel hq sp x : ℕ) : ℂ) = (((levelDen hq sp : ℝ) * rowLevel B x : ℝ) : ℂ) := by
  rw [rowLevel_ratLevel hq sp x]
  have : ((natLevel hq sp x : ℕ) : ℝ) = (levelDen hq sp : ℝ) * (ratLevel hq sp x : ℝ) := by
    exact_mod_cast natLevel_cast hq sp x
  rw [← this]
  rfl

include hq sp in
theorem rowLevel_pos_of (x : Fin l) : 0 < rowLevel B x := by
  rw [rowLevel_ratLevel hq sp x]
  exact_mod_cast ratLevel_pos hq sp x

end Lift

section LiftSquare

variable {q : ℕ} {B : Fin q → Fin q → ℂ} (hq : 0 < q)
  (sp : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c)

/-- **The lift of a table with rational levels** at a power `k`. -/
def liftOf (k : ℕ) (power : LiftPower B k) : OrdinaryLiftData B where
  m := Fintype.card (Copies hq sp k)
  E i := ((Fintype.equivFin (Copies hq sp k)).symm i).1
  onto x := ⟨Fintype.equivFin (Copies hq sp k) ⟨x, ⟨0, pow_pos (natLevel_pos hq sp x) k⟩⟩, by simp⟩
  k := k
  power := power
  c := levelDen hq sp
  c_pos := by exact_mod_cast levelDen_pos hq sp
  mult x := by
    rw [card_copies hq sp k x, Nat.cast_pow, natLevel_complex hq sp x]
  t x := (Real.sqrt (rowLevel B x))⁻¹
  t_pos x := inv_pos.mpr (Real.sqrt_pos.mpr (rowLevel_pos_of hq sp x))
  t_norm x x' := by
    have h1 := rowLevel_pos_of hq sp x
    have h2 := rowLevel_pos_of hq sp x'
    rw [inv_pow, inv_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, inv_mul_cancel₀ h1.ne',
      inv_mul_cancel₀ h2.ne']

theorem card_copies_liftOf (k : ℕ) (power : LiftPower B k) (x : Fin q) :
    (Finset.univ.filter fun i => (liftOf hq sp k power).E i = x).card = natLevel hq sp x ^ k :=
  card_copies hq sp k x

end LiftSquare

/-! ### The presentation of the lift -/

theorem wordSign_eq_signCharacter {e : ℕ} (b : Fin e → Bool) (u : Fin e → Bool) :
    wordSign b u = signCharacter b (fun j => boolBit (u j)) := by
  unfold wordSign signCharacter
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases Bool.eq_false_or_eq_true (b j) with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (u j) with hu | hu <;> simp [hb, hu, spin, boolBit]

namespace NormalForm

variable {q : ℕ} {B : Fin q → Fin q → ℂ} (F : NormalForm B)

/-- A weighted power sum over the twins of a class, read on the colours. -/
theorem sum_colours (g : Fin F.twins → ℂ) (s : Fin F.bits → Fin 2) (a : Fin F.order) (d : ℕ) :
    ∑ k, g k * F.phase s a k ^ d =
      ∑ x, if (F.colour x).1 = s ∧ (F.colour x).2.1 = a then
        g (F.colour x).2.2 * F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2
          ^ d else 0 := by
  classical
  rw [← F.colour.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h => absurd h.2 ha
  · simp
  · intro s' _ hs
    exact Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun k _ =>
      ite_eq_right fun h => absurd h.1 hs
  · simp

variable (hpos : ∀ k, ∃ r : ℚ, 0 < r ∧ F.magnitude k = r)
  (hq : 0 < q) (sp : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c)

include hpos in
/-- A magnitude times the endpoint factor of the lift is `C^{-1/2}`. -/
theorem magnitude_mul_t (k : ℕ) (power : LiftPower B k) (x : Fin q) :
    F.magnitude (F.colour x).2.2 * ((liftOf hq sp k power).t x : ℂ) =
      ((Real.sqrt F.levelConst)⁻¹ : ℝ) := by
  obtain ⟨r, hr, e⟩ := hpos (F.colour x).2.2
  have hc := F.levelConst_pos
  change F.magnitude (F.colour x).2.2 * (((Real.sqrt (rowLevel B x))⁻¹ : ℝ) : ℂ) = _
  rw [F.rowLevel_eq, e, Complex.normSq_ratCast, Real.sqrt_mul (by positivity),
    Real.sqrt_mul_self (by exact_mod_cast hr.le)]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : Real.sqrt F.levelConst ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  push_cast
  field_simp

include hpos in
/-- The number of copies of a colour depends on its magnitude only. -/
theorem natLevel_eq_of_magnitude {x x' : Fin q}
    (h : F.magnitude (F.colour x).2.2 = F.magnitude (F.colour x').2.2) :
    natLevel hq sp x = natLevel hq sp x' := by
  have hl := (F.rowLevel_eq_iff hpos x x').mpr h
  rw [rowLevel_ratLevel hq sp, rowLevel_ratLevel hq sp] at hl
  have hl' : ratLevel hq sp x = ratLevel hq sp x' := by exact_mod_cast hl
  have := natLevel_cast hq sp x
  rw [hl', ← natLevel_cast hq sp x'] at this
  exact_mod_cast this

open Classical in
/-- The number of copies, as a function of the magnitude. -/
def copiesAt (k : ℕ) (v : ℂ) : ℂ :=
  if h : ∃ x, F.magnitude (F.colour x).2.2 = v then (natLevel hq sp h.choose ^ k : ℕ) else 0

include hpos in
theorem copiesAt_eq (k : ℕ) (x : Fin q) :
    F.copiesAt hq sp k (F.magnitude (F.colour x).2.2) = (natLevel hq sp x ^ k : ℕ) := by
  classical
  have h : ∃ x', F.magnitude (F.colour x').2.2 = F.magnitude (F.colour x).2.2 := ⟨x, rfl⟩
  unfold copiesAt
  rw [dite_eq_left h, F.natLevel_eq_of_magnitude hpos hq sp h.choose_spec]

/-- The moment of the lift at a label, as a weighted power sum over the twins. -/
theorem labelMoment_lift (k : ℕ) (power : LiftPower B k) (a : Fin F.order) (u : Fin F.bits → Bool)
    (d : ℕ) :
    labelMoment (fun i => (F.colour ((liftOf hq sp k power).E i)).2.1)
        (fun i j => decide ((F.colour ((liftOf hq sp k power).E i)).1 j = 1))
        (fun i => F.phase (F.colour ((liftOf hq sp k power).E i)).1
          (F.colour ((liftOf hq sp k power).E i)).2.1 (F.colour ((liftOf hq sp k power).E i)).2.2)
        a u d =
      ∑ x, if (F.colour x).1 = (fun j => boolBit (u j)) ∧ (F.colour x).2.1 = a then
        ((natLevel hq sp x ^ k : ℕ) : ℂ) *
          F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2 ^ d else 0 := by
  unfold labelMoment
  beta_reduce
  rw [← Finset.sum_fiberwise_of_maps_to (g := (liftOf hq sp k power).E) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have iff : ((F.colour x).2.1 = a ∧ (fun j => decide ((F.colour x).1 j = 1)) = u) ↔
      ((F.colour x).1 = (fun j => boolBit (u j)) ∧ (F.colour x).2.1 = a) := by
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨funext fun j => (boolBit_decide _).symm, h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2, funext fun j => ?_⟩
      rw [h1]
      exact decide_boolBit _
  refine (Finset.sum_congr (g := fun _ => if (F.colour x).1 = (fun j => boolBit (u j)) ∧
      (F.colour x).2.1 = a then F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2 ^ d else 0)
    rfl fun i hi => ?_).trans ?_
  · rw [(Finset.mem_filter.mp hi).2]
    by_cases h : (F.colour x).1 = (fun j => boolBit (u j)) ∧ (F.colour x).2.1 = a
    · rw [ite_eq_left (iff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (iff.mp h')), ite_eq_right h]
  · rw [Finset.sum_const, nsmul_eq_mul, card_copies_liftOf hq sp k power x]
    split_ifs <;> push_cast <;> ring

include hpos in
/-- The lift entries in presentation form, on two colours. -/
theorem table_aux (k : ℕ) (power : LiftPower B k) (x y : Fin q) :
    B x y * ((liftOf hq sp k power).t x : ℂ) * ((liftOf hq sp k power).t y : ℂ) =
      F.scale / (F.levelConst : ℂ) * F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2 *
        F.phase (F.colour y).1 (F.colour y).2.1 (F.colour y).2.2 *
        F.hadamard (F.colour x).2.1 (F.colour y).2.1 *
        gridFactor F.coupling (F.colour x).1 (F.colour y).1 := by
  rw [F.entry_apply]
  have h1 := F.magnitude_mul_t hpos hq sp k power x
  have h2 := F.magnitude_mul_t hpos hq sp k power y
  have hc := F.levelConst_pos
  have hs : Real.sqrt F.levelConst ^ 2 = F.levelConst := Real.sq_sqrt hc.le
  have key : F.magnitude (F.colour x).2.2 * F.magnitude (F.colour y).2.2 *
      ((liftOf hq sp k power).t x : ℂ) * ((liftOf hq sp k power).t y : ℂ) =
        (F.levelConst : ℂ)⁻¹ := by
    calc _ = (F.magnitude (F.colour x).2.2 * ((liftOf hq sp k power).t x : ℂ)) *
          (F.magnitude (F.colour y).2.2 * ((liftOf hq sp k power).t y : ℂ)) := by ring
      _ = _ := by
        rw [h1, h2, ← Complex.ofReal_mul, ← mul_inv, ← pow_two, hs, Complex.ofReal_inv]
  have hC : (F.levelConst : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  calc _ = F.scale * gridFactor F.coupling (F.colour x).1 (F.colour y).1 *
        F.hadamard (F.colour x).2.1 (F.colour y).2.1 *
        F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2 *
        F.phase (F.colour y).1 (F.colour y).2.1 (F.colour y).2.2 *
        (F.magnitude (F.colour x).2.2 * F.magnitude (F.colour y).2.2 *
          ((liftOf hq sp k power).t x : ℂ) * ((liftOf hq sp k power).t y : ℂ)) := by ring
    _ = _ := by
      rw [key]
      field_simp

include hpos in
/-- **The presentation of the lift of a normal form with positive magnitudes**:
`D(i, j) = (λ / C) θ_x θ_y H(a_x, a_y) ∏_j κ_j^{[s_j(x) ≠ s_j(y)]}` for copies `i`
of `x` and `j` of `y`. -/
def liftPresentation (k : ℕ) (power : LiftPower B k) :
    GridPresentation (liftOf hq sp k power).table where
  Core := Fin F.order
  Axis := Fin F.bits
  leftCore i := (F.colour ((liftOf hq sp k power).E i)).2.1
  leftWord i j := decide ((F.colour ((liftOf hq sp k power).E i)).1 j = 1)
  rightCore i := (F.colour ((liftOf hq sp k power).E i)).2.1
  rightWord i j := decide ((F.colour ((liftOf hq sp k power).E i)).1 j = 1)
  left_onto a u := by
    obtain ⟨i, hi⟩ := (liftOf hq sp k power).onto
      (F.colour.symm (fun j => boolBit (u j), a, ⟨0, F.twins_pos⟩))
    refine ⟨i, ?_, funext fun j => ?_⟩
    · show (F.colour ((liftOf hq sp k power).E i)).2.1 = a
      rw [hi, Equiv.apply_symm_apply]
    · show decide ((F.colour ((liftOf hq sp k power).E i)).1 j = 1) = u j
      rw [hi, Equiv.apply_symm_apply]
      exact decide_boolBit (u j)
  right_onto a u := by
    obtain ⟨i, hi⟩ := (liftOf hq sp k power).onto
      (F.colour.symm (fun j => boolBit (u j), a, ⟨0, F.twins_pos⟩))
    refine ⟨i, ?_, funext fun j => ?_⟩
    · show (F.colour ((liftOf hq sp k power).E i)).2.1 = a
      rw [hi, Equiv.apply_symm_apply]
    · show decide ((F.colour ((liftOf hq sp k power).E i)).1 j = 1) = u j
      rw [hi, Equiv.apply_symm_apply]
      exact decide_boolBit (u j)
  scale := F.scale / (F.levelConst : ℂ)
  scale_ne_zero := div_ne_zero F.scale_ne_zero (by exact_mod_cast F.levelConst_pos.ne')
  leftPhase i := F.phase (F.colour ((liftOf hq sp k power).E i)).1
    (F.colour ((liftOf hq sp k power).E i)).2.1 (F.colour ((liftOf hq sp k power).E i)).2.2
  rightPhase i := F.phase (F.colour ((liftOf hq sp k power).E i)).1
    (F.colour ((liftOf hq sp k power).E i)).2.1 (F.colour ((liftOf hq sp k power).E i)).2.2
  leftPhase_torsion i := F.phase_root _ _ _
  rightPhase_torsion i := F.phase_root _ _ _
  core := F.hadamard
  core_torsion := F.hadamard_isRootHadamard.1
  hadamard := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.card_fin]
    have h := F.hadamard_isRootHadamard.2 a b
    simp only [← star_eq_inv_of_isOfFinOrder (F.hadamard_isRootHadamard.1 _ _)] at h
    rw [h]
    split_ifs <;> simp
  axis := F.coupling
  axis_ne_zero := F.coupling_ne_zero
  axis_ne_one j h := F.coupling_pow_four_ne_one j (by rw [h]; norm_num)
  axis_ne_neg_one j h := F.coupling_pow_four_ne_one j (by rw [h]; norm_num)
  entry i j := by
    show B ((liftOf hq sp k power).E i) ((liftOf hq sp k power).E j) *
      ((liftOf hq sp k power).t ((liftOf hq sp k power).E i) : ℂ) *
      ((liftOf hq sp k power).t ((liftOf hq sp k power).E j) : ℂ) = _
    rw [F.table_aux hpos hq sp k power, wordFactor_decide]
  leftMoment d := by
    obtain ⟨b, hb⟩ := F.signLaw d
    refine ⟨b, fun a u => ?_⟩
    rw [F.labelMoment_lift hq sp k power, F.labelMoment_lift hq sp k power]
    have conv : ∀ s, (∑ x, if (F.colour x).1 = s ∧ (F.colour x).2.1 = a then
        ((natLevel hq sp x ^ k : ℕ) : ℂ) *
          F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2 ^ d else 0) =
        ∑ v ∈ Finset.univ.image F.magnitude, F.copiesAt hq sp k v * phaseProfile F.phase
          F.magnitude s a d v := by
      intro s
      rw [← sum_weight_eq_profile, F.sum_colours]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [F.copiesAt_eq hpos hq sp k x]
    rw [conv, conv, wordSign_eq_signCharacter]
    have hz : (fun j : Fin F.bits => boolBit ((fun _ => false) j)) = 0 := funext fun j => rfl
    rw [hz, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [congrFun (hb _ a) v, Pi.smul_apply, smul_eq_mul]
    ring
  rightMoment d := by
    obtain ⟨b, hb⟩ := F.signLaw d
    refine ⟨b, fun a u => ?_⟩
    rw [F.labelMoment_lift hq sp k power, F.labelMoment_lift hq sp k power]
    have conv : ∀ s, (∑ x, if (F.colour x).1 = s ∧ (F.colour x).2.1 = a then
        ((natLevel hq sp x ^ k : ℕ) : ℂ) *
          F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2 ^ d else 0) =
        ∑ v ∈ Finset.univ.image F.magnitude, F.copiesAt hq sp k v * phaseProfile F.phase
          F.magnitude s a d v := by
      intro s
      rw [← sum_weight_eq_profile, F.sum_colours]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [F.copiesAt_eq hpos hq sp k x]
    rw [conv, conv, wordSign_eq_signCharacter]
    have hz : (fun j : Fin F.bits => boolBit ((fun _ => false) j)) = 0 := funext fun j => rfl
    rw [hz, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [congrFun (hb _ a) v, Pi.smul_apply, smul_eq_mul]
    ring

theorem liftPresentation_isOrdinary (k : ℕ) (power : LiftPower B k) :
    (F.liftPresentation hpos hq sp k power).IsOrdinary := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  ext a b
  exact F.hadamard_symm b a

theorem liftPresentation_reduced (k : ℕ) (power : LiftPower B k) :
    (F.liftPresentation hpos hq sp k power).Reduced := by
  intro j
  constructor
  · intro h
    apply F.coupling_pow_four_ne_one j
    change F.coupling j = Complex.I at h
    rw [h, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  · intro h
    apply F.coupling_pow_four_ne_one j
    change F.coupling j = -Complex.I at h
    rw [h, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]
    norm_num

/-! ### The class tests -/

section Tests

variable (k : ℕ) (power : LiftPower B k) (live : ∀ x y, B x y ≠ 0)

/-- One copy of each colour in the lift. -/
def liftCopy (x : Fin q) : Fin (liftOf hq sp k power).m :=
  Function.surjInv (liftOf hq sp k power).onto x

theorem E_liftCopy (x : Fin q) : (liftOf hq sp k power).E (liftCopy hq sp k power x) = x :=
  Function.surjInv_eq _ x

theorem t_ne_zero (x : Fin q) : ((liftOf hq sp k power).t x : ℂ) ≠ 0 := by
  exact_mod_cast ((liftOf hq sp k power).t_pos x).ne'

include hpos hq sp k power in
/-- Rows of `B` are proportional exactly when they have the same bit vector and index. -/
theorem rowsProportional_iff_colour_of_lift (x x' : Fin q) :
    RowsProportional B x x' ↔ (F.colour x).1 = (F.colour x').1 ∧ (F.colour x).2.1 =
      (F.colour x').2.1 := by
  set L := liftOf hq sp k power
  set c := liftCopy hq sp k power
  have h : ((F.colour (L.E (c x))).2.1 = (F.colour (L.E (c x'))).2.1 ∧
      (fun j => decide ((F.colour (L.E (c x))).1 j = 1)) =
        fun j => decide ((F.colour (L.E (c x'))).1 j = 1)) ↔
      RowsProportional B (L.E (c x)) (L.E (c x')) :=
    labels_iff_proportional (F.liftPresentation hpos hq sp k power) L.onto
      (t_ne_zero hq sp k power) (t_ne_zero hq sp k power) (c x) (c x')
  simp only [L, c, E_liftCopy] at h
  rw [← h]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨funext fun j => (decide_eq_decide_iff _ _).mp (congrFun h2 j), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rw [h1]⟩

include hpos hq sp k power live in
/-- The twin phase of a row is the ratio of its phase to the phase of its
representative. -/
theorem rowPhase_eq_phase (hr : 0 < q) (x : Fin q) :
    F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2 =
      rowPhase B x * F.phase (F.colour (rowRep B x)).1 (F.colour (rowRep B x)).2.1
        (F.colour (rowRep B x)).2.2 := by
  have h := twin_labels B (liftOf hq sp k power).E (liftOf hq sp k power).E _ _
    (F.liftPresentation hpos hq sp k power) hr live (liftOf hq sp k power).onto
    (liftOf hq sp k power).t (liftOf hq sp k power).t_pos (fun _ => rfl)
    (i := liftCopy hq sp k power x) (i' := liftCopy hq sp k power (rowRep B x))
    (by rw [E_liftCopy, E_liftCopy])
  set L := liftOf hq sp k power
  set c := liftCopy hq sp k power
  have h3 : F.phase (F.colour (L.E (c x))).1 (F.colour (L.E (c x))).2.1 (F.colour (L.E (c x))).2.2 =
      rowPhase B (L.E (c x)) * F.phase (F.colour (L.E (c (rowRep B x)))).1
        (F.colour (L.E (c (rowRep B x)))).2.1 (F.colour (L.E (c (rowRep B x)))).2.2 := h.2.2
  simp only [L, c, E_liftCopy] at h3
  exact h3

end Tests

section Profile

variable (k : ℕ) (power : LiftPower B k) (live : ∀ x y, B x y ≠ 0)

/-- The phase of a colour, written on the colour. -/
def colPhase (x : Fin q) : ℂ := F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2

open Classical in
include hpos hq sp k power live in
/-- The coefficient vector of Theorem 20.2 at the class of `x`, times `θ_o^n`, is
the profile of the class at the magnitude of the level. -/
theorem rowProfile_mul (x : Fin q) (n : ℕ) (Lv : ℝ) :
    rowProfile B x n Lv * F.colPhase (rowRep B x) ^ n =
      if h : ∃ z, rowLevel B z = Lv then
        phaseProfile F.phase F.magnitude (F.colour x).1 (F.colour x).2.1 n
          (F.magnitude (F.colour h.choose).2.2) else 0 := by
  unfold rowProfile
  rw [Finset.sum_mul]
  split_ifs with h
  · unfold phaseProfile
    rw [show (∑ k', if F.magnitude k' = F.magnitude (F.colour h.choose).2.2 then
        F.phase (F.colour x).1 (F.colour x).2.1 k' ^ n else 0) =
        ∑ k', (if F.magnitude k' = F.magnitude (F.colour h.choose).2.2 then (1 : ℂ) else 0) *
          F.phase (F.colour x).1 (F.colour x).2.1 k' ^ n from
      Finset.sum_congr rfl fun k' _ => by split_ifs <;> simp]
    rw [F.sum_colours (fun k' => if F.magnitude k' =
      F.magnitude (F.colour h.choose).2.2 then 1 else 0)]
    refine Finset.sum_congr rfl fun x' _ => ?_
    have hp := (F.rowsProportional_iff_colour_of_lift hpos hq sp k power x' x)
    have hl : rowLevel B x' = Lv ↔ F.magnitude (F.colour x').2.2 =
      F.magnitude (F.colour h.choose).2.2 := by
      have := F.rowLevel_eq_iff hpos x' h.choose
      rw [h.choose_spec] at this
      exact this
    by_cases h1 : RowsProportional B x' x ∧ rowLevel B x' = Lv
    · have h2 := hp.mp h1.1
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hl.mp h1.2), one_mul]
      have hph := F.rowPhase_eq_phase hpos hq sp k power live (Fin.pos x) x'
      rw [rowRep_eq_of_proportional h1.1] at hph
      unfold colPhase
      rw [hph, mul_pow]
    · by_cases h2 : (F.colour x').1 = (F.colour x).1 ∧ (F.colour x').2.1 = (F.colour x).2.1
      · rw [ite_eq_right h1, ite_eq_left h2, zero_mul]
        have : ¬ F.magnitude (F.colour x').2.2 = F.magnitude (F.colour h.choose).2.2 := fun h3 =>
          h1 ⟨hp.mpr h2, hl.mpr h3⟩
        rw [ite_eq_right this, zero_mul]
      · rw [ite_eq_right h1, ite_eq_right h2, zero_mul]
  · refine Finset.sum_eq_zero fun x' _ => ?_
    rw [ite_eq_right (fun h1 => h ⟨x', h1.2⟩), zero_mul]

theorem colPhase_torsion (x : Fin q) : IsOfFinOrder (F.colPhase x) := F.phase_root _ _ _

include hpos hq sp k power live in
/-- **The profile law of Theorem 20.2** for a table with a normal form with
positive magnitudes. -/
theorem rowProfileLaw : RowProfileLaw B := by
  classical
  intro n
  by_cases hz : ∀ x, rowProfile B x n = 0
  · exact Or.inl hz
  right
  simp only [not_forall] at hz
  obtain ⟨x₀, hx₀⟩ := hz
  obtain ⟨π, hπ⟩ := F.profileLaw n
  obtain ⟨b, hb⟩ := F.signLaw n
  let c : ℝ → ℂ := fun Lv =>
    if h : ∃ z, rowLevel B z = Lv then π (F.magnitude (F.colour h.choose).2.2) else 0
  have hθ : ∀ x, F.colPhase (rowRep B x) ^ n ≠ 0 := fun x =>
    pow_ne_zero _ (ne_zero_of_finOrder (F.colPhase_torsion _))
  have key : ∀ x, ∃ ω : ℂ, IsTorsionOrZero ω ∧ rowProfile B x n = ω • c := by
    intro x
    obtain ⟨ε, hε, he⟩ := hπ (F.colour x).2.1
    refine ⟨(F.colPhase (rowRep B x) ^ n)⁻¹ * signCharacter b (F.colour x).1 * ε, ?_, ?_⟩
    · rcases hε with hε | rfl
      · right
        have hs : IsOfFinOrder (signCharacter (K := ℂ) b (F.colour x).1) := by
          refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, ?_⟩
          unfold signCharacter
          rw [← Finset.prod_pow]
          refine Finset.prod_eq_one fun j _ => ?_
          unfold spin
          split_ifs <;> simp
        have ht : IsOfFinOrder ((F.colPhase (rowRep B x) ^ n)⁻¹) := by
          obtain ⟨N, hN, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp
            ((F.colPhase_torsion (rowRep B x)).pow (n := n))
          exact isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, by rw [inv_pow, hp, inv_one]⟩
        exact isOfFinOrder_iff_pow_eq_one.mp ((ht.mul hs).mul hε)
      · left
        rw [mul_zero]
    · funext Lv
      have hm := F.rowProfile_mul hpos hq sp k power live x n Lv
      rw [Pi.smul_apply, smul_eq_mul]
      have hr : rowProfile B x n Lv = (F.colPhase (rowRep B x) ^ n)⁻¹ *
          (rowProfile B x n Lv * F.colPhase (rowRep B x) ^ n) := by
        field_simp [hθ x]
      rw [hr, hm]
      simp only [c]
      split_ifs with h
      · rw [congrFun (hb _ _) _, Pi.smul_apply, smul_eq_mul, he, Pi.smul_apply, smul_eq_mul]
        ring
      · ring
  obtain ⟨ω₀, -, h₀⟩ := key x₀
  refine ⟨c, fun hc => hx₀ ?_, key⟩
  rw [h₀, hc, smul_zero]

include hpos hq sp k power live in
/-- **The class tests pass** (Theorem 20.2) for a zero-free symmetric table with a
normal form with positive rational magnitudes. -/
theorem m1Pass (symm : ∀ x y, B x y = B y x) : M1Pass B := by
  have rank : RankTest B :=
    rankTest_of_copyTable B (liftOf hq sp k power).E (liftOf hq sp k power).E _ _
      (liftOf hq sp k power).onto (liftOf hq sp k power).onto (t_ne_zero hq sp k power)
      (t_ne_zero hq sp k power) (F.liftPresentation hpos hq sp k power).rank_test
  have law := F.rowProfileLaw hpos hq sp k power live
  have ht : transposeTable B = B := funext fun y => funext fun x => symm x y
  refine ⟨rank, law, ?_⟩
  rw [ht]
  exact law

end Profile

end NormalForm

end SymPlGH.Paper
