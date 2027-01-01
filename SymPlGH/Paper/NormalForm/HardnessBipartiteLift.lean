module

public import SymPlGH.Paper.NormalForm.HardnessBipartitePositive
public import SymPlGH.Paper.NormalForm.HardnessLift
public import SymPlGH.Paper.NormalForm.HardnessSorted

@[expose] public section

attribute [local simp] Function.swap

/-!
# A bipartite normal form with positive rational magnitudes passes the reduction

The sorted counterpart of `HardnessLift`. For a zero-free rectangular table `B`
with a bipartite normal form `F` whose magnitudes are positive rationals, every
entry a root of unity times a positive rational:

* the level of a row is `|ρ_k|²` times one constant, and the level of a column
  is `|ρ'_k|²` times another (`BipartiteNormalForm.rowLevel_eq`, through the
  transposed form for the columns);
* the lift at an admissible power with endpoint factors `l^{-1/2}` on both
  shores (`liftOfB`) has the presentation `(λ / √(C C')) θ_x θ'_y H(a_x, b_y)
  ∏_j κ_j^{[s_j ≠ u_j]}`, which is reduced (`liftPresentationB`);
* the class tests pass on both shores (`BipartiteNormalForm.m1Pass`): the rank
  test holds for every presented table and goes back from the lift, and the
  profile law of each shore comes from the two laws of that side, read through
  the presentation (`rowProfileLaw_of_presentation`).
-/

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate

/-! ### Copies with given multiplicities -/

section CopiesGeneric

variable {X : Type} [Fintype X] {e m t : ℕ} (colour : X ≃ (Fin e → Fin 2) × Fin m × Fin t)
  (P : (Fin e → Fin 2) → Fin m → Fin t → ℂ) {M : ℕ} (E : Fin M → X)

/-- The moment of copies at a label, as a weighted sum over the colours. -/
theorem labelMoment_copies [DecidableEq X] (a : Fin m) (u : Fin e → Bool) (d : ℕ) :
    labelMoment (fun i => (colour (E i)).2.1) (fun i j => decide ((colour (E i)).1 j = 1))
        (fun i => P (colour (E i)).1 (colour (E i)).2.1 (colour (E i)).2.2) a u d =
      ∑ x, if (colour x).1 = (fun j => boolBit (u j)) ∧ (colour x).2.1 = a then
        ((Finset.univ.filter fun i => E i = x).card : ℂ) *
          P (colour x).1 (colour x).2.1 (colour x).2.2 ^ d else 0 := by
  unfold labelMoment
  beta_reduce
  rw [← Finset.sum_fiberwise_of_maps_to (g := E) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have iff : ((colour x).2.1 = a ∧ (fun j => decide ((colour x).1 j = 1)) = u) ↔
      ((colour x).1 = (fun j => boolBit (u j)) ∧ (colour x).2.1 = a) := by
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨funext fun j => (boolBit_decide _).symm, h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2, funext fun j => ?_⟩
      rw [h1]
      exact decide_boolBit _
  refine (Finset.sum_congr (g := fun _ => if (colour x).1 = (fun j => boolBit (u j)) ∧
      (colour x).2.1 = a then P (colour x).1 (colour x).2.1 (colour x).2.2 ^ d else 0)
    rfl fun i hi => ?_).trans ?_
  · rw [(Finset.mem_filter.mp hi).2]
    by_cases h : (colour x).1 = (fun j => boolBit (u j)) ∧ (colour x).2.1 = a
    · rw [ite_eq_left (iff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (iff.mp h')), ite_eq_right h]
  · rw [Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> ring

/-- A weighted power sum over the twins of a class, read on the colours. -/
theorem sum_colours_generic (g : Fin t → ℂ) (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    ∑ k, g k * P s a k ^ d =
      ∑ x, if (colour x).1 = s ∧ (colour x).2.1 = a then
        g (colour x).2.2 * P (colour x).1 (colour x).2.1 (colour x).2.2 ^ d else 0 := by
  classical
  rw [← colour.symm.sum_comp]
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

end CopiesGeneric

namespace BipartiteNormalForm

variable {l r : ℕ} {B : Fin l → Fin r → ℂ} (F : BipartiteNormalForm B)

/-- The entry formula read at the coordinates of a row and a column. -/
theorem entry_apply (x : Fin l) (y : Fin r) :
    B x y = F.scale * gridFactor F.coupling (F.rowColour x).1 (F.colColour y).1 *
      F.hadamard (F.rowColour x).2.1 (F.colColour y).2.1 * F.rowMagnitude (F.rowColour x).2.2 *
      F.colMagnitude (F.colColour y).2.2 *
      F.rowPhase (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2 *
      F.colPhase (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2 := by
  have h := F.entry (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2
    (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h

/-- The constant of the row levels. -/
def rowConst : ℝ :=
  Complex.normSq F.scale * (∏ j, (1 + Complex.normSq (F.coupling j))) * F.order *
    ∑ k, Complex.normSq (F.colMagnitude k)

theorem rowConst_pos : 0 < F.rowConst := by
  unfold rowConst
  have h1 : 0 < Complex.normSq F.scale := Complex.normSq_pos.mpr F.scale_ne_zero
  have h2 : 0 < ∏ j, (1 + Complex.normSq (F.coupling j)) :=
    Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)
  have h3 : (0 : ℝ) < F.order := by exact_mod_cast F.order_pos
  have h4 : 0 < ∑ k, Complex.normSq (F.colMagnitude k) :=
    Finset.sum_pos (fun k _ => Complex.normSq_pos.mpr (F.colMagnitude_reduced.1 k))
      ⟨⟨0, F.colTwins_pos⟩, Finset.mem_univ _⟩
  exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4

/-- **The level of a row** is `|ρ_k|²` times `rowConst`. -/
theorem rowLevel_eq (x : Fin l) :
    rowLevel B x = Complex.normSq (F.rowMagnitude (F.rowColour x).2.2) * F.rowConst := by
  unfold rowLevel
  have hB : ∀ y, Complex.normSq (B x y) = Complex.normSq F.scale *
      Complex.normSq (F.rowMagnitude (F.rowColour x).2.2) *
      (Complex.normSq (gridFactor F.coupling (F.rowColour x).1 (F.colColour y).1) *
        Complex.normSq (F.colMagnitude (F.colColour y).2.2)) := by
    intro y
    rw [F.entry_apply]
    simp only [map_mul, normSq_of_isOfFinOrder (F.hadamard_isRootHadamard.1 _ _),
      normSq_of_isOfFinOrder (F.rowPhase_root _ _ _),
        normSq_of_isOfFinOrder (F.colPhase_root _ _ _)]
    ring
  simp only [hB]
  rw [← Finset.mul_sum, ← F.colColour.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have inner : ∀ s' : Fin F.bits → Fin 2, (∑ a' : Fin F.order, ∑ k' : Fin F.colTwins,
      Complex.normSq (gridFactor F.coupling (F.rowColour x).1 s') *
        Complex.normSq (F.colMagnitude k')) =
      Complex.normSq (gridFactor F.coupling (F.rowColour x).1 s') *
        (F.order * ∑ k', Complex.normSq (F.colMagnitude k')) := by
    intro s'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  simp only [inner]
  rw [← Finset.sum_mul, sum_normSq_gridFactor]
  unfold rowConst
  ring

theorem rowLevel_eq_iff (hpos : ∀ k, ∃ q : ℚ, 0 < q ∧ F.rowMagnitude k = q) (x x' : Fin l) :
    rowLevel B x = rowLevel B x' ↔
      F.rowMagnitude (F.rowColour x).2.2 = F.rowMagnitude (F.rowColour x').2.2 := by
  rw [F.rowLevel_eq, F.rowLevel_eq]
  have hc := F.rowConst_pos
  obtain ⟨q, hq, e⟩ := hpos (F.rowColour x).2.2
  obtain ⟨q', hq', e'⟩ := hpos (F.rowColour x').2.2
  rw [e, e', Complex.normSq_ratCast, Complex.normSq_ratCast]
  constructor
  · intro h
    have h2 : ((q : ℝ)) * q = (q' : ℝ) * q' := mul_right_cancel₀ hc.ne' h
    have : (q : ℝ) = q' := by nlinarith [(by exact_mod_cast hq : (0 : ℝ) < q),
      (by exact_mod_cast hq' : (0 : ℝ) < q')]
    have : q = q' := by exact_mod_cast this
    rw [this]
  · intro h
    have : q = q' := by exact_mod_cast h
    rw [this]

end BipartiteNormalForm


/-! ### The profile law of one shore, through a presentation of the lift -/

section ShoreLaw

variable {l r m' n' : ℕ} {B : Fin l → Fin r → ℂ} {E : Fin m' → Fin l} {E' : Fin n' → Fin r}
  {t : Fin l → ℝ} {w' : Fin r → ℂ} (G : GridPresentation (copyTable B E E' (fun x => (t x : ℂ)) w'))
  {e m tw : ℕ} (colour : Fin l ≃ (Fin e → Fin 2) × Fin m × Fin tw)
  (P : (Fin e → Fin 2) → Fin m → Fin tw → ℂ) (M : Fin tw → ℂ)
  (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (onto : Function.Surjective E)
  (onto' : Function.Surjective E') (ht : ∀ x, 0 < t x) (hw' : ∀ y, w' y ≠ 0)
  (hlab : ∀ i i', (G.leftCore i = G.leftCore i' ∧ G.leftWord i = G.leftWord i') ↔
    ((colour (E i)).1 = (colour (E i')).1 ∧ (colour (E i)).2.1 = (colour (E i')).2.1))
  (hphase : ∀ i, G.leftPhase i = P (colour (E i)).1 (colour (E i)).2.1 (colour (E i)).2.2)
  (hlev : ∀ x x', rowLevel B x = rowLevel B x' ↔ M (colour x).2.2 = M (colour x').2.2)

include hlab onto onto' ht hw' in
theorem rowsProportional_iff_colour_of (x x' : Fin l) :
    RowsProportional B x x' ↔ (colour x).1 = (colour x').1 ∧ (colour x).2.1 = (colour x').2.1 := by
  have hw0 : ∀ x, (t x : ℂ) ≠ 0 := fun x => by exact_mod_cast (ht x).ne'
  have h := labels_iff_proportional G onto' hw0 hw' (Function.surjInv onto x)
    (Function.surjInv onto x')
  simp only [Function.surjInv_eq onto] at h
  rw [← h, hlab]
  simp only [Function.surjInv_eq onto]

include hphase onto onto' ht hr live in
theorem phase_eq_rowPhase_of (x : Fin l) :
    P (colour x).1 (colour x).2.1 (colour x).2.2 =
      rowPhase B x * P (colour (rowRep B x)).1 (colour (rowRep B x)).2.1
        (colour (rowRep B x)).2.2 := by
  have h := twin_labels B E E' _ w' G hr live onto' t ht (fun _ => rfl)
    (i := Function.surjInv onto x) (i' := Function.surjInv onto (rowRep B x))
    (by rw [Function.surjInv_eq onto, Function.surjInv_eq onto])
  have h3 := h.2.2
  rw [hphase, hphase] at h3
  simp only [Function.surjInv_eq onto] at h3
  exact h3

open Classical in
include hlab hphase hlev onto onto' ht hw' hr live in
theorem rowProfile_mul_of (x : Fin l) (n : ℕ) (Lv : ℝ) :
    rowProfile B x n Lv * P (colour (rowRep B x)).1 (colour (rowRep B x)).2.1
        (colour (rowRep B x)).2.2 ^ n =
      if h : ∃ z, rowLevel B z = Lv then
        phaseProfile P M (colour x).1 (colour x).2.1 n (M (colour h.choose).2.2) else 0 := by
  unfold rowProfile
  rw [Finset.sum_mul]
  split_ifs with h
  · unfold phaseProfile
    rw [show (∑ k', if M k' = M (colour h.choose).2.2 then P (colour x).1 (colour x).2.1
      k' ^ n else 0) =
        ∑ k', (if M k' = M (colour h.choose).2.2 then (1 : ℂ) else 0) * P (colour x).1
          (colour x).2.1 k' ^ n
      from Finset.sum_congr rfl fun k' _ => by split_ifs <;> simp]
    rw [sum_colours_generic colour P (fun k' => if M k' = M (colour h.choose).2.2 then 1 else 0)]
    refine Finset.sum_congr rfl fun x' _ => ?_
    have hp := rowsProportional_iff_colour_of G colour onto onto' ht hw' hlab x' x
    have hl : rowLevel B x' = Lv ↔ M (colour x').2.2 = M (colour h.choose).2.2 := by
      have := hlev x' h.choose
      rw [h.choose_spec] at this
      exact this
    by_cases h1 : RowsProportional B x' x ∧ rowLevel B x' = Lv
    · have h2 := hp.mp h1.1
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hl.mp h1.2), one_mul]
      have hph := phase_eq_rowPhase_of G colour P hr live onto onto' ht hphase x'
      rw [rowRep_eq_of_proportional h1.1] at hph
      rw [hph, mul_pow]
    · by_cases h2 : (colour x').1 = (colour x).1 ∧ (colour x').2.1 = (colour x).2.1
      · rw [ite_eq_right h1, ite_eq_left h2, zero_mul]
        have : ¬ M (colour x').2.2 = M (colour h.choose).2.2 := fun h3 =>
          h1 ⟨hp.mpr h2, hl.mpr h3⟩
        rw [ite_eq_right this, zero_mul]
      · rw [ite_eq_right h1, ite_eq_right h2, zero_mul]
  · refine Finset.sum_eq_zero fun x' _ => ?_
    rw [ite_eq_right (fun h1 => h ⟨x', h1.2⟩), zero_mul]

include hlab hphase hlev onto onto' ht hw' hr live in
/-- **The profile law of Theorem 20.2 on one shore**, read through a presentation
of the lift whose labels and phases on that shore are those of one side of a
normal form, with levels determined by the magnitudes. -/
theorem rowProfileLaw_of_presentation (proot : ∀ s a k, IsOfFinOrder (P s a k))
    (plaw : ProfileLaw P M) (slaw : SignLaw P M) : RowProfileLaw B := by
  classical
  intro n
  by_cases hz : ∀ x, rowProfile B x n = 0
  · exact Or.inl hz
  right
  simp only [not_forall] at hz
  obtain ⟨x₀, hx₀⟩ := hz
  obtain ⟨π, hπ⟩ := plaw n
  obtain ⟨b, hb⟩ := slaw n
  let c : ℝ → ℂ := fun Lv =>
    if h : ∃ z, rowLevel B z = Lv then π (M (colour h.choose).2.2) else 0
  let θr : Fin l → ℂ := fun x => P (colour (rowRep B x)).1 (colour (rowRep B x)).2.1
    (colour (rowRep B x)).2.2
  have hθ : ∀ x, θr x ^ n ≠ 0 := fun x => pow_ne_zero _ (ne_zero_of_finOrder (proot _ _ _))
  have key : ∀ x, ∃ ω : ℂ, IsTorsionOrZero ω ∧ rowProfile B x n = ω • c := by
    intro x
    obtain ⟨ε, hε, he⟩ := hπ (colour x).2.1
    refine ⟨(θr x ^ n)⁻¹ * signCharacter b (colour x).1 * ε, ?_, ?_⟩
    · rcases hε with hε | rfl
      · right
        have hs : IsOfFinOrder (signCharacter (K := ℂ) b (colour x).1) := by
          refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, ?_⟩
          unfold signCharacter
          rw [← Finset.prod_pow]
          refine Finset.prod_eq_one fun j _ => ?_
          unfold spin
          split_ifs <;> simp
        have ht' : IsOfFinOrder ((θr x ^ n)⁻¹) := by
          obtain ⟨N, hN, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp ((proot (colour (rowRep B x)).1
            (colour (rowRep B x)).2.1 (colour (rowRep B x)).2.2).pow (n := n))
          exact isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, by rw [inv_pow, hp, inv_one]⟩
        exact isOfFinOrder_iff_pow_eq_one.mp ((ht'.mul hs).mul hε)
      · left
        rw [mul_zero]
    · funext Lv
      have hm := rowProfile_mul_of G colour P M hr live onto onto' ht hw' hlab hphase hlev x n Lv
      rw [Pi.smul_apply, smul_eq_mul]
      have hrw : rowProfile B x n Lv = (θr x ^ n)⁻¹ * (rowProfile B x n Lv * θr x ^ n) := by
        field_simp [hθ x]
      rw [hrw, hm]
      simp only [c]
      split_ifs with h
      · rw [congrFun (hb _ _) _, Pi.smul_apply, smul_eq_mul, he, Pi.smul_apply, smul_eq_mul]
        ring
      · ring
  obtain ⟨ω₀, -, h₀⟩ := key x₀
  refine ⟨c, fun hc => hx₀ ?_, key⟩
  rw [h₀, hc, smul_zero]

end ShoreLaw


/-! ### The lift of a rectangular table with rational levels -/

section LiftB

variable {l r : ℕ} {B : Fin l → Fin r → ℂ} (hl : 0 < l) (hr : 0 < r)
  (sp : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c)

include sp in
theorem specialized_transpose :
    ∀ y x, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ transposeTable B y x = φ * c :=
  fun y x => sp x y

/-- **The lift of a rectangular table with rational levels** at a power `k`:
`(D l_x)^k` copies of the row `x`, `(D' l'_y)^k` copies of the column `y`, and
endpoint factors `l^{-1/2}` on both shores. -/
def liftOfB (k : ℕ) (power : LiftPower B k) : LiftData B where
  m := Fintype.card (Copies hr sp k)
  n := Fintype.card (Copies hl (specialized_transpose sp) k)
  E i := ((Fintype.equivFin (Copies hr sp k)).symm i).1
  E' j := ((Fintype.equivFin (Copies hl (specialized_transpose sp) k)).symm j).1
  onto x := ⟨Fintype.equivFin (Copies hr sp k) ⟨x, ⟨0, pow_pos (natLevel_pos hr sp x) k⟩⟩, by simp⟩
  onto' y := ⟨Fintype.equivFin (Copies hl (specialized_transpose sp) k)
    ⟨y, ⟨0, pow_pos (natLevel_pos hl (specialized_transpose sp) y) k⟩⟩, by simp⟩
  k := k
  power := power
  c := levelDen hr sp
  c' := levelDen hl (specialized_transpose sp)
  c_pos := by exact_mod_cast levelDen_pos hr sp
  c'_pos := by exact_mod_cast levelDen_pos hl (specialized_transpose sp)
  mult x := by
    rw [card_copies hr sp k x, Nat.cast_pow, natLevel_complex hr sp x]
  mult' y := by
    rw [card_copies hl (specialized_transpose sp) k y, Nat.cast_pow,
      natLevel_complex hl (specialized_transpose sp) y]
  t x := (Real.sqrt (rowLevel B x))⁻¹
  t' y := (Real.sqrt (rowLevel (transposeTable B) y))⁻¹
  t_pos x := inv_pos.mpr (Real.sqrt_pos.mpr (rowLevel_pos_of hr sp x))
  t'_pos y := inv_pos.mpr (Real.sqrt_pos.mpr (rowLevel_pos_of hl (specialized_transpose sp) y))
  t_norm x x' := by
    have h1 := rowLevel_pos_of hr sp x
    have h2 := rowLevel_pos_of hr sp x'
    rw [inv_pow, inv_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, inv_mul_cancel₀ h1.ne',
      inv_mul_cancel₀ h2.ne']
  t'_norm y y' := by
    have h1 := rowLevel_pos_of hl (specialized_transpose sp) y
    have h2 := rowLevel_pos_of hl (specialized_transpose sp) y'
    rw [inv_pow, inv_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, inv_mul_cancel₀ h1.ne',
      inv_mul_cancel₀ h2.ne']

theorem card_rows_liftOfB (k : ℕ) (power : LiftPower B k) (x : Fin l) :
    (Finset.univ.filter fun i => (liftOfB hl hr sp k power).E i = x).card = natLevel hr sp x ^ k :=
  card_copies hr sp k x

theorem card_cols_liftOfB (k : ℕ) (power : LiftPower B k) (y : Fin r) :
    (Finset.univ.filter fun j => (liftOfB hl hr sp k power).E' j = y).card =
      natLevel hl (specialized_transpose sp) y ^ k :=
  card_copies hl (specialized_transpose sp) k y

end LiftB

/-! ### Multiplicities as functions of the magnitude -/

section CopiesAt

variable {l r : ℕ} {B : Fin l → Fin r → ℂ} (hr : 0 < r)
  (sp : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c)
  {e m tw : ℕ} (colour : Fin l ≃ (Fin e → Fin 2) × Fin m × Fin tw) (M : Fin tw → ℂ)
  (hlev : ∀ x x', rowLevel B x = rowLevel B x' ↔ M (colour x).2.2 = M (colour x').2.2)

include hlev in
theorem natLevel_eq_of_magnitude_gen {x x' : Fin l} (h : M (colour x).2.2 = M (colour x').2.2) :
    natLevel hr sp x = natLevel hr sp x' := by
  have hl := (hlev x x').mpr h
  rw [rowLevel_ratLevel hr sp, rowLevel_ratLevel hr sp] at hl
  have hl' : ratLevel hr sp x = ratLevel hr sp x' := by exact_mod_cast hl
  have := natLevel_cast hr sp x
  rw [hl', ← natLevel_cast hr sp x'] at this
  exact_mod_cast this

open Classical in
/-- The number of copies, as a function of the magnitude. -/
def copiesAtGen (k : ℕ) (v : ℂ) : ℂ :=
  if h : ∃ x, M (colour x).2.2 = v then (natLevel hr sp h.choose ^ k : ℕ) else 0

include hlev in
theorem copiesAtGen_eq (k : ℕ) (x : Fin l) :
    copiesAtGen hr sp colour M k (M (colour x).2.2) = (natLevel hr sp x ^ k : ℕ) := by
  classical
  have h : ∃ x', M (colour x').2.2 = M (colour x).2.2 := ⟨x, rfl⟩
  unfold copiesAtGen
  rw [dite_eq_left h, natLevel_eq_of_magnitude_gen hr sp colour M hlev h.choose_spec]

include hlev in
/-- The moment of the copies of one shore at a label, through the profiles. -/
theorem labelMoment_shore_eq {Mc : ℕ} (E : Fin Mc → Fin l) (k : ℕ)
    (hcard : ∀ x, (Finset.univ.filter fun i => E i = x).card = natLevel hr sp x ^ k)
    (P : (Fin e → Fin 2) → Fin m → Fin tw → ℂ) (a : Fin m) (u : Fin e → Bool) (d : ℕ) :
    labelMoment (fun i => (colour (E i)).2.1) (fun i j => decide ((colour (E i)).1 j = 1))
        (fun i => P (colour (E i)).1 (colour (E i)).2.1 (colour (E i)).2.2) a u d =
      ∑ v ∈ Finset.univ.image M, copiesAtGen hr sp colour M k v *
        phaseProfile P M (fun j => boolBit (u j)) a d v := by
  rw [labelMoment_copies, ← sum_weight_eq_profile, sum_colours_generic colour P]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hcard x, copiesAtGen_eq hr sp colour M hlev k x]

end CopiesAt


/-! ### The presentation of the lift of a bipartite normal form -/

namespace BipartiteNormalForm

variable {l r : ℕ} {B : Fin l → Fin r → ℂ} (F : BipartiteNormalForm B)
  (hposR : ∀ k, ∃ q : ℚ, 0 < q ∧ F.rowMagnitude k = q)
  (hposC : ∀ k, ∃ q : ℚ, 0 < q ∧ F.colMagnitude k = q)
  (hl : 0 < l) (hr : 0 < r)
  (sp : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c)
  (k : ℕ) (power : LiftPower B k)

/-- The constant of the column levels. -/
abbrev colConst : ℝ := F.transpose.rowConst

theorem colLevel_eq (y : Fin r) :
    rowLevel (transposeTable B) y = Complex.normSq
      (F.colMagnitude (F.colColour y).2.2) * F.colConst :=
  F.transpose.rowLevel_eq y

include hposR in
theorem rowLevel_iff (x x' : Fin l) :
    rowLevel B x = rowLevel B x' ↔
      F.rowMagnitude (F.rowColour x).2.2 = F.rowMagnitude (F.rowColour x').2.2 :=
  F.rowLevel_eq_iff hposR x x'

include hposC in
theorem colLevel_iff (y y' : Fin r) :
    rowLevel (transposeTable B) y = rowLevel (transposeTable B) y' ↔
      F.colMagnitude (F.colColour y).2.2 = F.colMagnitude (F.colColour y').2.2 :=
  F.transpose.rowLevel_eq_iff hposC y y'

include hposR in
theorem rowMagnitude_mul_t (x : Fin l) :
    F.rowMagnitude (F.rowColour x).2.2 * ((liftOfB hl hr sp k power).t x : ℂ) =
      ((Real.sqrt F.rowConst)⁻¹ : ℝ) := by
  obtain ⟨q, hq, e⟩ := hposR (F.rowColour x).2.2
  have hc := F.rowConst_pos
  change F.rowMagnitude (F.rowColour x).2.2 * (((Real.sqrt (rowLevel B x))⁻¹ : ℝ) : ℂ) = _
  rw [F.rowLevel_eq, e, Complex.normSq_ratCast, Real.sqrt_mul (by positivity),
    Real.sqrt_mul_self (by exact_mod_cast hq.le)]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs : Real.sqrt F.rowConst ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  push_cast
  field_simp

include hposC in
theorem colMagnitude_mul_t (y : Fin r) :
    F.colMagnitude (F.colColour y).2.2 * ((liftOfB hl hr sp k power).t' y : ℂ) =
      ((Real.sqrt F.colConst)⁻¹ : ℝ) := by
  obtain ⟨q, hq, e⟩ := hposC (F.colColour y).2.2
  have hc := F.transpose.rowConst_pos
  change F.colMagnitude (F.colColour y).2.2 *
    (((Real.sqrt (rowLevel (transposeTable B) y))⁻¹ : ℝ) : ℂ) = _
  rw [F.colLevel_eq, e, Complex.normSq_ratCast, Real.sqrt_mul (by positivity),
    Real.sqrt_mul_self (by exact_mod_cast hq.le)]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs : Real.sqrt F.colConst ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  push_cast
  field_simp

include hposR hposC in
/-- **The presentation of the lift of a bipartite normal form with positive
magnitudes**: `D(i, j) = (λ / √(C C')) θ_x θ'_y H(a_x, b_y) ∏_j κ_j^{[s_j ≠ u_j]}`. -/
def liftPresentationB : GridPresentation (liftOfB hl hr sp k power).table where
  Core := Fin F.order
  Axis := Fin F.bits
  leftCore i := (F.rowColour ((liftOfB hl hr sp k power).E i)).2.1
  leftWord i j := decide ((F.rowColour ((liftOfB hl hr sp k power).E i)).1 j = 1)
  rightCore j := (F.colColour ((liftOfB hl hr sp k power).E' j)).2.1
  rightWord j u := decide ((F.colColour ((liftOfB hl hr sp k power).E' j)).1 u = 1)
  left_onto a u := by
    obtain ⟨i, hi⟩ := (liftOfB hl hr sp k power).onto
      (F.rowColour.symm (fun j => boolBit (u j), a, ⟨0, F.rowTwins_pos⟩))
    refine ⟨i, by simp [hi], funext fun j => by simp [hi, decide_boolBit]⟩
  right_onto a u := by
    obtain ⟨i, hi⟩ := (liftOfB hl hr sp k power).onto'
      (F.colColour.symm (fun j => boolBit (u j), a, ⟨0, F.colTwins_pos⟩))
    refine ⟨i, by simp [hi], funext fun j => by simp [hi, decide_boolBit]⟩
  scale := F.scale / ((Real.sqrt F.rowConst * Real.sqrt F.colConst : ℝ) : ℂ)
  scale_ne_zero := div_ne_zero F.scale_ne_zero (by
    have := F.rowConst_pos
    have := F.transpose.rowConst_pos
    exact_mod_cast (mul_pos (Real.sqrt_pos.mpr F.rowConst_pos)
      (Real.sqrt_pos.mpr F.transpose.rowConst_pos)).ne')
  leftPhase i := F.rowPhase (F.rowColour ((liftOfB hl hr sp k power).E i)).1
    (F.rowColour ((liftOfB hl hr sp k power).E i)).2.1
      (F.rowColour ((liftOfB hl hr sp k power).E i)).2.2
  rightPhase j := F.colPhase (F.colColour ((liftOfB hl hr sp k power).E' j)).1
    (F.colColour ((liftOfB hl hr sp k power).E' j)).2.1
    (F.colColour ((liftOfB hl hr sp k power).E' j)).2.2
  leftPhase_torsion i := F.rowPhase_root _ _ _
  rightPhase_torsion j := F.colPhase_root _ _ _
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
    show B ((liftOfB hl hr sp k power).E i) ((liftOfB hl hr sp k power).E' j) *
      ((liftOfB hl hr sp k power).t ((liftOfB hl hr sp k power).E i) : ℂ) *
      ((liftOfB hl hr sp k power).t' ((liftOfB hl hr sp k power).E' j) : ℂ) = _
    rw [F.entry_apply, wordFactor_decide]
    have h1 := F.rowMagnitude_mul_t hposR hl hr sp k power ((liftOfB hl hr sp k power).E i)
    have h2 := F.colMagnitude_mul_t hposC hl hr sp k power ((liftOfB hl hr sp k power).E' j)
    generalize (liftOfB hl hr sp k power).E i = x at h1 ⊢
    generalize (liftOfB hl hr sp k power).E' j = y at h2 ⊢
    generalize ((liftOfB hl hr sp k power).t x : ℂ) = tx at h1 ⊢
    generalize ((liftOfB hl hr sp k power).t' y : ℂ) = ty at h2 ⊢
    have key : F.rowMagnitude (F.rowColour x).2.2 * F.colMagnitude (F.colColour y).2.2 * tx * ty =
        ((Real.sqrt F.rowConst * Real.sqrt F.colConst : ℝ) : ℂ)⁻¹ := by
      calc _ = (F.rowMagnitude (F.rowColour x).2.2 * tx) *
        (F.colMagnitude (F.colColour y).2.2 * ty) := by
            ring
        _ = _ := by rw [h1, h2, ← Complex.ofReal_mul, ← mul_inv, Complex.ofReal_inv]
    have hC : ((Real.sqrt F.rowConst * Real.sqrt F.colConst : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (Real.sqrt_pos.mpr F.rowConst_pos)
        (Real.sqrt_pos.mpr F.transpose.rowConst_pos)).ne'
    calc _ = F.scale * gridFactor F.coupling (F.rowColour x).1 (F.colColour y).1 *
          F.hadamard (F.rowColour x).2.1 (F.colColour y).2.1 *
          F.rowPhase (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2 *
          F.colPhase (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2 *
          (F.rowMagnitude (F.rowColour x).2.2 * F.colMagnitude (F.colColour y).2.2 * tx * ty) := by
            ring
      _ = _ := by
        rw [key]
        field_simp
  leftMoment d := by
    obtain ⟨b, hb⟩ := F.rowSignLaw d
    refine ⟨b, fun a u => ?_⟩
    rw [labelMoment_shore_eq hr sp F.rowColour F.rowMagnitude (F.rowLevel_iff hposR) _ k
        (card_rows_liftOfB hl hr sp k power) F.rowPhase a u d,
      labelMoment_shore_eq hr sp F.rowColour F.rowMagnitude (F.rowLevel_iff hposR) _ k
        (card_rows_liftOfB hl hr sp k power) F.rowPhase a (fun _ => false) d,
      wordSign_eq_signCharacter]
    have hz : (fun j : Fin F.bits => boolBit ((fun _ => false) j)) = 0 := funext fun j => rfl
    rw [hz, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [congrFun (hb _ a) v, Pi.smul_apply, smul_eq_mul]
    ring
  rightMoment d := by
    obtain ⟨b, hb⟩ := F.colSignLaw d
    refine ⟨b, fun a u => ?_⟩
    rw [labelMoment_shore_eq hl (specialized_transpose sp) F.colColour F.colMagnitude
        (F.colLevel_iff hposC) _ k (card_cols_liftOfB hl hr sp k power) F.colPhase a u d,
      labelMoment_shore_eq hl (specialized_transpose sp) F.colColour F.colMagnitude
        (F.colLevel_iff hposC) _ k (card_cols_liftOfB hl hr sp k power) F.colPhase a
        (fun _ => false) d,
      wordSign_eq_signCharacter]
    have hz : (fun j : Fin F.bits => boolBit ((fun _ => false) j)) = 0 := funext fun j => rfl
    rw [hz, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [congrFun (hb _ a) v, Pi.smul_apply, smul_eq_mul]
    ring

theorem liftPresentationB_reduced : (F.liftPresentationB hposR hposC hl hr sp k power).Reduced := by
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

theorem decide_word_iff {e : ℕ} (s s' : Fin e → Fin 2) :
    ((fun j => decide (s j = 1)) = fun j => decide (s' j = 1)) ↔ s = s' := by
  constructor
  · intro h
    funext j
    exact (decide_eq_decide_iff _ _).mp (congrFun h j)
  · rintro rfl
    rfl

include hposR hposC hl hr sp k power in
/-- **The class tests pass on both shores** for a zero-free rectangular table
with a bipartite normal form with positive rational magnitudes. -/
theorem m1Pass (live : ∀ x y, B x y ≠ 0) : M1Pass B := by
  set L := liftOfB hl hr sp k power
  set G := F.liftPresentationB hposR hposC hl hr sp k power
  have ht : ∀ x, (L.t x : ℂ) ≠ 0 := fun x => by exact_mod_cast (L.t_pos x).ne'
  have ht' : ∀ y, (L.t' y : ℂ) ≠ 0 := fun y => by exact_mod_cast (L.t'_pos y).ne'
  have rank : RankTest B :=
    rankTest_of_copyTable B L.E L.E' _ _ L.onto L.onto' ht ht' G.rank_test
  have rows : RowProfileLaw B :=
    rowProfileLaw_of_presentation G F.rowColour F.rowPhase F.rowMagnitude hr live L.onto L.onto'
      L.t_pos ht' (fun i i' => by
        change ((F.rowColour (L.E i)).2.1 = (F.rowColour (L.E i')).2.1 ∧
          (fun j => decide ((F.rowColour (L.E i)).1 j = 1)) =
            fun j => decide ((F.rowColour (L.E i')).1 j = 1)) ↔ _
        rw [decide_word_iff]
        exact And.comm)
      (fun _ => rfl) (F.rowLevel_iff hposR) F.rowPhase_root F.rowProfileLaw F.rowSignLaw
  have liveT : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  have cols : RowProfileLaw (transposeTable B) :=
    rowProfileLaw_of_presentation (transposedLiftPresentation G) F.colColour F.colPhase
      F.colMagnitude hl liveT L.onto' L.onto L.t'_pos ht (fun j j' => by
        change ((F.colColour (L.E' j)).2.1 = (F.colColour (L.E' j')).2.1 ∧
          (fun u => decide ((F.colColour (L.E' j)).1 u = 1)) =
            fun u => decide ((F.colColour (L.E' j')).1 u = 1)) ↔ _
        rw [decide_word_iff]
        exact And.comm)
      (fun _ => rfl) (F.colLevel_iff hposC) F.colPhase_root F.colProfileLaw F.colSignLaw
  exact ⟨rank, rows, cols⟩

end BipartiteNormalForm

end SymPlGH.Paper
