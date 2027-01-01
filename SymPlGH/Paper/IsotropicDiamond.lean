module

public import SymPlGH.Paper.SignGaugeChoice
public import SymPlGH.Hardness.Ordinary.MomentNetworks
public import SymPlGH.Hardness.Ordinary.Chart.Grading
public import SymPlGH.Hardness.Ordinary.OrdinaryNecessityClosed

/-!
# The diamond of the isotropic pump in the coordinates of a separated chart

Let `C` be a separated chart of an extremal pump `X`: coordinates
`(g, p, s, k)` of the indices (outer label, residual label, bit vector,
hidden label) in which the pump is `⊕_g I ⊗ (Ising product in the bits) ⊗ J`.
The isotropic pump `N^{(z)}` (`isoPump`) is the pump with every coupling
replaced by `z`, divided by `h`:
`N^{(z)}(a, a') = h⁻¹ [g = g', p = p'] z^{|s + s'|}`.

* `realOppositeDiamond_isoPump`: for every real `z` and all indices
  `a = (g, p, s, k)`, `a' = (g', p', s', k')`, the diamond of `N^{(z)}` is
  `[g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`, with `m` the order.
  The proof computes the diamond from the separated form of the Hadamard
  factor: the sums over the hidden labels give `h [g = g']` twice by the
  orthogonality of the columns of the character tables, every other factor
  of absolute value one cancels against its conjugate, and the signs leave
  the Walsh sum `Σ_t z^{|t|} (−1)^{t · w}`, which is `(1+z)^{e−|w|}(1−z)^{|w|}`.
* `realOppositeDiamond_isoPump_ising`: for `z > −1`, on each outer part the
  diamond is `m (1 + z)^e` times the Ising product in the bit vectors all of
  whose couplings are `(1 − z)/(1 + z)`; `realOppositeDiamond_isoPump_hamming`:
  it depends on the two bit vectors only through the number of bits in which
  they differ.
* `isotropicDiamond`: the statement with its hypotheses. At a sheet that is
  not hard, with unit diagonal and order `m ≥ 2`, every extremal pump has a
  separated chart, and for infinitely many `z` between `0` and `1` (indeed
  for all of them) the display holds in its coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IsotropicDiamond

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Paper.SignGauge
open scoped BigOperators ComplexConjugate

/-! ### A Walsh sum on the cube -/

section Cube

variable {e : ℕ}

theorem hamming_comp_perm (w : Cube e) (π : Equiv.Perm (Fin e)) :
    hamming (fun c => w (π c)) = hamming w := by
  unfold hamming
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp π (fun c => if w c ≠ 0 then 1 else 0)

theorem permPairing_add_right (π : Equiv.Perm (Fin e)) (x y y' : Cube e) :
    permPairing π x (y + y') = permPairing π x y + permPairing π x y' := by
  simp only [permPairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem sgn_permPairing_eq_walsh (π : Equiv.Perm (Fin e)) (t w : Cube e) :
    sgn (permPairing π t w) = walsh t (fun c => w (π c)) := by
  rw [sgn_eq_bitSign]
  rfl

/-- `Σ_t z^{|t|} (−1)^{t · w} = (1 + z)^{e − |w|} (1 − z)^{|w|}`. -/
theorem sum_pow_mul_walsh (z : ℂ) (w : Cube e) :
    ∑ t, z ^ hamming t * walsh t w = lam e (hamming w) z := by
  have hk : ∀ t : Cube e, z ^ hamming t =
      ((2 : ℂ) ^ e)⁻¹ * ∑ v, lam e (hamming v) z * walsh v t := by
    intro t
    have h := kernel_walsh z t 0
    rw [add_zero] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    have : walsh v 0 = 1 := by simp [walsh, bitSign_zero]
    rw [this, mul_one]
  have hinner : ∀ v : Cube e, ∑ t, walsh v t * walsh t w = if v = w then (2 : ℂ) ^ e else 0 := by
    intro v
    rw [show ∑ t, walsh v t * walsh t w = ∑ t, walsh (v + w) t from
      Finset.sum_congr rfl fun t _ => by rw [walsh_comm t w, walsh_add_left], sum_walsh]
    by_cases h : v = w
    · subst h; simp [cube_add_self]
    · rw [ite_eq_right h, ite_eq_right (mt (cube_add_eq_zero_iff v w).mp h)]
  calc ∑ t, z ^ hamming t * walsh t w
      = ∑ t, ∑ v, ((2 : ℂ) ^ e)⁻¹ * lam e (hamming v) z * (walsh v t * walsh t w) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hk, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
    _ = ∑ v, ((2 : ℂ) ^ e)⁻¹ * lam e (hamming v) z * ∑ t, walsh v t * walsh t w := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    _ = lam e (hamming w) z := by
        simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        field_simp [two_pow_ne_zero]

/-- The double Walsh sum of the isotropic kernel against the signs of a
coordinate permutation. -/
theorem sum_sum_kernel_sgn (π : Equiv.Perm (Fin e)) (w : Cube e) (z : ℂ) :
    ∑ y, ∑ y', z ^ hamming (y + y') * sgn (permPairing π (y + y') w) =
      (2 : ℂ) ^ e * lam e (hamming w) z := by
  have h1 : ∀ y : Cube e, ∑ y', z ^ hamming (y + y') * sgn (permPairing π (y + y') w) =
      ∑ t, z ^ hamming t * sgn (permPairing π t w) := fun y =>
    Equiv.sum_comp (Equiv.addLeft y) (fun t => z ^ hamming t * sgn (permPairing π t w))
  rw [Finset.sum_congr rfl fun y _ => h1 y]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sgn_permPairing_eq_walsh,
    sum_pow_mul_walsh, hamming_comp_perm]
  congr 1
  simp [Cube, ZMod.card]

end Cube

/-! ### The isotropic pump of a chart -/

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The isotropic pump** `N^{(z)}` in the coordinates of the chart: the
pump with every coupling replaced by `z`, divided by `h`. -/
def isoPump (z : ℝ) : Matrix (Fin L.order) (Fin L.order) ℝ := fun u v =>
  if (C.label u).1 = (C.label v).1 ∧ (C.label u).2.1 = (C.label v).2.1 then
    (C.h : ℝ)⁻¹ * z ^ hamming ((C.label u).2.2.1 + (C.label v).2.2.1) else 0

theorem isoPump_colour (z : ℝ) (l : Fin C.h) (r : Fin C.s) (y : Cube C.e) (c : Fin C.h)
    (l' : Fin C.h) (r' : Fin C.s) (y' : Cube C.e) (c' : Fin C.h) :
    isoPump C z (colour C l r y c) (colour C l' r' y' c') =
      if l = l' ∧ r = r' then (C.h : ℝ)⁻¹ * z ^ hamming (y + y') else 0 := by
  simp only [isoPump, label_colour]

theorem gauge_isSignVector : IsSignVector C.gauge := C.gauge_sign

/-- The gauged core as a matrix. -/
def gcoreM : Matrix (Fin L.order) (Fin L.order) ℂ := fun a b => gcore C a b

theorem gcoreM_eq : signGaugeMatrix C.gauge L.core = gcoreM C := rfl

/-- One term of the diamond. -/
def term (u v a b : Fin L.order) : ℂ :=
  gcore C a u * star (gcore C b u) * star (gcore C a v * star (gcore C b v))

/-- The factors of a term other than the hidden characters at the inner
indices. -/
def rest (l : Fin C.h) (r : Fin C.s) (y y' : Cube C.e) (g : Fin C.h) (p : Fin C.s) (s : Cube C.e)
    (k : Fin C.h) (g' : Fin C.h) (p' : Fin C.s) (s' : Cube C.e) (k' : Fin C.h) : ℂ :=
  C.A l g r p * conj (C.A l g r p) * conj (C.A l g' r p') * C.A l g' r p' *
    (C.α l g y * conj (C.α l g y') * conj (C.α l g' y) * C.α l g' y') *
    (C.α g l s * conj (C.α g l s) * conj (C.α g' l s') * C.α g' l s') *
    (sgn (permPairing (C.perm l g) y s) * sgn (permPairing (C.perm l g) y' s) *
      sgn (permPairing (C.perm l g') y s') * sgn (permPairing (C.perm l g') y' s')) *
    (C.U g k l * conj (C.U g k l) * conj (C.U g' k' l) * C.U g' k' l)

theorem term_colour (l : Fin C.h) (r : Fin C.s) (y : Cube C.e) (c : Fin C.h) (y' : Cube C.e)
    (c' : Fin C.h) (g : Fin C.h) (p : Fin C.s) (s : Cube C.e) (k : Fin C.h) (g' : Fin C.h)
    (p' : Fin C.s) (s' : Cube C.e) (k' : Fin C.h) :
    term C (colour C g p s k) (colour C g' p' s' k') (colour C l r y c) (colour C l r y' c') =
      (C.U l c g * conj (C.U l c g')) * (conj (C.U l c' g) * C.U l c' g') *
        rest C l r y y' g p s k g' p' s' k' := by
  simp only [term, rest, gcore_colour, Complex.star_def, map_mul, conj_sgn, Complex.conj_conj]
  ring

theorem rest_same (l : Fin C.h) (r : Fin C.s) (y y' : Cube C.e) (g : Fin C.h) (p : Fin C.s)
    (s : Cube C.e) (k : Fin C.h) (p' : Fin C.s) (s' : Cube C.e) (k' : Fin C.h) :
    rest C l r y y' g p s k g p' s' k' = sgn (permPairing (C.perm l g) (y + y') (s + s')) := by
  have e : rest C l r y y' g p s k g p' s' k' =
      (conj (C.A l g r p) * C.A l g r p) * (conj (C.A l g r p') * C.A l g r p') *
        (conj (C.α l g y) * C.α l g y) * (conj (C.α l g y') * C.α l g y') *
        (conj (C.α g l s) * C.α g l s) * (conj (C.α g l s') * C.α g l s') *
        (conj (C.U g k l) * C.U g k l) * (conj (C.U g k' l) * C.U g k' l) *
        (sgn (permPairing (C.perm l g) y s) * sgn (permPairing (C.perm l g) y' s) *
          sgn (permPairing (C.perm l g) y s') * sgn (permPairing (C.perm l g) y' s')) := by
    unfold rest; ring
  rw [e, a_normSq, a_normSq, α_normSq, α_normSq, α_normSq, α_normSq, U_normSq, U_normSq,
    ← sgn_add, ← sgn_add, ← sgn_add]
  simp only [one_mul]
  congr 1
  rw [permPairing_add_left, permPairing_add_right, permPairing_add_right]
  ring

/-- The diamond of `N^{(z)}` as a sum over the components. -/
theorem diamond_sum (z : ℝ) (u v : Fin L.order) :
    oppositeDiamond (gcoreM C) (isoPump C z) u v =
      ∑ l, ∑ r, ∑ y, ∑ y', ∑ c, ∑ c', ((C.h : ℂ)⁻¹ * (z : ℂ) ^ hamming (y + y')) *
        term C u v (colour C l r y c) (colour C l r y' c') := by
  rw [oppositeDiamond_apply, sum_label C]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_label C]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [isoPump_colour, ite_eq_left ⟨rfl, rfl⟩]
      simp only [term, gcoreM]
      push_cast
      ring
    · intro r' _ hr
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun c' _ => ?_
      rw [isoPump_colour, ite_eq_right (fun h => hr h.2.symm)]
      simp
    · simp
  · intro l' _ hl
    refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun y' _ =>
      Finset.sum_eq_zero fun c' _ => ?_
    rw [isoPump_colour, ite_eq_right (fun h => hl h.1.symm)]
    simp
  · simp

theorem sum_sum_factor (κ Z : ℂ) (Xf Yf : Fin C.h → ℂ) :
    ∑ c, ∑ c', κ * (Xf c * Yf c' * Z) = κ * Z * (∑ c, Xf c) * (∑ c', Yf c') := by
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **The diamond of `N^{(z)}`**, complex form, at chart labels. -/
theorem oppositeDiamond_isoPump (z : ℝ) (g : Fin C.h) (p : Fin C.s) (s : Cube C.e) (k : Fin C.h)
    (g' : Fin C.h) (p' : Fin C.s) (s' : Cube C.e) (k' : Fin C.h) :
    oppositeDiamond L.core (isoPump C z) (colour C g p s k) (colour C g' p' s' k') =
      if g = g' then (L.order : ℂ) * lam C.e (hamming (s + s')) z else 0 := by
  rw [← oppositeDiamond_signGauge (gauge_isSignVector C) L.core, gcoreM_eq, diamond_sum]
  simp only [term_colour, sum_sum_factor]
  have hX : ∀ l, ∑ c, C.U l c g * conj (C.U l c g') = if g' = g then (C.h : ℂ) else 0 := by
    intro l
    rw [← U_col_orth C l g' g]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hY : ∀ l, ∑ c', conj (C.U l c' g) * C.U l c' g' = if g = g' then (C.h : ℂ) else 0 :=
    fun l => U_col_orth C l g g'
  simp only [hX, hY]
  by_cases hg : g = g'
  · subst hg
    simp only [ite_true, rest_same]
    have hl : ∀ l, ∑ y, ∑ y', (C.h : ℂ)⁻¹ * (z : ℂ) ^ hamming (y + y') *
        sgn (permPairing (C.perm l g) (y + y') (s + s')) * (C.h : ℂ) * (C.h : ℂ) =
        (C.h : ℂ) * ((2 : ℂ) ^ C.e * lam C.e (hamming (s + s')) z) := by
      intro l
      rw [← sum_sum_kernel_sgn (C.perm l g) (s + s') (z : ℂ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      have := h_ne_zero C
      field_simp
    simp only [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hord : (L.order : ℂ) = (C.h : ℂ) * C.h * C.s * 2 ^ C.e := by
      exact_mod_cast C.order_eq
    rw [hord]
    ring
  · simp only [ite_eq_right hg, ite_eq_right (Ne.symm hg), mul_zero, Finset.sum_const_zero]

/-- **The diamond of the isotropic pump** (real form): for every real `z` and
all indices `a = (g, p, s, k)`, `a' = (g', p', s', k')`,
`◇(N^{(z)})(a, a') = [g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`. -/
theorem realOppositeDiamond_isoPump (z : ℝ) (u v : Fin L.order) :
    realOppositeDiamond L.core (isoPump C z) u v =
      if (C.label u).1 = (C.label v).1 then
        (L.order : ℝ) * ((1 + z) ^ (C.e - hamming ((C.label u).2.2.1 + (C.label v).2.2.1)) *
          (1 - z) ^ hamming ((C.label u).2.2.1 + (C.label v).2.2.1))
      else 0 := by
  obtain ⟨⟨g, p, s, k⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  obtain ⟨⟨g', p', s', k'⟩, rfl⟩ : ∃ l, C.label.symm l = v := ⟨C.label v, by simp⟩
  have hu : C.label.symm (g, p, s, k) = colour C g p s k := rfl
  have hv : C.label.symm (g', p', s', k') = colour C g' p' s' k' := rfl
  rw [hu, hv]
  unfold realOppositeDiamond
  rw [oppositeDiamond_isoPump, label_colour, label_colour]
  dsimp only
  split_ifs
  · simp only [lam]
    rw [show (L.order : ℂ) * ((1 + (z : ℂ)) ^ (C.e - hamming (s + s')) * (1 - (z : ℂ)) ^
        hamming (s + s')) = ((L.order * ((1 + z) ^ (C.e - hamming (s + s')) *
          (1 - z) ^ hamming (s + s')) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  · simp

/-- On each outer part, for `z > −1`, the diamond of `N^{(z)}` is `m (1 + z)^e`
times the Ising product in the bit vectors with all couplings
`(1 − z)/(1 + z)`. -/
theorem realOppositeDiamond_isoPump_ising {z : ℝ} (hz : -1 < z) (u v : Fin L.order)
    (huv : (C.label u).1 = (C.label v).1) :
    realOppositeDiamond L.core (isoPump C z) u v =
      (L.order : ℝ) * (1 + z) ^ C.e *
        isingEntry (fun _ => (1 - z) / (1 + z)) (C.label u).2.2.1 (C.label v).2.2.1 := by
  rw [realOppositeDiamond_isoPump, ite_eq_left huv]
  set x := (C.label u).2.2.1
  set y := (C.label v).2.2.1
  have hz1 : (1 + z) ≠ 0 := by linarith
  have hd := hamming_le (x + y)
  have hI : isingEntry (fun _ => (1 - z) / (1 + z)) x y = ((1 - z) / (1 + z)) ^ hamming (x + y) := by
    unfold isingEntry
    simp only [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      card_ne_eq_hamming]
  rw [hI, div_pow]
  have hsplit : (1 + z) ^ C.e = (1 + z) ^ (C.e - hamming (x + y)) * (1 + z) ^ hamming (x + y) := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hsplit]
  field_simp

/-- The diamond of `N^{(z)}` depends on two indices of one outer part only
through the number of bits in which their bit vectors differ. -/
theorem realOppositeDiamond_isoPump_hamming (z : ℝ) {u v u' v' : Fin L.order}
    (huv : (C.label u).1 = (C.label v).1) (huv' : (C.label u').1 = (C.label v').1)
    (hd : hamming ((C.label u).2.2.1 + (C.label v).2.2.1) =
      hamming ((C.label u').2.2.1 + (C.label v').2.2.1)) :
    realOppositeDiamond L.core (isoPump C z) u v = realOppositeDiamond L.core (isoPump C z) u' v' := by
  rw [realOppositeDiamond_isoPump, realOppositeDiamond_isoPump, ite_eq_left huv, ite_eq_left huv', hd]

/-- **The diamond of `N^{(z)}` at the extremal pump.** At a sheet that is not
hard, with unit diagonal and order `m ≥ 2`, an extremal pump `X` has a
separated chart, and for infinitely many `z` strictly between `0` and `1`, and
all indices `a = (g, p, s, k)`, `a' = (g', p', s', k')` in its coordinates,
`◇(N^{(z)})(a, a') = [g = g'] m (1 + z)^{e − |s + s'|} (1 − z)^{|s + s'|}`. -/
theorem isotropicDiamond (hdiag : ∀ a, L.core a a = 1) (hord : 2 ≤ L.order)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) :
    ∃ C : SeparatedChart P L X, ∃ Sz : Set ℝ, Sz.Infinite ∧ (∀ z ∈ Sz, 0 < z ∧ z < 1) ∧
      ∀ z ∈ Sz, ∀ u v, realOppositeDiamond L.core (isoPump C z) u v =
        if (C.label u).1 = (C.label v).1 then
          (L.order : ℝ) * ((1 + z) ^ (C.e - hamming ((C.label u).2.2.1 + (C.label v).2.2.1)) *
            (1 - z) ^ hamming ((C.label u).2.2.1 + (C.label v).2.2.1))
        else 0 := by
  obtain ⟨C⟩ := separatedChartTheorem P L hdiag hord nh X hX
  exact ⟨C, Set.Ioo 0 1, Set.Ioo_infinite zero_lt_one, fun z hz => hz,
    fun z _ u v => realOppositeDiamond_isoPump C z u v⟩

end SymPlGH.Paper.IsotropicDiamond
