module

public import SymPlGH.Paper.BandRational
public import SymPlGH.Hardness.Ordinary.ResidualCrossings
public import SymPlGH.Hardness.Ordinary.Chart.CubeCoef

@[expose] public section

attribute [local simp] Function.swap

/-!
# The network of the band over the bits (Lemma 36.1(a))

The band over the bits is the value of the network of Lemma 36.1(a): a triangle on `a, y₁, a'`
with `H` on `a y₁` and `H̄` on `y₁ a'` and `a a'`, a triangle on `y, y₂, y'` with `H̄` on `y y₂`
and `H` on `y₂ y'` and `y y'`, component wires `a y` and `y₁ y₂`, and the matrix `Y` on a further
edge `y y'`. On the class alphabet (the core `H = L.core`, the component wire `fIndicator`) this
value is `bandNet C Y`, and it is `h⁴ 2^{3e} s` times the band (`bandNet_eq`).

* `bandQ_eq`: the two triangles joined by the wire `y₁ y₂` are, by the correlations over a
  component (`fCorr_eq`), `(h 2^e)²` times a sum of products of four phases.
* `chi_four`: that sum in chart labels.
* `bandNet_eq`: the value of the network.
-/

noncomputable section

namespace SymPlGH.Paper.Band

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Hardness.Ordinary.NoPump
open scoped BigOperators ComplexConjugate Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

theorem core_symm_band (u v : Fin L.order) : L.core u v = L.core v u := by
  have := congrFun (congrFun L.core_symmetric v) u
  simpa [Matrix.transpose_apply] using this

/-- The two triangles joined by the component wire `y₁ y₂`. -/
def bandQ (a a' y y' : Fin L.order) : ℂ :=
  ∑ y₁, ∑ y₂, fIndicator C y₂ y₁ * (L.core a y₁ * conj (L.core a' y₁)) *
    (L.core y' y₂ * conj (L.core y y₂))

/-- **The network of the band** on the class alphabet. -/
def bandNet (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (a a' : Fin L.order) : ℂ :=
  conj (L.core a a') * ∑ y, ∑ y', fIndicator C a y * (L.core y y' * Y y y') * bandQ C a a' y y'

/-- Grouping a sum by the component of the summation index. -/
theorem sum_fClass_group (g : Fin L.order → ℂ) (f : Fin C.h × Fin C.s → ℂ) :
    ∑ y, g y * f (fClass C y) = ∑ z, f z * ∑ y, (if fClass C y = z then (1 : ℂ) else 0) * g y := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (fClass C y) (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  simp only [ite_true, one_mul]
  ring

/-- One triangle summed over a component, in the form of `fCorr_eq`. -/
theorem triangle_sum (z : Fin C.h × Fin C.s) (u u' : Fin L.order) :
    ∑ y₁, (if fClass C y₁ = z then (1 : ℂ) else 0) * (L.core u y₁ * conj (L.core u' y₁)) =
      if (C.label u).1 = (C.label u').1 ∧ (C.label u).2.2.1 = (C.label u').2.2.1 then
        ((C.h * 2 ^ C.e : ℕ) : ℂ) * (chiPhase C z u * conj (chiPhase C z u')) else 0 := by
  rw [← fCorr_eq C z u u']
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [core_symm_band u y₁, core_symm_band u' y₁]

theorem bandQ_eq (a a' y y' : Fin L.order) :
    bandQ C a a' y y' =
      (if (C.label a).1 = (C.label a').1 ∧ (C.label a).2.2.1 = (C.label a').2.2.1 then
        ((C.h * 2 ^ C.e : ℕ) : ℂ) else 0) *
      ((if (C.label y').1 = (C.label y).1 ∧ (C.label y').2.2.1 = (C.label y).2.2.1 then
        ((C.h * 2 ^ C.e : ℕ) : ℂ) else 0) *
      ∑ z, chiPhase C z a * conj (chiPhase C z a') * (chiPhase C z y' * conj (chiPhase C z y))) := by
  unfold bandQ
  rw [Finset.sum_comm]
  have inner : ∀ y₂, ∑ y₁, fIndicator C y₂ y₁ * (L.core a y₁ * conj (L.core a' y₁)) *
      (L.core y' y₂ * conj (L.core y y₂)) =
      (L.core y' y₂ * conj (L.core y y₂)) *
        ((if (C.label a).1 = (C.label a').1 ∧ (C.label a).2.2.1 = (C.label a').2.2.1 then
          ((C.h * 2 ^ C.e : ℕ) : ℂ) else 0) *
          (chiPhase C (fClass C y₂) a * conj (chiPhase C (fClass C y₂) a'))) := by
    intro y₂
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    have e : ∀ y₁, fIndicator C y₂ y₁ * (L.core a y₁ * conj (L.core a' y₁)) =
        (if fClass C y₁ = fClass C y₂ then (1 : ℂ) else 0) * (L.core a y₁ * conj (L.core a' y₁)) := by
      intro y₁
      unfold fIndicator
      by_cases h : fClass C y₁ = fClass C y₂
      · simp only [h, ite_true]
      · simp only [Ne.symm h, h, ite_false]
    rw [Finset.sum_congr rfl fun y₁ _ => e y₁, triangle_sum]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun y₂ _ => inner y₂]
  refine (sum_fClass_group C (fun y₂ => L.core y' y₂ * conj (L.core y y₂)) (fun z =>
    (if (C.label a).1 = (C.label a').1 ∧ (C.label a).2.2.1 = (C.label a').2.2.1 then
      ((C.h * 2 ^ C.e : ℕ) : ℂ) else 0) * (chiPhase C z a * conj (chiPhase C z a')))).trans ?_
  simp_rw [triangle_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-- `x + x = 0` on the cube. -/
theorem cube_add_self {e : ℕ} (x : Cube e) : x + x = 0 := by
  funext c
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x c = t
  revert t
  decide

/-- The gauged core between two indices of one outer label and one bit vector. -/
theorem gcore_sameBits (g : Fin C.h) (p p' : Fin C.s) (x : Cube C.e) (k k' : Fin C.h) :
    gcore C (colour C g p x k) (colour C g p' x k') = C.A g g p p' := by
  rw [gcore_colour, C.α_diag, C.perm_diag, C.U_one, C.U_one]
  have h := ipow_hamming_pair x x
  unfold matchPhase at h
  rw [cube_add_self, hamming_zero, pow_zero] at h
  linear_combination C.A g g p p' * h

theorem gauge_sq (u : Fin L.order) : C.gauge u * C.gauge u = 1 := by
  rcases C.gauge_sign u with h | h <;> rw [h] <;> norm_num

/-- **The four phases in chart labels.** -/
theorem chi_four (g : Fin C.h) (p p' p'' : Fin C.s) (x x₁ : Cube C.e) (k k' k₁ k₂ : Fin C.h) :
    ∑ z, chiPhase C z (colour C g p x k) * conj (chiPhase C z (colour C g p' x k')) *
      (chiPhase C z (colour C g p'' x₁ k₂) * conj (chiPhase C z (colour C g p x₁ k₁))) =
    C.gauge (colour C g p x k) * C.gauge (colour C g p' x k') * C.gauge (colour C g p'' x₁ k₂) *
      C.gauge (colour C g p x₁ k₁) *
      ((if p'' = p' then (C.s : ℂ) else 0) *
        ∑ j, C.U g k j * conj (C.U g k' j) * C.U g k₂ j * conj (C.U g k₁ j)) := by
  set γ := C.gauge (colour C g p x k) * C.gauge (colour C g p' x k') *
    C.gauge (colour C g p'' x₁ k₂) * C.gauge (colour C g p x₁ k₁)
  have hterm : ∀ (j : Fin C.h) (r : Fin C.s),
      chiPhase C (j, r) (colour C g p x k) * conj (chiPhase C (j, r) (colour C g p' x k')) *
        (chiPhase C (j, r) (colour C g p'' x₁ k₂) * conj (chiPhase C (j, r) (colour C g p x₁ k₁))) =
      γ * (C.U g k j * conj (C.U g k' j) * C.U g k₂ j * conj (C.U g k₁ j)) *
        (C.A j g r p'' * conj (C.A j g r p')) := by
    intro j r
    simp only [chiPhase, psiPhase, label_colour, map_mul, gauge_conj]
    have h1 := a_normSq C j g r p
    have h2 : conj (C.α g j x) * C.α g j x = 1 := C.α_unimodular g j x
    have h3 : conj (C.α g j x₁) * C.α g j x₁ = 1 := C.α_unimodular g j x₁
    set Q := γ * (C.U g k j * conj (C.U g k' j) * C.U g k₂ j * conj (C.U g k₁ j)) *
      (C.A j g r p'' * conj (C.A j g r p'))
    linear_combination (Q * (conj (C.α g j x) * C.α g j x) * (conj (C.α g j x₁) * C.α g j x₁)) * h1 +
      (Q * (conj (C.α g j x₁) * C.α g j x₁)) * h2 + Q * h3
  rw [Fintype.sum_prod_type]
  simp_rw [hterm, ← Finset.mul_sum]
  have hA : ∀ j : Fin C.h, ∑ r, C.A j g r p'' * conj (C.A j g r p') =
      if p'' = p' then (C.s : ℂ) else 0 := fun j => sum_A_same C j g p'' p'
  simp_rw [hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The sum over the component of `colour g p x k`. -/
theorem sum_fIndicator_colour (g : Fin C.h) (p : Fin C.s) (x : Cube C.e) (k : Fin C.h)
    (F : Fin L.order → ℂ) :
    ∑ y, fIndicator C (colour C g p x k) y * F y = ∑ x₁, ∑ k₁, F (colour C g p x₁ k₁) := by
  have e : ∀ y, fIndicator C (colour C g p x k) y * F y =
      (if fClass C y = (g, p) then (1 : ℂ) else 0) * F y := by
    intro y
    unfold fIndicator
    have h : fClass C (colour C g p x k) = (g, p) := by simp [fClass, label_colour]
    rw [h]
    by_cases hy : fClass C y = (g, p)
    · simp only [hy, ite_true]
    · simp only [Ne.symm hy, hy, ite_false]
  rw [Finset.sum_congr rfl fun y _ => e y, sum_fClassOf]
  rfl

/-- The sum over the indices with a given outer label and bit vector. -/
theorem sum_sameG_colour (g : Fin C.h) (x₁ : Cube C.e) (κ : ℂ) (F : Fin L.order → ℂ) :
    ∑ y', (if (C.label y').1 = g ∧ (C.label y').2.2.1 = x₁ then κ else 0) * F y' =
      κ * ∑ r, ∑ b, F (colour C g r x₁ b) := by
  rw [sum_label C]
  simp only [label_colour]
  rw [Finset.sum_eq_single g (fun l _ hl => by simp [hl]) (by simp)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single x₁ (fun y _ hy => by simp [hy]) (by simp)]
  simp only [and_self, ite_true, Finset.mul_sum]

/-- The core between the two ends of the band triangles. -/
theorem core_pair (g : Fin C.h) (p p' : Fin C.s) (x x₁ : Cube C.e) (k k' k₁ k₂ : Fin C.h) :
    conj (L.core (colour C g p x k) (colour C g p' x k')) *
        L.core (colour C g p x₁ k₁) (colour C g p' x₁ k₂) *
      (C.gauge (colour C g p x k) * C.gauge (colour C g p' x k') *
        C.gauge (colour C g p' x₁ k₂) * C.gauge (colour C g p x₁ k₁)) = 1 := by
  rw [core_eq_gauge C, core_eq_gauge C, gcore_sameBits, gcore_sameBits]
  simp only [map_mul, gauge_conj]
  have h1 := a_normSq C g g p p'
  have g1 := gauge_sq C (colour C g p x k)
  have g2 := gauge_sq C (colour C g p' x k')
  have g3 := gauge_sq C (colour C g p x₁ k₁)
  have g4 := gauge_sq C (colour C g p' x₁ k₂)
  set a1 := C.gauge (colour C g p x k)
  set a2 := C.gauge (colour C g p' x k')
  set a3 := C.gauge (colour C g p x₁ k₁)
  set a4 := C.gauge (colour C g p' x₁ k₂)
  linear_combination (a2 * a2 * a3 * a3 * a4 * a4 * (conj (C.A g g p p') * C.A g g p p')) * g1 +
    (a3 * a3 * a4 * a4 * (conj (C.A g g p p') * C.A g g p p')) * g2 +
    (a4 * a4 * (conj (C.A g g p p') * C.A g g p p')) * g3 +
    (conj (C.A g g p p') * C.A g g p p') * g4 + h1

/-- Four nested sums with the innermost moved outside. -/
theorem sum_comm4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ j, ∑ y, ∑ c, ∑ c', f j y c c' = ∑ y, ∑ c, ∑ c', ∑ j, f j y c c' := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- **The value of the network of the band** (Lemma 36.1(a)), in chart labels. -/
theorem bandNet_colour (Y : Matrix (Fin L.order) (Fin L.order) ℂ)
    (g : Fin C.h) (p : Fin C.s) (x : Cube C.e) (k : Fin C.h)
    (g' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (k' : Fin C.h) :
    bandNet C Y (colour C g p x k) (colour C g' p' x' k') =
      ((C.h * 2 ^ C.e : ℕ) : ℂ) ^ 2 * C.s * ((2 : ℂ) ^ C.e * (C.h : ℂ) ^ 2) *
        bandChannel C Y (colour C g p x k) (colour C g' p' x' k') := by
  set κ : ℂ := ((C.h * 2 ^ C.e : ℕ) : ℂ)
  rw [bandChannel_colour]
  unfold bandNet
  have hQ : ∀ y y', fIndicator C (colour C g p x k) y * (L.core y y' * Y y y') *
      bandQ C (colour C g p x k) (colour C g' p' x' k') y y' =
      (if g = g' ∧ x = x' then κ else 0) * (fIndicator C (colour C g p x k) y *
        ((if (C.label y').1 = (C.label y).1 ∧ (C.label y').2.2.1 = (C.label y).2.2.1 then κ else 0) *
          ((L.core y y' * Y y y') * ∑ z, chiPhase C z (colour C g p x k) *
            conj (chiPhase C z (colour C g' p' x' k')) * (chiPhase C z y' * conj (chiPhase C z y))))) := by
    intro y y'
    rw [bandQ_eq]
    simp only [label_colour]
    ring
  simp_rw [hQ, ← Finset.mul_sum]
  by_cases hc : g = g' ∧ x = x'
  swap
  · simp only [hc, ite_false, zero_mul, mul_zero]
  obtain ⟨rfl, rfl⟩ := hc
  simp only [and_self, ite_true]
  rw [sum_fIndicator_colour]
  have hinner : ∀ (x₁ : Cube C.e) (k₁ : Fin C.h),
      ∑ y', (if (C.label y').1 = (C.label (colour C g p x₁ k₁)).1 ∧
          (C.label y').2.2.1 = (C.label (colour C g p x₁ k₁)).2.2.1 then κ else 0) *
        ((L.core (colour C g p x₁ k₁) y' * Y (colour C g p x₁ k₁) y') *
          ∑ z, chiPhase C z (colour C g p x k) * conj (chiPhase C z (colour C g p' x k')) *
            (chiPhase C z y' * conj (chiPhase C z (colour C g p x₁ k₁)))) =
      κ * ∑ b, (L.core (colour C g p x₁ k₁) (colour C g p' x₁ b) *
          Y (colour C g p x₁ k₁) (colour C g p' x₁ b)) *
        (C.gauge (colour C g p x k) * C.gauge (colour C g p' x k') *
          C.gauge (colour C g p' x₁ b) * C.gauge (colour C g p x₁ k₁) *
          ((C.s : ℂ) * ∑ j, C.U g k j * conj (C.U g k' j) * C.U g b j * conj (C.U g k₁ j))) := by
    intro x₁ k₁
    simp only [label_colour]
    rw [sum_sameG_colour]
    congr 1
    simp_rw [chi_four]
    rw [Finset.sum_eq_single p' (fun r _ hr => by simp [hr]) (by simp)]
    simp only [ite_true]
  simp_rw [hinner]
  have eL : ∀ (A : ℂ) (F : Cube C.e → Fin C.h → Fin C.h → ℂ),
      A * (κ * ∑ x₁, ∑ k₁, κ * ∑ b, F x₁ k₁ b) = κ ^ 2 * ∑ x₁, ∑ k₁, ∑ b, A * F x₁ k₁ b := by
    intro A F
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  -- the left side in canonical form
  have hL : ∀ (x₁ : Cube C.e) (k₁ b : Fin C.h),
      conj (L.core (colour C g p x k) (colour C g p' x k')) *
        ((L.core (colour C g p x₁ k₁) (colour C g p' x₁ b) *
          Y (colour C g p x₁ k₁) (colour C g p' x₁ b)) *
        (C.gauge (colour C g p x k) * C.gauge (colour C g p' x k') *
          C.gauge (colour C g p' x₁ b) * C.gauge (colour C g p x₁ k₁) *
          ((C.s : ℂ) * ∑ j, C.U g k j * conj (C.U g k' j) * C.U g b j * conj (C.U g k₁ j)))) =
      (C.s : ℂ) * ((∑ j, C.U g k j * conj (C.U g k' j) * C.U g b j * conj (C.U g k₁ j)) *
        Y (colour C g p x₁ k₁) (colour C g p' x₁ b)) := by
    intro x₁ k₁ b
    have h := core_pair C g p p' x x₁ k k' k₁ b
    linear_combination ((C.s : ℂ) * ((∑ j, C.U g k j * conj (C.U g k' j) * C.U g b j *
      conj (C.U g k₁ j)) * Y (colour C g p x₁ k₁) (colour C g p' x₁ b))) * h
  rw [eL]
  simp_rw [hL]
  have hh : (C.h : ℂ) ≠ 0 := h_ne_zero C
  have h2 : (2 : ℂ) ^ C.e ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpos : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
  have hsq : ((Real.sqrt C.h : ℝ) : ℂ) * (Real.sqrt C.h : ℂ) = C.h := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
  have hne : ((Real.sqrt C.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have eR : ∀ (j : Fin C.h) (y : Cube C.e) (c c' : Fin C.h),
      curVec C g j k * conj (curVec C g j k') * (conj (curVec C g j c) * curVec C g j c') *
        Y (colour C g p y c) (colour C g p' y c') =
      (C.U g k j * conj (C.U g k' j) * C.U g c' j * conj (C.U g c j)) *
        Y (colour C g p y c) (colour C g p' y c') / (C.h : ℂ) ^ 2 := by
    intro j y c c'
    simp only [curVec, map_div₀, Complex.conj_ofReal]
    rw [← hsq]
    field_simp
  simp_rw [eR]
  rw [sum_comm4]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  field_simp

/-- **The value of the network of the band** (Lemma 36.1(a)): `h⁴ 2^{3e} s` times the band. -/
theorem bandNet_eq (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (a a' : Fin L.order) :
    bandNet C Y a a' =
      ((C.h * 2 ^ C.e : ℕ) : ℂ) ^ 2 * C.s * ((2 : ℂ) ^ C.e * (C.h : ℂ) ^ 2) * bandChannel C Y a a' := by
  obtain ⟨⟨g, p, x, k⟩, rfl⟩ : ∃ l, C.label.symm l = a := ⟨C.label a, by simp⟩
  obtain ⟨⟨g', p', x', k'⟩, rfl⟩ : ∃ l, C.label.symm l = a' := ⟨C.label a', by simp⟩
  exact bandNet_colour C Y g p x k g' p' x' k'

end SymPlGH.Paper.Band
