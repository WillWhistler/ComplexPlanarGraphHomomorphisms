module

public import SymPlGH.Hardness.Ordinary.MomentThetaValue

/-!
# The second band: the trace over the residual labels

On the indices `(g, p, s, k)` of a separated chart (outer label, residual label, bit vector, hidden
label), the band of the trace over the bits sums a matrix over the bit vectors within the
components `(g, p)`. Exchanging the roles of the partition by `(g, p)` and of its annihilator, the
partition by `(g, s)` (the `G`-code, `codeG`), in the same plane network, and adapting the chord
between the two inner vertices to a parity `ε = n mod 2`, gives the second band (`residualBand`):

  `bd'(Y)(a, b) = Σ_{c, c', d₁, d₂} 1_G(a, c) 1_G(d₁, d₂) conj H(a, b) H(a, d₁) conj H(b, d₁)
      H(c, c')^{1-ε} conj H(c, d₂) H(c', d₂) Y(c, c')`,

with `H` the gauged core (`gcore`, the Hadamard factor with all signs one).

The main statement (`residualBand_colour`): for every matrix `Y`, both parities, and
`a = (g, p, s, k)`, `b = (g', p', s', k')`,

  `bd'(Y)(a, b) = h⁴ s² 2^e [g = g'] [p = p'] i^{-ε|s+s'|}
      Σ_j Σ_{p''} Σ_{l, l'} P_j(k, l) Y((g, p'', s, l), (g, p'', s', l')) P_j(l', k')`,

where `s` is the number of residual labels, `P_j(k, l) = h⁻¹ U_g(k, j) conj U_g(l, j)` the
projection on the hidden character `j` (`hiddenProj`), and `i^{|s+s'|}` the matching factor
`matchPhase s s'`. On each outer part this is the trace over the residual labels, tensored with the
identity on them, projected on the characters and multiplied entrywise by `i^{-ε|s+s'|}`. For the
model of order `24` (`h = 2`, `s = 3`, `e = 1`) the constant `h⁴ s² 2^e` is `288`.

In the library the second band enters through the band tensor read with its legs rotated
(`thetaDiscA`, `thetaNet`); `residualBand_eq_bandTensor` gives that reading: the second band is
`h⁴ s² 4^e i^{-ε|s+s'|}` times `Σ_{c, c'} bandTensorCyclic (a, b, c', c) Y(c, c')`.

The computation: the hidden sums at `d₁` and `d₂` force the outer labels of `b` and `c'` to be
that of `a`; the residual sums give `s [p = p']` and `s [p_c = p_{c'}]`; the phases `α` of `d₁ = d₂`
cancel in conjugate pairs, and the sum over its bit vector gives `2^e [s_{c'} = s']`; the phases
`α` of `a, b, c, c'` then cancel; and both chords are `i^{|s+s'|}` (`gcore_same`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The second band** (the trace over the residual labels), of parity `n mod 2`: the plane
network of the band of the trace over the bits with the partitions by `(g, p)` and by `(g, s)`
exchanged, and the chord `H(c, c')` raised to `1 - ε`. -/
def residualBand (n : ℕ) (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (a b : Fin L.order) : ℂ :=
  ∑ c, ∑ c', ∑ d₁, ∑ d₂, codeG C ![a, c] * codeG C ![d₁, d₂] *
    (conj (gcore C a b) * gcore C a d₁ * conj (gcore C b d₁)) *
    (gcore C c c' ^ (1 - n % 2) * conj (gcore C c d₂) * gcore C c' d₂) * Y c c'

/-- The projection `P_j(k, l) = h⁻¹ U_g(k, j) conj U_g(l, j)` on the hidden character `j` of the
outer label `g`. -/
def hiddenProj (g j k l : Fin C.h) : ℂ := (C.h : ℂ)⁻¹ * C.U g k j * conj (C.U g l j)

/-- Summing against the `G`-code: the colours with the outer label and the bit vector of `u`. -/
theorem sum_codeG (u : Fin L.order) (F : Fin L.order → ℂ) :
    ∑ d, codeG C ![u, d] * F d =
      ∑ r, ∑ b, F (colour C (C.label u).1 r (C.label u).2.2.1 b) := by
  classical
  rw [sum_label C]
  have e : ∀ l r y b, codeG C ![u, colour C l r y b] * F (colour C l r y b) =
      if l = (C.label u).1 then (if y = (C.label u).2.2.1 then F (colour C l r y b) else 0)
        else 0 := by
    intro l r y b
    simp only [codeG, sameG, Matrix.cons_val_zero, Matrix.cons_val_one, label_colour]
    by_cases hl : l = (C.label u).1 <;> by_cases hy : y = (C.label u).2.2.1 <;>
      simp [hl, hy, eq_comm]
  simp only [e]
  rw [Finset.sum_eq_single (C.label u).1 (fun l _ hl => by simp [hl]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (C.label u).2.2.1 (fun y _ hy => by simp [hy]) (by simp)]
  simp

theorem sum5_factor {α β γ δ κ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype κ] (f₁ : α → ℂ) (f₂ : β → ℂ) (f₃ : γ → ℂ) (f₄ : δ → ℂ) (f₅ : κ → ℂ) (K : ℂ) :
    ∑ r, ∑ y, ∑ m, ∑ r', ∑ m', K * (f₁ r * f₂ y * f₃ m) * (f₄ r' * f₅ m') =
      K * ((∑ r, f₁ r) * (∑ y, f₂ y) * (∑ m, f₃ m)) * ((∑ r', f₄ r') * (∑ m', f₅ m')) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- **The two lower spokes**: the sum over `d₁, d₂` tied by the `G`-code, with `c` in the part of
`a`. -/
theorem lowerSum_colour (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (k : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (k' : Fin C.h)
    (pc : Fin C.s) (lc : Fin C.h)
    (i'' : Fin C.h) (pc' : Fin C.s) (x'' : Cube C.e) (lc' : Fin C.h) :
    ∑ d₁, ∑ d₂, codeG C ![d₁, d₂] *
        (gcore C (colour C i p x k) d₁ * conj (gcore C (colour C i' p' x' k') d₁)) *
        (conj (gcore C (colour C i pc x lc) d₂) * gcore C (colour C i'' pc' x'' lc') d₂) =
      if i' = i ∧ i'' = i ∧ p' = p ∧ pc' = pc ∧ x'' = x' then
        (C.h : ℂ) ^ 2 * (C.s : ℂ) ^ 2 * (2 : ℂ) ^ C.e *
          ∑ g, C.U i k g * conj (C.U i k' g) * conj (C.U i lc g) * C.U i lc' g
      else 0 := by
  -- the sum over `d₂` tied to `d₁`
  have hd₂ : ∀ d₁, ∑ d₂, codeG C ![d₁, d₂] *
        (gcore C (colour C i p x k) d₁ * conj (gcore C (colour C i' p' x' k') d₁)) *
        (conj (gcore C (colour C i pc x lc) d₂) * gcore C (colour C i'' pc' x'' lc') d₂) =
      ∑ r, ∑ b, (gcore C (colour C i p x k) d₁ * conj (gcore C (colour C i' p' x' k') d₁)) *
        (conj (gcore C (colour C i pc x lc) (colour C (C.label d₁).1 r (C.label d₁).2.2.1 b)) *
          gcore C (colour C i'' pc' x'' lc') (colour C (C.label d₁).1 r (C.label d₁).2.2.1 b)) := by
    intro d₁
    refine (Finset.sum_congr rfl fun d₂ _ => by ring).trans (sum_codeG C d₁ (fun d₂ =>
      (gcore C (colour C i p x k) d₁ * conj (gcore C (colour C i' p' x' k') d₁)) *
        (conj (gcore C (colour C i pc x lc) d₂) * gcore C (colour C i'' pc' x'' lc') d₂)))
  simp only [hd₂]
  rw [sum_label C]
  simp only [label_colour]
  -- the term as a product
  have hterm : ∀ (g : Fin C.h) (r₁ : Fin C.s) (y : Cube C.e) (m₁ : Fin C.h) (r₂ : Fin C.s)
      (m₂ : Fin C.h),
      (gcore C (colour C i p x k) (colour C g r₁ y m₁) *
          conj (gcore C (colour C i' p' x' k') (colour C g r₁ y m₁))) *
        (conj (gcore C (colour C i pc x lc) (colour C g r₂ y m₂)) *
          gcore C (colour C i'' pc' x'' lc') (colour C g r₂ y m₂)) =
      (C.α i g x * conj (C.α i' g x') * conj (C.α i g x) * C.α i'' g x'' *
          (C.U i k g * conj (C.U i' k' g) * conj (C.U i lc g) * C.U i'' lc' g)) *
        ((C.A i g p r₁ * conj (C.A i' g p' r₁)) *
          ((C.α g i y * conj (C.α g i' y) * conj (C.α g i y) * C.α g i'' y) *
            (sgn (permPairing (C.perm i g) x y) * conj (sgn (permPairing (C.perm i' g) x' y)) *
              conj (sgn (permPairing (C.perm i g) x y)) * sgn (permPairing (C.perm i'' g) x'' y))) *
          (C.U g m₁ i * conj (C.U g m₁ i'))) *
        ((conj (C.A i g pc r₂) * C.A i'' g pc' r₂) * (conj (C.U g m₂ i) * C.U g m₂ i'')) := by
    intro g r₁ y m₁ r₂ m₂
    simp only [gcore_colour, map_mul]
    ring
  simp only [hterm]
  simp only [sum5_factor]
  have hm₁ : ∀ g, ∑ m, C.U g m i * conj (C.U g m i') = if i' = i then (C.h : ℂ) else 0 := by
    intro g; rw [← U_col_orth]; exact Finset.sum_congr rfl fun m _ => by ring
  have hm₂ : ∀ g, ∑ m, conj (C.U g m i) * C.U g m i'' = if i = i'' then (C.h : ℂ) else 0 :=
    fun g => U_col_orth C g i i''
  simp only [hm₁, hm₂]
  by_cases hi : i' = i
  swap
  · simp [hi]
  subst hi
  by_cases hi'' : i'' = i'
  swap
  · simp [hi'', Ne.symm hi'']
  subst hi''
  have hr₂ : ∀ g, ∑ r, conj (C.A i'' g pc r) * C.A i'' g pc' r =
      if pc' = pc then (C.s : ℂ) else 0 := by
    intro g; rw [← a_row_orth]; exact Finset.sum_congr rfl fun r _ => by ring
  have hy : ∀ g, ∑ y, (C.α g i'' y * conj (C.α g i'' y) * conj (C.α g i'' y) * C.α g i'' y) *
      (sgn (permPairing (C.perm i'' g) x y) * conj (sgn (permPairing (C.perm i'' g) x' y)) *
        conj (sgn (permPairing (C.perm i'' g) x y)) * sgn (permPairing (C.perm i'' g) x'' y)) =
      if x' = x'' then (2 : ℂ) ^ C.e else 0 := by
    intro g
    rw [← sum_sgn_pair]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : C.α g i'' y * conj (C.α g i'' y) * conj (C.α g i'' y) * C.α g i'' y = 1 := by
      rw [α_mul_conj, one_mul, mul_comm, α_mul_conj]
    rw [h1, one_mul]
    simp only [conj_sgn]
    have h2 := sgn_sq (permPairing (C.perm i'' g) x y)
    linear_combination (sgn (permPairing (C.perm i'' g) x' y) *
      sgn (permPairing (C.perm i'' g) x'' y)) * h2
  simp only [a_row_orth, hr₂, hy, ite_true, true_and]
  by_cases hp : p = p'
  swap
  · simp [hp, Ne.symm hp]
  subst hp
  by_cases hpc : pc' = pc
  swap
  · simp [hpc]
  subst hpc
  by_cases hx : x' = x''
  swap
  · simp [hx, Ne.symm hx]
  subst hx
  simp only [ite_true, and_self, ite_true]
  have hα : ∀ g, C.α i'' g x * conj (C.α i'' g x') * conj (C.α i'' g x) * C.α i'' g x' = 1 := by
    intro g
    have h1 := α_mul_conj C i'' g x
    have h2 := α_mul_conj C i'' g x'
    calc _ = (C.α i'' g x * conj (C.α i'' g x)) * (C.α i'' g x' * conj (C.α i'' g x')) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  simp only [hα, one_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

theorem conj_matchPhase_mul {e : ℕ} (x y : Cube e) : conj (matchPhase x y) *
    matchPhase x y = 1 := by
  unfold matchPhase
  rw [map_pow, Complex.conj_I, ← mul_pow, show -Complex.I * Complex.I = 1 by
    rw [neg_mul, Complex.I_mul_I, neg_neg], one_pow]

/-- The two chords: `conj i^{|s+s'|} (i^{|s+s'|})^{1-ε} = (conj i^{|s+s'|})^ε`. -/
theorem chords_eq {e : ℕ} (n : ℕ) (x y : Cube e) :
    conj (matchPhase x y) * matchPhase x y ^ (1 - n % 2) = conj (matchPhase x y) ^ (n % 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
  · simp [conj_matchPhase_mul]
  · simp

/-- The sum over the inner vertex `c'`, with `c` in the part of `a` under the `G`-code. -/
theorem innerSum_colour (n : ℕ) (Y : Matrix (Fin L.order) (Fin L.order) ℂ)
    (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (k : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (k' : Fin C.h) (r : Fin C.s) (l : Fin C.h) :
    ∑ c', (conj (gcore C (colour C i p x k) (colour C i' p' x' k')) *
        gcore C (colour C i r x l) c' ^ (1 - n % 2) * Y (colour C i r x l) c') *
      ∑ d₁, ∑ d₂, codeG C ![d₁, d₂] *
        (gcore C (colour C i p x k) d₁ * conj (gcore C (colour C i' p' x' k') d₁)) *
        (conj (gcore C (colour C i r x l) d₂) * gcore C c' d₂) =
      if i = i' ∧ p = p' then
        (C.h : ℂ) ^ 4 * (C.s : ℂ) ^ 2 * (2 : ℂ) ^ C.e * conj (matchPhase x x') ^ (n % 2) *
          ∑ j, ∑ l', hiddenProj C i j k l *
            Y (colour C i r x l) (colour C i r x' l') * hiddenProj C i j l' k'
      else 0 := by
  rw [sum_label C]
  simp only [lowerSum_colour]
  by_cases hb : i = i' ∧ p = p'
  swap
  · rw [ite_eq_right hb]
    refine Finset.sum_eq_zero fun i'' _ => Finset.sum_eq_zero fun pc' _ =>
      Finset.sum_eq_zero fun x'' _ => Finset.sum_eq_zero fun lc' _ => ?_
    rw [ite_eq_right (fun h => hb ⟨h.1.symm, h.2.2.1.symm⟩), mul_zero]
  rw [ite_eq_left hb]
  obtain ⟨rfl, rfl⟩ := hb
  rw [Finset.sum_eq_single i (fun i'' _ h => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h]) (by simp)]
  rw [Finset.sum_eq_single r (fun pc' _ h => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => by simp [h]) (by simp)]
  rw [Finset.sum_eq_single x' (fun x'' _ h => Finset.sum_eq_zero fun _ _ => by simp [h])
    (by simp)]
  simp only [and_self, ite_true, gcore_same]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun lc' _ => ?_
  rw [← chords_eq]
  unfold hiddenProj
  have hh := h_ne_zero C
  field_simp

/-- **The second band in chart labels** (the trace over the residual labels): for every matrix `Y`
and both parities `ε = n mod 2`,
`bd'(Y)(a, b) = h⁴ s² 2^e [g = g'] [p = p'] i^{-ε|s+s'|}
  Σ_j Σ_{p''} Σ_{l, l'} P_j(k, l) Y((g, p'', s, l), (g, p'', s', l')) P_j(l', k')`. -/
theorem residualBand_colour (n : ℕ) (Y : Matrix (Fin L.order) (Fin L.order) ℂ)
    (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (k : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (k' : Fin C.h) :
    residualBand C n Y (colour C i p x k) (colour C i' p' x' k') =
      if i = i' ∧ p = p' then
        (C.h : ℂ) ^ 4 * (C.s : ℂ) ^ 2 * (2 : ℂ) ^ C.e * conj (matchPhase x x') ^ (n % 2) *
          ∑ j, ∑ r, ∑ l, ∑ l', hiddenProj C i j k l *
            Y (colour C i r x l) (colour C i r x' l') * hiddenProj C i j l' k'
      else 0 := by
  -- the lower spokes first
  have h1 : residualBand C n Y (colour C i p x k) (colour C i' p' x' k') =
      ∑ c, codeG C ![colour C i p x k, c] * ∑ c',
        (conj (gcore C (colour C i p x k) (colour C i' p' x' k')) * gcore C c c' ^ (1 - n % 2) *
          Y c c') *
        ∑ d₁, ∑ d₂, codeG C ![d₁, d₂] *
          (gcore C (colour C i p x k) d₁ * conj (gcore C (colour C i' p' x' k') d₁)) *
          (conj (gcore C c d₂) * gcore C c' d₂) := by
    unfold residualBand
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    ring
  rw [h1, sum_codeG C]
  simp only [label_colour, innerSum_colour]
  by_cases hb : i = i' ∧ p = p'
  · simp only [ite_eq_left hb, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  · simp [hb]

/-- **The second band read from the band tensor**: the library reads the second band as the band
tensor with its legs rotated, `Σ_{c, c'} bandTensorCyclic (a, b, c', c) Y(c, c')`; the second band
is `h⁴ s² 4^e i^{-ε|s+s'|}` times that reading. -/
theorem residualBand_eq_bandTensor (n : ℕ) (Y : Matrix (Fin L.order) (Fin L.order) ℂ)
    (u v : Fin L.order) :
    residualBand C n Y u v =
      (C.h : ℂ) ^ 4 * (C.s : ℂ) ^ 2 * (4 : ℂ) ^ C.e *
        conj (matchPhase (C.label u).2.2.1 (C.label v).2.2.1) ^ (n % 2) *
        ∑ c', ∑ c, bandTensorCyclic C ![u, v, c', c] * Y c c' := by
  obtain ⟨⟨i, p, x, k⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  obtain ⟨⟨i', p', x', k'⟩, rfl⟩ : ∃ l, C.label.symm l = v := ⟨C.label v, by simp⟩
  have hu : C.label.symm (i, p, x, k) = colour C i p x k := rfl
  have hv : C.label.symm (i', p', x', k') = colour C i' p' x' k' := rfl
  rw [hu, hv, residualBand_colour, label_colour, label_colour]
  simp only [bandTensorCyclic_apply C]
  simp only [sum_label C, bandTensor_colour, ite_and, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  by_cases hi : i = i'
  swap
  · simp [hi, Ne.symm hi]
  subst hi
  by_cases hp : p = p'
  swap
  · simp [hp, Ne.symm hp]
  subst hp
  simp only [ite_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l' _ => ?_
  unfold hiddenProj curVec
  have hh := h_ne_zero C
  have hpos : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
  have hsq : ((Real.sqrt C.h : ℝ) : ℂ) * (Real.sqrt C.h : ℂ) = C.h := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
  have hsne : ((Real.sqrt C.h : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have h4 : (4 : ℂ) ^ C.e = (2 : ℂ) ^ C.e * (2 : ℂ) ^ C.e := by
    rw [← mul_pow]; norm_num
  have h2 : (2 : ℂ) ^ C.e ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [map_div₀, Complex.conj_ofReal]
  rw [h4, ← hsq]
  field_simp

end SymPlGH.Hardness.Ordinary.Moments
