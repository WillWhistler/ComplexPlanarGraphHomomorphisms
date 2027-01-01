module

public import SymPlGH.Problem.Odd.OddSpectrumFourierFactor

/-!
# Character coefficients of mixed differences

Expansion in the two chart variables gives a Fourier coefficient for
each pair of chart translations. The expansion detects periodicity
in the third variable coefficient by coefficient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Classical

variable {A I C D : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable [AddCommGroup C] [AddCommGroup D]
variable {spectrum : I ↪ AddChar A ℂ}

/-- Fourier sum of a phase vector on the common spectrum. -/
def spectrumSum (spectrum : I ↪ AddChar A ℂ) (phase : I → ℂ) (u : A) : ℂ :=
  ∑ i, phase i * spectrum i u

/-- The multiplicative mixed difference with all factors kept in
the scale of the original Fourier sum. -/
def mixedDifference (f : A → ℂ) (a b u : A) : ℂ :=
  f u * conj (f (u + a)) * conj (f (u + b)) * f (u + a + b)

namespace SpectrumChart

/-- Phase attached to the fourth corner before chart completion. -/
def cornerWeight (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (phase : I → ℂ) (x : C) (y : D) (t : I) : ℂ :=
  conj (phase (first.translate x t)) * conj (phase (second.translate y t)) * phase t

/-- The Fourier coefficient with indices given by two chart translations. -/
def mixedCoefficient (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (phase : I → ℂ) (x : C) (y : D) (u : A) : ℂ :=
  ∑ t, conj (phase (first.translate x t) * spectrum (first.translate x t) u) *
    conj (phase (second.translate y t) * spectrum (second.translate y t) u) * (phase t * spectrum t u)

/-- The mixed coefficient is the sum over spectrum points of the corner weight times the conjugate
    corner value. -/
theorem mixedCoefficient_eq_sum_corner (first : SpectrumChart spectrum C)
    (second : SpectrumChart spectrum D) (phase : I → ℂ) (x : C) (y : D) (u : A) :
    first.mixedCoefficient second phase x y u =
      ∑ t, first.cornerWeight second phase x y t * conj (first.corner second x y t u) := by
  unfold mixedCoefficient
  apply Finset.sum_congr rfl
  intro t _
  simp only [corner, cornerWeight, map_mul, AddChar.sub_apply, AddChar.add_apply,
    AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, starRingEnd_self_apply]
  ring

omit [Fintype A] in
private theorem spectrumSum_add (side : AddSubgroup A)
    (chart : SpectrumChart spectrum (AddChar side ℂ))
    (restricts : ∀ ψ, chart.read ψ = ψ.compAddMonoidHom side.subtype)
    (phase : I → ℂ) (u : A) (a : side) :
    spectrumSum spectrum phase (u + a.val) = ∑ i, (phase i * spectrum i u) * chart.coords i a := by
  unfold spectrumSum
  apply Finset.sum_congr rfl
  intro i _
  rw [← chart.agrees, restricts, AddChar.compAddMonoidHom_apply,
    AddSubgroup.coe_subtype, AddChar.map_add_eq_mul, mul_assoc]

private theorem conj_spectrumSum_add_mul (side : AddSubgroup A)
    (chart : SpectrumChart spectrum (AddChar side ℂ))
    (restricts : ∀ ψ, chart.read ψ = ψ.compAddMonoidHom side.subtype)
    (phase : I → ℂ) (u : A) (a : side) (t : I) :
    conj (spectrumSum spectrum phase (u + a.val)) * chart.coords t a =
      ∑ x, conj (x a) * conj (phase (chart.translate x t) * spectrum (chart.translate x t) u) := by
  rw [spectrumSum_add side chart restricts, map_sum, Finset.sum_mul]
  let reindex : I ≃ AddChar side ℂ := chart.coords.trans (Equiv.subRight (chart.coords t))
  apply Fintype.sum_equiv reindex
  intro i
  have shift : chart.translate (reindex i) t = i := by
    apply chart.coords.injective
    rw [chart.coords_translate]
    change chart.coords t + (chart.coords i - chart.coords t) = chart.coords i
    abel
  rw [shift]
  change _ = conj ((chart.coords i - chart.coords t) a) * _
  simp only [AddChar.sub_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
    map_mul, starRingEnd_self_apply]
  ring

/-- Expand the two chart variables into independent characters, with
an explicitly indexed coefficient for every pair of offsets. -/
theorem mixedDifference_eq_sum_coefficients (side₁ side₂ : AddSubgroup A)
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (phase : I → ℂ) (u : A) (a : side₁) (b : side₂) :
    mixedDifference (spectrumSum spectrum phase) a.val b.val u =
      ∑ x, ∑ y, (conj (x a) * conj (y b)) *
        (first.mixedCoefficient second phase x y u * spectrumSum spectrum phase u) := by
  let G := spectrumSum spectrum phase
  let e (i : I) := phase i * spectrum i u
  have last : G (u + a.val + b.val) =
      ∑ t, ((e t * first.coords t a) * second.coords t b) := by
    rw [show G (u + a.val + b.val) = _ from spectrumSum_add side₂ second restrict₂ phase _ b]
    apply Finset.sum_congr rfl
    intro t _
    have eval : spectrum t a.val = first.coords t a := by
      rw [← first.agrees, restrict₁, AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype]
    rw [AddChar.map_add_eq_mul, eval]
    unfold e
    ring
  calc
    _ = ∑ t, ((conj (G (u + a.val)) * first.coords t a) *
          (conj (G (u + b.val)) * second.coords t b) * e t) * G u := by
      change G u * conj (G (u + a.val)) * conj (G (u + b.val)) * G (u + a.val + b.val) = _
      rw [last, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = ∑ t, ∑ x : AddChar side₁ ℂ, ∑ y : AddChar side₂ ℂ,
        (conj (x a) * conj (y b)) * ((conj (e (first.translate x t)) *
          conj (e (second.translate y t)) * e t) * G u) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [conj_spectrumSum_add_mul side₁ first restrict₁, conj_spectrumSum_add_mul side₂ second restrict₂]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      change _ = _ * ((_ * _ * (phase t * spectrum t u)) * _)
      dsimp only [e]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      simp only [mixedCoefficient, Finset.mul_sum, Finset.sum_mul, e, G]

end SpectrumChart

private theorem spectrumFourier_injective {J : Type*} [AddCommGroup J] [Fintype J] (p q : AddChar J ℂ → ℂ)
      (eq : ∀ u, spectrumFourier p u = spectrumFourier q u) : p = q := by
  funext χ
  have total := congrArg (fun f : J → ℂ => ∑ u, f u * χ u)
    (funext eq : spectrumFourier p = spectrumFourier q)
  simp only [sum_spectrumFourier_character] at total
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := J)) total

/-- The coefficients of a two-variable expansion in conjugated
characters are uniquely determined by its values. -/
theorem mixed_character_expansion_injective {H K : Type*}
    [AddCommGroup H] [Fintype H] [AddCommGroup K] [Fintype K]
    (c d : AddChar H ℂ → AddChar K ℂ → ℂ)
    (equal : ∀ a b, (∑ x, ∑ y, (conj (x a) * conj (y b)) * c x y) =
      ∑ x, ∑ y, (conj (x a) * conj (y b)) * d x y) : c = d := by
  have firstVariable (b : K) : (fun x => spectrumFourier (c x) b) =
      fun x => spectrumFourier (d x) b := by
    apply spectrumFourier_injective
    intro a
    have flatten (f : AddChar H ℂ → AddChar K ℂ → ℂ) :
        spectrumFourier (fun x => spectrumFourier (f x) b) a =
          ∑ x, ∑ y, (conj (x a) * conj (y b)) * f x y := by
      simp only [spectrumFourier, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [flatten, flatten]
    exact equal a b
  funext x
  apply spectrumFourier_injective
  intro b
  exact congrFun (firstVariable b) x

end SymPlGH.TwoSorted
