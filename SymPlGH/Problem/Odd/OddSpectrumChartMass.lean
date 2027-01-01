module

public import SymPlGH.Problem.Odd.OddSpectrumChartReordering
public import SymPlGH.Problem.Odd.OddSpectrumFibreMass

/-!
# Completing chart parallelograms from fibre mass

An ambient element decomposes into its spectrum representative and
an element of the chart kernel. A factored family of measures of
full total mass gives a constant kernel defect and phase at each
pair of chart translations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

open scoped BigOperators Classical

variable {A I C D F : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup F]
variable {spectrum : I ↪ A}

/-- The point of the spectrum in the same chart as an ambient element. -/
def representative (chart : SpectrumChart spectrum C) (a : A) : I :=
  chart.coords.symm (chart.read a)

/-- A spectrum chart reads its representative. -/
theorem read_representative (chart : SpectrumChart spectrum C) (a : A) :
    chart.read (spectrum (chart.representative a)) = chart.read a := by
  rw [chart.agrees, representative, Equiv.apply_symm_apply]

/-- The chart representative and a unique kernel element specify
every ambient point. -/
def split (chart : SpectrumChart spectrum C) : A ≃ I × chart.read.ker where
  toFun a := (chart.representative a,
    ⟨a - spectrum (chart.representative a), by
      change chart.read (a - spectrum (chart.representative a)) = 0
      rw [map_sub, chart.read_representative, sub_self]⟩)
  invFun p := spectrum p.1 + p.2.val
  left_inv a := by
    change spectrum (chart.representative a) + (a - spectrum (chart.representative a)) = a
    abel
  right_inv p := by
    rcases p with ⟨i, a⟩
    have repr : chart.representative (spectrum i + a.val) = i := by
      unfold representative
      rw [map_add, show chart.read a.val = 0 from a.property, add_zero, chart.agrees,
        Equiv.symm_apply_apply]
    apply Prod.ext
    · exact repr
    · apply Subtype.ext
      change spectrum i + a.val - spectrum (chart.representative (spectrum i + a.val)) = a.val
      rw [repr]
      abel

/-- The fourth point of the chart parallelogram before subtracting
its kernel defect. -/
def corner (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (x : C) (y : D) (t : I) : A :=
  spectrum (first.translate x t) + spectrum (second.translate y t) - spectrum t

variable [Fintype A] [Fintype I] [Fintype C] [Fintype D]

/-- The product form and the full fibre mass give the same kernel
defect for every base point and an exact phase relation. -/
theorem exists_completed_corner_of_factored_mass
    (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F)
    (weight : C × D → I → ℂ) (phase : I → ℂ) (defects : C × D → third.read.ker → ℂ)
    (nonzero : ∀ t, phase t ≠ 0) (unit : ∀ p t, ‖weight p t‖ = 1)
    (factor : ∀ p v, spectrumFibreSum (fun t => third.split (first.corner second p.1 p.2 t))
      (weight p) v = phase v.1 * defects p v.2)
    (mass : ∑ p, spectrumFibreMass (fun t => third.split (first.corner second p.1 p.2 t))
      (weight p) = (Fintype.card I : ℝ) ^ 3) (x : C) (y : D) :
    ∃ a : third.read.ker, ∃ e : I ≃ I,
      (∀ t, spectrum (e t) = first.corner second x y t - a.val) ∧
      (∀ t, weight (x, y) t = phase (e t) * defects (x, y) a) := by
  let _ : Nonempty I := ⟨first.coords.symm 0⟩
  have total : ∑ p, spectrumFibreMass (fun t => third.split (first.corner second p.1 p.2 t))
      (weight p) = (Fintype.card (C × D) : ℝ) * (Fintype.card I : ℝ) := by
    rw [mass, Fintype.card_prod, Nat.cast_mul, ← Fintype.card_congr first.coords,
      ← Fintype.card_congr second.coords]
    ring
  let location (p : C × D) (t : I) : I × third.read.ker :=
    third.split (first.corner second p.1 p.2 t)
  obtain ⟨a, e, shape, read⟩ :=
    exists_defects_of_factored_fibreMass (I := I) (K := third.read.ker) (T := C × D)
      location weight phase defects nonzero unit factor total (x, y)
  refine ⟨a, e, ?_, read⟩
  intro t
  have loc := congrArg third.split.symm (shape t)
  rw [Equiv.symm_apply_apply] at loc
  change first.corner second x y t = spectrum (e t) + a.val at loc
  rw [loc, add_sub_cancel_right]

end SymPlGH.TwoSorted.SpectrumChart
