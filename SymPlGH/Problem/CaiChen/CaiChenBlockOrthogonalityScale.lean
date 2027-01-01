module

public import SymPlGH.Problem.CaiChen.CaiChenPrimeBOStructural
/-!
# Tablewise scaling of Block Orthogonality

The legal purification may multiply every entry of one printed table
by a common positive integer to clear denominators. The magnitude
block-rank-one and Hermitian row clauses are invariant under any
nonzero complex tablewise scale.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators Classical

variable {d n : ℕ}

/-- The two clauses of Cai–Chen Block Orthogonality for a table whose
last coordinate is the row column. -/
def CaiChenTableBO
    (f : (Fin (n + 1) → Fin d) → ℂ) : Prop :=
  MagnitudeRowsBlockRankOne f ∧
    ∀ left right : Fin n → Fin d,
      NonzeroRowProportional
          (fun colour => f (Fin.snoc left colour))
          (fun colour => f (Fin.snoc right colour)) ∨
        ComplexBlockOrthogonal
          (fun colour => f (Fin.snoc left colour))
          (fun colour => f (Fin.snoc right colour))

private theorem scaledRowSupport_eq
    (f : (Fin (n + 1) → Fin d) → ℂ)
    (scale : ℂ) (hscale : scale ≠ 0)
    (row : Fin n → Fin d) :
    nonplanarRowSupport
        (fun assignment => scale * f assignment) row =
      nonplanarRowSupport f row := by
  ext colour
  simp only [mem_nonplanarRowSupport]
  exact mul_ne_zero_iff.trans
    (and_iff_right hscale)

/-- Scaling keeps the block rank-one condition. -/
theorem magnitudeRowsBlockRankOne_scale
    (f : (Fin (n + 1) → Fin d) → ℂ)
    (scale : ℂ) (hscale : scale ≠ 0)
    (hblock : MagnitudeRowsBlockRankOne f) :
    MagnitudeRowsBlockRankOne
      (fun assignment => scale * f assignment) := by
  intro left right
  rcases hblock left right with ⟨ratio, hratio, hnorm⟩ | hdisjoint
  · left
    refine ⟨ratio, hratio, ?_⟩
    intro colour
    simp only [norm_mul, hnorm colour]
    ring
  · right
    simpa only [scaledRowSupport_eq f scale hscale] using
      hdisjoint

/-- For a nonzero scale the block rank-one condition is unchanged. -/
theorem magnitudeRowsBlockRankOne_scale_iff
    (f : (Fin (n + 1) → Fin d) → ℂ)
    (scale : ℂ) (hscale : scale ≠ 0) :
    MagnitudeRowsBlockRankOne
        (fun assignment => scale * f assignment) ↔
      MagnitudeRowsBlockRankOne f := by
  constructor
  · intro hscaled
    have h := magnitudeRowsBlockRankOne_scale
      (fun assignment => scale * f assignment)
      scale⁻¹ (inv_ne_zero hscale) hscaled
    simpa [← mul_assoc, hscale] using h
  · exact magnitudeRowsBlockRankOne_scale f scale hscale

/-- Scaling both rows keeps proportionality. -/
theorem nonzeroRowProportional_scale_iff
    {ι : Type*} (first second : ι → ℂ)
    (scale : ℂ) (hscale : scale ≠ 0) :
    NonzeroRowProportional
        (fun i => scale * first i)
        (fun i => scale * second i) ↔
      NonzeroRowProportional first second := by
  constructor
  · rintro ⟨ratio, hratio, hpoint⟩
    refine ⟨ratio, hratio, ?_⟩
    intro i
    apply (mul_left_cancel₀ hscale)
    calc
      scale * second i =
          ratio * (scale * first i) := hpoint i
      _ = scale * (ratio * first i) := by ring
  · rintro ⟨ratio, hratio, hpoint⟩
    refine ⟨ratio, hratio, ?_⟩
    intro i
    dsimp
    rw [hpoint i]
    ring

/-- Scaling keeps block orthogonality. -/
theorem complexBlockOrthogonal_scale
    {ι : Type*} [Fintype ι]
    (first second : ι → ℂ)
    (scale : ℂ) (hscale : scale ≠ 0)
    (horth : ComplexBlockOrthogonal first second) :
    ComplexBlockOrthogonal
      (fun i => scale * first i)
      (fun i => scale * second i) := by
  intro level hlevel
  have hnormScale : 0 < ‖scale‖ :=
    norm_pos_iff.mpr hscale
  have hscaledLevel : 0 < level / ‖scale‖ :=
    div_pos hlevel hnormScale
  have hbase := horth (level / ‖scale‖) hscaledLevel
  have hlevelEq (i : ι) :
      ‖scale * first i‖ = level ↔
        ‖first i‖ = level / ‖scale‖ := by
    rw [norm_mul, mul_comm]
    exact (eq_div_iff (ne_of_gt hnormScale)).symm
  have hterm (i : ι) :
      (scale * first i) * star (scale * second i) =
        (scale * star scale) *
          (first i * star (second i)) := by
    rw [star_mul]
    ring
  calc
    (∑ i : ι,
      if ‖scale * first i‖ = level then
        (scale * first i) * star (scale * second i)
      else 0) =
      (scale * star scale) *
        (∑ i : ι,
          if ‖first i‖ = level / ‖scale‖ then
            first i * star (second i)
          else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hselected : ‖first i‖ = level / ‖scale‖
      · rw [ite_eq_left ((hlevelEq i).mpr hselected), ite_eq_left hselected]
        exact hterm i
      · have hscaled : ¬ ‖scale * first i‖ = level :=
          fun h => hselected ((hlevelEq i).mp h)
        rw [ite_eq_right hscaled, ite_eq_right hselected, mul_zero]
    _ = 0 := by rw [hbase, mul_zero]

/-- For a nonzero scale block orthogonality is unchanged. -/
theorem complexBlockOrthogonal_scale_iff
    {ι : Type*} [Fintype ι]
    (first second : ι → ℂ)
    (scale : ℂ) (hscale : scale ≠ 0) :
    ComplexBlockOrthogonal
        (fun i => scale * first i)
        (fun i => scale * second i) ↔
      ComplexBlockOrthogonal first second := by
  constructor
  · intro hscaled
    have h := complexBlockOrthogonal_scale
      (fun i => scale * first i)
      (fun i => scale * second i)
      scale⁻¹ (inv_ne_zero hscale) hscaled
    simpa [← mul_assoc, hscale] using h
  · exact complexBlockOrthogonal_scale first second scale hscale

/-- The complete tablewise BO clause is invariant under a nonzero
common scale. The paper uses a positive integer scale to clear
denominators, which is a special case. -/
theorem tableBlockOrthogonal_scale_iff
    (f : (Fin (n + 1) → Fin d) → ℂ)
    (scale : ℂ) (hscale : scale ≠ 0) :
    (MagnitudeRowsBlockRankOne
        (fun assignment => scale * f assignment) ∧
      ∀ left right : Fin n → Fin d,
        NonzeroRowProportional
            (fun colour => scale * f (Fin.snoc left colour))
            (fun colour => scale * f (Fin.snoc right colour)) ∨
          ComplexBlockOrthogonal
            (fun colour => scale * f (Fin.snoc left colour))
            (fun colour => scale * f (Fin.snoc right colour))) ↔
      (MagnitudeRowsBlockRankOne f ∧
        ∀ left right : Fin n → Fin d,
          NonzeroRowProportional
              (fun colour => f (Fin.snoc left colour))
              (fun colour => f (Fin.snoc right colour)) ∨
            ComplexBlockOrthogonal
              (fun colour => f (Fin.snoc left colour))
              (fun colour => f (Fin.snoc right colour))) := by
  rw [magnitudeRowsBlockRankOne_scale_iff f scale hscale]
  simp only [nonzeroRowProportional_scale_iff _ _ scale hscale,
    complexBlockOrthogonal_scale_iff _ _ scale hscale]

/-- Block orthogonality is invariant under nonzero scaling. -/
theorem caiChenTableBO_scale_iff
    (f : (Fin (n + 1) → Fin d) → ℂ)
    (scale : ℂ) (hscale : scale ≠ 0) :
    CaiChenTableBO
        (fun assignment => scale * f assignment) ↔
      CaiChenTableBO f := by
  simpa only [CaiChenTableBO] using
    tableBlockOrthogonal_scale_iff f scale hscale

end SymPlGH.Problem
