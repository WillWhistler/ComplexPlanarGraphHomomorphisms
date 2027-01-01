module

public import SymPlGH.Problem.Nonplanar.NonplanarPhaseRows
public import SymPlGH.Core.ComplexBlockOrthogonality

/-!
# Uniform-modulus purified rows of a finite nonplanar frame

For one realizable function, every nonzero entry divided by a fixed
pivot is a root of unity. Any complex-valued rescaling of those root
phases by one common nonzero scalar therefore has a single nonzero
modulus level. The corrected row-rigidity theorem then gives the
Cai–Chen row alternative: proportionality or block orthogonality.

The compatibility of every simultaneous Cai–Chen purification with
this rescaling description is a separate finite-family statement.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators
open scoped Classical

variable {d n : ℕ}

/-- A complex function obtained by rescaling all nonzero normalized
root phases of one exact realizable function by the same nonzero
scalar. This is the form induced by a root-compatible purification. -/
def IsRootPhaseRescaling
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (purified : (Fin (n + 1) → Fin d) → ℂ) : Prop :=
  ∃ pivot, f pivot ≠ 0 ∧
    ∃ scale : ℂ, scale ≠ 0 ∧
      ∀ assignment,
        purified assignment =
          scale * embedding (f assignment / f pivot)

/-- A nonzero row in the purified function has the same support as
the corresponding source-field row. -/
theorem rootPhaseRescaling_nonzero_iff
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (purified : (Fin (n + 1) → Fin d) → ℂ)
    (hrescale : IsRootPhaseRescaling P embedding f purified)
    (assignment : Fin (n + 1) → Fin d) :
    purified assignment ≠ 0 ↔ f assignment ≠ 0 := by
  obtain ⟨pivot, hpivot, scale, hscale, hvalue⟩ := hrescale
  rw [hvalue]
  constructor
  · intro hnonzero hzero
    exact hnonzero (by simp [hzero])
  · intro hnonzero
    exact mul_ne_zero hscale
      ((map_ne_zero embedding).mpr
        (div_ne_zero hnonzero hpivot))

/-- The modulus of a root-phase rescaling is exactly one fixed radius
on its support and zero elsewhere. -/
theorem NonplanarRealizable.rootPhaseRescaling_norm
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (purified : (Fin (n + 1) → Fin d) → ℂ)
    (pivot : Fin (n + 1) → Fin d)
    (hpivot : f pivot ≠ 0)
    (scale : ℂ)
    (hvalue : ∀ assignment,
      purified assignment =
        scale * embedding (f assignment / f pivot))
    (assignment : Fin (n + 1) → Fin d) :
    ‖purified assignment‖ =
      if f assignment = 0 then 0 else ‖scale‖ := by
  rw [hvalue assignment, norm_mul,
    hf.normalizedEntry_complexNorm
      P L hfinite embedding pivot hpivot assignment]
  split_ifs <;> simp

/-- The nonnegative row vectors of a root-phase rescaling are equal
when their supports meet, and otherwise have disjoint supports. This
is stronger than the block-rank-one modulus condition. -/
theorem NonplanarRealizable.rootPhaseRescaling_rowModuli
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (purified : (Fin (n + 1) → Fin d) → ℂ)
    (hrescale : IsRootPhaseRescaling P embedding f purified)
    (x y : Fin n → Fin d) :
    (∀ colour : Fin d,
      ‖purified (Fin.snoc x colour)‖ =
        ‖purified (Fin.snoc y colour)‖) ∨
      Disjoint (nonplanarRowSupport f x)
        (nonplanarRowSupport f y) := by
  obtain ⟨pivot, hpivot, scale, hscale, hvalue⟩ := hrescale
  rcases hf.rowSupports_equal_or_disjoint
      P L hfinite x y with heq | hdisjoint
  · left
    intro colour
    have hnonzero :
        f (Fin.snoc x colour) ≠ 0 ↔
          f (Fin.snoc y colour) ≠ 0 := by
      have h := congrArg
        (fun support : Finset (Fin d) => colour ∈ support) heq
      simpa only [mem_nonplanarRowSupport] using h.to_iff
    rw [hf.rootPhaseRescaling_norm
        P L hfinite embedding purified pivot hpivot
        scale hvalue (Fin.snoc x colour),
      hf.rootPhaseRescaling_norm
        P L hfinite embedding purified pivot hpivot
        scale hvalue (Fin.snoc y colour)]
    by_cases hx : f (Fin.snoc x colour) = 0
    · have hy : f (Fin.snoc y colour) = 0 := by
        by_contra hny
        exact (hnonzero.mpr hny) hx
      simp [hx, hy]
    · have hy : f (Fin.snoc y colour) ≠ 0 :=
        hnonzero.mp hx
      simp [hx, hy]
  · exact Or.inr hdisjoint

/-- Two purified rows are proportional or block-orthogonal. The
orthogonal branch uses the actual phase Gram kernel to recover the
Hermitian inner-product equation before the uniform-modulus lemma
turns it into every block equation. -/
theorem NonplanarRealizable.rootPhaseRescaling_rows
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (purified : (Fin (n + 1) → Fin d) → ℂ)
    (hrescale : IsRootPhaseRescaling P embedding f purified)
    (x y : Fin n → Fin d) :
    (∃ scalar : ℂ, scalar ≠ 0 ∧
      ∀ colour : Fin d,
        purified (Fin.snoc x colour) =
          scalar * purified (Fin.snoc y colour)) ∨
      ComplexBlockOrthogonal
        (fun colour => purified (Fin.snoc x colour))
        (fun colour => purified (Fin.snoc y colour)) := by
  obtain ⟨pivot, hpivot, scale, hscale, hvalue⟩ := hrescale
  let first : Fin d → ℂ :=
    fun z => embedding (f (Fin.snoc x z) / f pivot)
  let second : Fin d → ℂ :=
    fun z => embedding (f (Fin.snoc y z) / f pivot)
  have hrow := hf.normalizedRows_proportional_or_orthogonal
    P L hfinite embedding pivot hpivot x y
  rcases hrow with ⟨scalar, hscalar, hprop⟩ | hphase
  · left
    refine ⟨scalar, hscalar, ?_⟩
    intro colour
    rw [hvalue (Fin.snoc x colour),
      hvalue (Fin.snoc y colour)]
    have h := hprop colour
    change first colour = scalar * second colour at h
    change scale * first colour =
      scalar * (scale * second colour)
    rw [h]
    ring
  · right
    have hphaseEmbedded := hf.phaseGramKernel_embedded
      P L hfinite embedding pivot hpivot x y
    rw [hphase, map_zero] at hphaseEmbedded
    have hpivotScale :
        embedding (f pivot ^ rootExponentOfPresentation P) ≠ 0 :=
      (map_ne_zero embedding).mpr
        (pow_ne_zero _ hpivot)
    have hnormalized :
        (∑ z : Fin d,
          first z * star (second z)) = 0 := by
      have hzero :
          (∑ z : Fin d,
            star (second z) * first z) = 0 := by
        apply (mul_eq_zero.mp hphaseEmbedded.symm).resolve_left
        exact hpivotScale
      simpa only [mul_comm] using hzero
    have hinner :
        (∑ z : Fin d,
          purified (Fin.snoc x z) *
            star (purified (Fin.snoc y z))) = 0 := by
      calc
        (∑ z : Fin d,
            purified (Fin.snoc x z) *
              star (purified (Fin.snoc y z))) =
          (scale * star scale) *
            (∑ z : Fin d,
              first z * star (second z)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          rw [hvalue (Fin.snoc x z),
            hvalue (Fin.snoc y z)]
          change (scale * first z) *
            star (scale * second z) =
            (scale * star scale) *
              (first z * star (second z))
          rw [star_mul]
          ring
        _ = 0 := by rw [hnormalized, mul_zero]
    have huniform (z : Fin d)
        (hz : purified (Fin.snoc x z) ≠ 0) :
        ‖purified (Fin.snoc x z)‖ = ‖scale‖ := by
      have hfz :=
        (rootPhaseRescaling_nonzero_iff
          P embedding f purified
          ⟨pivot, hpivot, scale, hscale, hvalue⟩
          (Fin.snoc x z)).mp hz
      rw [hvalue, norm_mul,
        hf.normalizedEntry_complexNorm
          P L hfinite embedding pivot hpivot
          (Fin.snoc x z)]
      simp [hfz]
    exact complexBlockOrthogonal_of_uniformNorm_of_inner_zero
      (fun z => purified (Fin.snoc x z))
      (fun z => purified (Fin.snoc y z))
      ‖scale‖ huniform hinner

end SymPlGH.Problem
