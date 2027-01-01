module

public import SymPlGH.Problem.Nonplanar.NonplanarTypePartitionKernel
public import SymPlGH.Core.ProjectiveFrame

/-!
# Projective row classes detected by the phase Gram kernel

For nonzero rows, the phase Gram entry is nonzero exactly when their
projective rays agree. The forward direction uses the corrected
two-Gram rigidity theorem and reflects proportionality through a field
embedding into the complex numbers. The reverse direction is the
direct diagonal phase-Gram calculation.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators
open scoped Classical

variable {d n : ℕ}

/-- A row of a nonplanar function as a vector indexed by its last
domain colour. -/
def nonplanarRowVector
    {K : Type*} [Field K]
    (f : (Fin (n + 1) → Fin d) → K)
    (row : Fin n → Fin d) : Fin d → K :=
  fun colour => f (Fin.snoc row colour)

/-- Complex proportionality of two field-valued finite vectors lifts
back to proportionality over the source field when the second vector
has a nonzero entry. -/
theorem proportional_reflect_complexEmbedding
    {K ι : Type*} [Field K]
    (embedding : K →+* ℂ)
    (first second : ι → K)
    (index : ι) (hsecond : second index ≠ 0)
    (scalar : ℂ) (hscalar : scalar ≠ 0)
    (hproportional : ∀ i,
      embedding (first i) = scalar * embedding (second i)) :
    ∃ c : K, c ≠ 0 ∧ ∀ i, first i = c * second i := by
  let c : K := first index / second index
  have hsecondComplex : embedding (second index) ≠ 0 :=
    (map_ne_zero embedding).mpr hsecond
  have hcImage : embedding c = scalar := by
    change embedding (first index / second index) = scalar
    rw [map_div₀, hproportional index]
    field_simp
  have hc : c ≠ 0 := by
    intro hzero
    have : embedding c = 0 := by simp [hzero]
    exact hscalar (hcImage.symm.trans this)
  refine ⟨c, hc, ?_⟩
  intro i
  apply embedding.injective
  rw [map_mul, hcImage]
  exact hproportional i

/-- One nonzero phase Gram entry supplies a common supported colour
for its two rows. -/
theorem phaseGram_nonzero_common_support
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (x y : Fin n → Fin d)
    (hphase : nonplanarCrossGramKernel f
      (fun a => f a ^ (rootExponentOfPresentation P - 1))
      (Fin.append x y) ≠ 0) :
    ∃ colour : Fin d,
      f (Fin.snoc x colour) ≠ 0 ∧
      f (Fin.snoc y colour) ≠ 0 := by
  have hnot : ¬ Disjoint (nonplanarRowSupport f x)
      (nonplanarRowSupport f y) := by
    intro hdisjoint
    exact hphase
      (phaseGramKernel_eq_zero_of_disjoint P f x y hdisjoint)
  obtain ⟨colour, hx, hy⟩ := Finset.not_disjoint_iff.mp hnot
  exact ⟨colour,
    (mem_nonplanarRowSupport f x colour).mp hx,
    (mem_nonplanarRowSupport f y colour).mp hy⟩

/-- A nonzero phase Gram entry forces equality of the two source-field
projective row rays. -/
theorem NonplanarRealizable.phaseGram_nonzero_ray_eq
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (x y : Fin n → Fin d)
    (hphase : nonplanarCrossGramKernel f
      (fun a => f a ^ (rootExponentOfPresentation P - 1))
      (Fin.append x y) ≠ 0) :
    projectiveRay P.K (nonplanarRowVector f x) =
      projectiveRay P.K (nonplanarRowVector f y) := by
  obtain ⟨colour, hx, hy⟩ :=
    phaseGram_nonzero_common_support P f x y hphase
  let pivot : Fin (n + 1) → Fin d := Fin.snoc x colour
  obtain ⟨complexScalar, hcomplexScalar, hnormalized⟩ :=
    (hf.normalizedRows_proportional_or_orthogonal
      P L hfinite embedding pivot hx x y).resolve_right hphase
  let first : Fin d → P.K :=
    fun z => f (Fin.snoc x z) / f pivot
  let second : Fin d → P.K :=
    fun z => f (Fin.snoc y z) / f pivot
  have hsecond : second colour ≠ 0 :=
    div_ne_zero hy hx
  obtain ⟨scalar, hscalar, hrows⟩ :=
    proportional_reflect_complexEmbedding embedding
      first second colour hsecond complexScalar
      hcomplexScalar hnormalized
  have hraw (z : Fin d) :
      f (Fin.snoc x z) = scalar * f (Fin.snoc y z) := by
    have h := hrows z
    change f (Fin.snoc x z) / f pivot =
      scalar * (f (Fin.snoc y z) / f pivot) at h
    have hpivot : f pivot ≠ 0 := hx
    field_simp [hpivot] at h
    exact h
  have hvector : nonplanarRowVector f x =
      scalar • nonplanarRowVector f y := by
    funext z
    simpa only [nonplanarRowVector, Pi.smul_apply,
      smul_eq_mul] using hraw z
  rw [hvector]
  exact projectiveRay_smul_nonzero P.K scalar hscalar
    (nonplanarRowVector f y)

/-- Equal rays of nonzero rows give a nonzero phase Gram entry. -/
theorem NonplanarRealizable.phaseGram_nonzero_of_ray_eq
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (x y : Fin n → Fin d)
    (hx : nonplanarRowVector f x ≠ 0)
    (hray : projectiveRay P.K (nonplanarRowVector f x) =
      projectiveRay P.K (nonplanarRowVector f y)) :
    nonplanarCrossGramKernel f
      (fun a => f a ^ (rootExponentOfPresentation P - 1))
      (Fin.append x y) ≠ 0 := by
  obtain ⟨unit, hunit⟩ :=
    (projectiveRay_eq_iff P.K
      (nonplanarRowVector f x)
      (nonplanarRowVector f y)).mp hray
  let scalar : P.K := unit
  have hscalar : scalar ≠ 0 := Units.ne_zero unit
  have hpoint (z : Fin d) :
      f (Fin.snoc y z) = scalar * f (Fin.snoc x z) := by
    have h := congrFun hunit z
    simpa only [nonplanarRowVector, Units.smul_def,
      Pi.smul_apply, smul_eq_mul] using h.symm
  have hentry : ∃ z : Fin d, f (Fin.snoc x z) ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    funext z
    exact h z
  obtain ⟨colour, hcolour⟩ := hentry
  have hdiag := hf.phaseGram_diagonal_nonzero
    (front := n) (suffix := 0)
    P L hfinite x colour hcolour
  have hphaseEq :
      nonplanarCrossGramKernel f
        (fun a => f a ^ (rootExponentOfPresentation P - 1))
        (Fin.append x y) =
      scalar ^ (rootExponentOfPresentation P - 1) *
        nonplanarCrossGramKernel f
          (fun a => f a ^ (rootExponentOfPresentation P - 1))
          (Fin.append x x) := by
    rw [nonplanarCrossGramKernel_append,
      nonplanarCrossGramKernel_append]
    calc
      (∑ z : Fin d,
        f (Fin.snoc x z) *
          f (Fin.snoc y z) ^
            (rootExponentOfPresentation P - 1)) =
        ∑ z : Fin d,
          scalar ^ (rootExponentOfPresentation P - 1) *
            (f (Fin.snoc x z) *
              f (Fin.snoc x z) ^
                (rootExponentOfPresentation P - 1)) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [hpoint z, mul_pow]
        ring
      _ = _ := by rw [Finset.mul_sum]
  rw [hphaseEq]
  exact mul_ne_zero (pow_ne_zero _ hscalar) hdiag

end SymPlGH.Problem
