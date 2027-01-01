module

public import SymPlGH.Problem.CaiChen.CaiChenRowDetectorDependent

/-!
# One detector exponent for all dependent rows

The finite set of nonzero rows of a fixed table supplies the finite
family of power sums. The progression nonvanishing theorem chooses
one exponent for all of them. The dependent-row factorization then
makes every detector value on a nonzero projective-ray pair nonzero.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators Classical

variable {d n : ℕ}

/-- At a positive power, the zero coordinates of a row contribute
nothing to its power sum. -/
theorem row_powerSum_eq_nonzero_subtype
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (row : Fin n → Fin d)
    (power : ℕ) (hpower : 0 < power) :
    (∑ colour : Fin d,
        f (Fin.snoc row colour) ^ power) =
      ∑ colour : {colour : Fin d //
          f (Fin.snoc row colour) ≠ 0},
        f (Fin.snoc row colour.1) ^ power := by
  classical
  let value : Fin d → P.K :=
    fun colour => f (Fin.snoc row colour)
  let support : Fin d → Prop := fun colour => value colour ≠ 0
  have hfilter :
      (∑ colour : Fin d, value colour ^ power) =
        ∑ colour ∈ Finset.univ.filter support,
          value colour ^ power := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro colour _
    by_cases hzero : value colour = 0
    · simp [hzero, hpower.ne']
    · simp [hzero]
  have hsub := Finset.sum_subtype_eq_sum_filter
    (s := Finset.univ) (p := support)
    (f := fun colour => value colour ^ power)
  rw [hfilter]
  simpa [value, support] using hsub.symm

/-- One exponent on the prescribed progression makes the generated
detector nonzero on every pair of nonzero rows sharing a projective
ray. This proves the positive half of the detector support equality;
the vanishing half requires Block Orthogonality. -/
theorem exists_rowDetectorCandidate_nonzero_on_nonzero_rays
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (step : ℕ) (hstep : 0 < step) :
    ∃ t : ℕ,
      ∀ left right : Fin n → Fin d,
        NonplanarNonzeroRowRayRelation P f
            (Fin.append left right) →
          nonplanarRowDetectorCandidate f
              (CaiChen.rowDetectorPhaseOrder P)
              (1 + step * t)
              (Fin.append left right) ≠ 0 := by
  classical
  let Row := Fin n → Fin d
  let ActiveRow :=
    {row : Row // nonplanarRowVector f row ≠ 0}
  letI : Fintype ActiveRow := Fintype.ofFinite ActiveRow
  let Support : ActiveRow → Type :=
    fun row => {colour : Fin d //
      f (Fin.snoc row.1 colour) ≠ 0}
  letI : ∀ row : ActiveRow, Fintype (Support row) :=
    fun row => Subtype.fintype _
  letI : ∀ row : ActiveRow, Nonempty (Support row) := by
    intro row
    have hsome : ∃ colour : Fin d,
        f (Fin.snoc row.1 colour) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply row.property
      funext colour
      exact hnone colour
    exact ⟨⟨Classical.choose hsome,
      Classical.choose_spec hsome⟩⟩
  let roots : (row : ActiveRow) → Support row → P.K :=
    fun row colour => f (Fin.snoc row.1 colour.1)
  have hroots : ∀ row colour, roots row colour ≠ 0 := by
    intro row colour
    exact colour.property
  obtain ⟨t, _, hsum⟩ :=
    CaiChen.simultaneous_rowDetectorPowerSums_nonzero
      P roots hroots step hstep 0
  refine ⟨t, ?_⟩
  intro left right hrelation
  have hrelation' :
      nonplanarRowVector f left ≠ 0 ∧
        projectiveRay P.K (nonplanarRowVector f left) =
          projectiveRay P.K (nonplanarRowVector f right) := by
    have hleft :
        Fin.append left right ∘ Fin.castAdd n = left := by
      funext i
      exact Fin.append_left left right i
    have hright :
        Fin.append left right ∘ Fin.natAdd n = right := by
      funext i
      exact Fin.append_right left right i
    simpa only [NonplanarNonzeroRowRayRelation,
      hleft, hright] using hrelation
  let row : ActiveRow := ⟨left, hrelation'.1⟩
  have hpositive :=
    CaiChen.rowDetectorCandidate_powers_pos P step t
  have hsumAll :
      (∑ colour : Fin d,
        f (Fin.snoc left colour) ^
          (CaiChen.rowDetectorPhaseOrder P *
            (1 + step * t))) ≠ 0 := by
    rw [row_powerSum_eq_nonzero_subtype
      P f left _ (Nat.mul_pos
        (CaiChen.rowDetectorPhaseOrder_pos P)
        hpositive.2)]
    exact hsum row
  exact nonplanarRowDetectorCandidate_ne_zero_of_ray
    P f left right hrelation'.2
    (CaiChen.rowDetectorPhaseOrder P)
    (1 + step * t) hpositive.1 hsumAll

end SymPlGH.Problem
