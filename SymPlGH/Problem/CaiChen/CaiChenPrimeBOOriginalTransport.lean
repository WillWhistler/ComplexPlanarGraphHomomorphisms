module

public import SymPlGH.Problem.CaiChen.CaiChenBOToRowDetector

/-!
# Transporting prime-purified Block Orthogonality to the original table

Prime purification refines the original magnitude classes, preserves
ordinary row dependence, and transfers each rooted Hermitian block
equation. Consequently the purified row alternative implies the same
row alternative in the original complex embedding. Applying this to
positive entrywise powers supplies the powered resource of the row
detector.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d n : ℕ}

/-- Prime purified block orthogonality in terms of the original rows. -/
theorem primePurifiedSingletonBO_originalRowAlternative
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hprime : HasPrimePurifiedSingletonBO P f)
    (left right : Fin n → Fin d) :
    NonzeroRowProportional
        (fun colour => presentationComplexEmbedding P
          (f (Fin.snoc left colour)))
        (fun colour => presentationComplexEmbedding P
          (f (Fin.snoc right colour))) ∨
      ComplexBlockOrthogonal
        (fun colour => presentationComplexEmbedding P
          (f (Fin.snoc left colour)))
        (fun colour => presentationComplexEmbedding P
          (f (Fin.snoc right colour))) := by
  obtain ⟨pure, hpure, hblock, hrows⟩ := hprime
  rcases hrows left right with hprop | horth
  · left
    let originalLeft : Fin d → P.K :=
      fun colour => f (Fin.snoc left colour)
    let originalRight : Fin d → P.K :=
      fun colour => f (Fin.snoc right colour)
    let purifiedLeft : Fin d → ℂ :=
      fun colour => pure (f (Fin.snoc left colour))
    let purifiedRight : Fin d → ℂ :=
      fun colour => pure (f (Fin.snoc right colour))
    have hleftIff : purifiedLeft ≠ 0 ↔ originalLeft ≠ 0 :=
      primePurified_row_nonzero_iff
        P (presentationComplexEmbedding P) f pure hpure left
    have hrightIff : purifiedRight ≠ 0 ↔ originalRight ≠ 0 :=
      primePurified_row_nonzero_iff
        P (presentationComplexEmbedding P) f pure hpure right
    have hsourceNonzero : originalLeft ≠ 0 ↔ originalRight ≠ 0 :=
      hleftIff.symm.trans
        ((NonzeroRowProportional.nonzero_iff
          purifiedLeft purifiedRight hprop).trans hrightIff)
    by_cases hleft : originalLeft ≠ 0
    · have hright := hsourceNonzero.mp hleft
      obtain ⟨scalar, hscalar, hpoint⟩ :=
        (primePurified_nonzeroRowProportional_iff
          P (presentationComplexEmbedding P) f pure hpure
          left right hleft hright).mpr hprop
      refine ⟨presentationComplexEmbedding P scalar,
        (map_ne_zero (presentationComplexEmbedding P)).mpr
          hscalar, ?_⟩
      intro colour
      have hpoint' := hpoint colour
      change f (Fin.snoc right colour) =
        scalar * f (Fin.snoc left colour) at hpoint'
      change presentationComplexEmbedding P
          (f (Fin.snoc right colour)) =
        presentationComplexEmbedding P scalar *
          presentationComplexEmbedding P
            (f (Fin.snoc left colour))
      rw [hpoint', map_mul]
    · have hleftZero : originalLeft = 0 := by
        simpa using hleft
      have hrightZero : originalRight = 0 := by
        simpa using
          (fun hright : originalRight ≠ 0 =>
            hleft (hsourceNonzero.mpr hright))
      refine ⟨1, one_ne_zero, ?_⟩
      intro colour
      simp [originalLeft, originalRight,
        congrFun hleftZero colour,
        congrFun hrightZero colour]
  · right
    by_cases hoverlap : ∃ colour : Fin d,
        f (Fin.snoc left colour) ≠ 0 ∧
          f (Fin.snoc right colour) ≠ 0
    · exact primePurified_blockOrthogonal_implies_original
        P f pure hpure left right hblock hoverlap horth
    · intro level _
      apply Finset.sum_eq_zero
      intro colour _
      by_cases hleft : f (Fin.snoc left colour) = 0
      · simp [hleft]
      · have hright : f (Fin.snoc right colour) = 0 := by
          by_contra hz
          exact hoverlap ⟨colour, hleft, hz⟩
        simp [hright]

/-- Prime-purified Block Orthogonality of every bounded positive
entrywise power yields the original powered-row alternative needed
by the detector. -/
theorem hasPoweredEmbeddedBO_of_primePurifiedPowers
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hpowers : ∀ power : ℕ, 0 < power → power ≤ d →
      HasPrimePurifiedSingletonBO P
        (fun assignment => f assignment ^ power)) :
    HasPoweredEmbeddedBO P f := by
  intro power hpositive hbound left right
  have hrow := primePurifiedSingletonBO_originalRowAlternative
    P (fun assignment => f assignment ^ power)
      (hpowers power hpositive hbound) left right
  simpa only [map_pow] using hrow

/-- Every actual generated table, in every positive arity, has a
prime-purified singleton BO witness. The comparison with the jointly
purified language condition is a separate finite-family theorem. -/
def HasPrimePurifiedGlobalBO
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) : Prop :=
  ∀ (arity : ℕ)
      (f : (Fin (arity + 1) → Fin d) → P.K),
    NonplanarRealizable L (arity + 1) f →
      HasPrimePurifiedSingletonBO P f

/-- Prime-purified BO on every generated table supplies all powered
row tests because entrywise powers are generated tables. The actual
detector then realizes the nonzero row-ray relation as a PP support. -/
theorem NonplanarRealizable.nonzeroRowRayRelation_pp_of_primeGlobalBO
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPrimePurifiedGlobalBO P L)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f) :
    NonplanarPPRelation P L (n + n)
      (NonplanarNonzeroRowRayRelation P f) := by
  have hprime : HasPrimePurifiedSingletonBO P f :=
    hBO n f hf
  have hpowers (power : ℕ) (_ : 0 < power)
      (_ : power ≤ d) :
      HasPrimePurifiedSingletonBO P
        (fun assignment => f assignment ^ power) :=
    hBO n _ (hf.pointwisePow L power)
  exact hf.nonzeroRowRayRelation_pp_of_primeAndPoweredBO
    P L hprime
      (hasPoweredEmbeddedBO_of_primePurifiedPowers
        P f hpowers)

end SymPlGH.Problem
