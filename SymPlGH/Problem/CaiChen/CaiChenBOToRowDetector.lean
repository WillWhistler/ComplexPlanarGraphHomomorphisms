module

public import SymPlGH.Problem.CaiChen.CaiChenPoweredRowPhase

/-!
# Block-orthogonality resources for the row detector

The singleton prime purification supplies the block equations and
the generated positive powers supply a bounded row alternative.
Together they give the phase certificates consumed by the actual
row-equivalence detector. The two resources are stated separately so
that their connection to global jointly purified Block Orthogonality
can be proved at the language level.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d n : ℕ}

/-- The singleton prime-purified table is block-rank one, and every
row pair is proportional or block-orthogonal. -/
def HasPrimePurifiedSingletonBO
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K) : Prop :=
  ∃ pure : P.K → ℂ,
    IsPrimeGroupPurification P
      (presentationComplexEmbedding P)
      (fun _ : Unit => n) (singletonRowFamily f) pure ∧
    MagnitudeRowsBlockRankOne
      (fun assignment => pure (f assignment)) ∧
    ∀ left right : Fin n → Fin d,
      NonzeroRowProportional
          (fun colour => pure (f (Fin.snoc left colour)))
          (fun colour => pure (f (Fin.snoc right colour))) ∨
        ComplexBlockOrthogonal
          (fun colour => pure (f (Fin.snoc left colour)))
          (fun colour => pure (f (Fin.snoc right colour)))

/-- Every bounded positive entrywise power of the original table has
the row alternative in the fixed complex embedding. This follows
from global BO only after the powered-table and original-versus-pure
comparison theorems have been supplied. -/
def HasPoweredEmbeddedBO
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K) : Prop :=
  ∀ power : ℕ, 0 < power → power ≤ d →
    ∀ left right : Fin n → Fin d,
      NonzeroRowProportional
          (fun colour => presentationComplexEmbedding P
            (f (Fin.snoc left colour)) ^ power)
          (fun colour => presentationComplexEmbedding P
            (f (Fin.snoc right colour)) ^ power) ∨
        ComplexBlockOrthogonal
          (fun colour => presentationComplexEmbedding P
            (f (Fin.snoc left colour)) ^ power)
          (fun colour => presentationComplexEmbedding P
            (f (Fin.snoc right colour)) ^ power)

private theorem ray_eq_of_nonzeroRowProportional
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (left right : Fin n → Fin d)
    (hprop : NonzeroRowProportional
      (fun colour => f (Fin.snoc left colour))
      (fun colour => f (Fin.snoc right colour))) :
    projectiveRay P.K (nonplanarRowVector f left) =
      projectiveRay P.K (nonplanarRowVector f right) := by
  obtain ⟨scalar, hscalar, hpoint⟩ := hprop
  have hvector : nonplanarRowVector f right =
      scalar • nonplanarRowVector f left := by
    funext colour
    simpa only [nonplanarRowVector, Pi.smul_apply,
      smul_eq_mul] using hpoint colour
  rw [hvector, projectiveRay_smul_nonzero P.K scalar hscalar]

/-- The two stated Block Orthogonality resources produce a phase
certificate for every overlapping independent ordered row pair. -/
theorem hasIndependentPhaseCertificates_of_primeAndPoweredBO
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hprime : HasPrimePurifiedSingletonBO P f)
    (hpowered : HasPoweredEmbeddedBO P f) :
    HasIndependentRowDetectorPhaseCertificates
      P f (CaiChen.rowDetectorStep d) := by
  obtain ⟨pure, hpure, hblock, hrows⟩ := hprime
  intro left right hneq hover
  obtain ⟨colour, hcolour⟩ := hover
  have hoverlap : ∃ colour : Fin d,
      f (Fin.snoc left colour) ≠ 0 ∧
        f (Fin.snoc right colour) ≠ 0 := by
    exact ⟨colour,
      (mem_nonplanarRowSupport f left colour).mp
        (Finset.mem_inter.mp hcolour).1,
      (mem_nonplanarRowSupport f right colour).mp
        (Finset.mem_inter.mp hcolour).2⟩
  have hsameZero := primePurified_sameZero_of_blockRankOne_overlap
    P f pure hpure left right hblock hoverlap
  have hindependent : ¬ NonzeroRowProportional
      (fun colour => f (Fin.snoc left colour))
      (fun colour => f (Fin.snoc right colour)) := by
    intro hprop
    exact hneq (ray_eq_of_nonzeroRowProportional
      P f left right hprop)
  have hpoweredRows (power : ℕ) (hpositive : 0 < power)
      (hbound : power ≤ d) :
      (∃ scalar : ℂ,
        ∀ colour : Fin d,
          presentationComplexEmbedding P
              (f (Fin.snoc right colour)) ^ power =
            scalar *
              presentationComplexEmbedding P
                (f (Fin.snoc left colour)) ^ power) ∨
      ComplexBlockOrthogonal
        (fun colour => presentationComplexEmbedding P
          (f (Fin.snoc left colour)) ^ power)
        (fun colour => presentationComplexEmbedding P
          (f (Fin.snoc right colour)) ^ power) := by
    rcases hpowered power hpositive hbound left right with
      ⟨scalar, _, hscalar⟩ | horth
    · exact Or.inl ⟨scalar, hscalar⟩
    · exact Or.inr horth
  exact independentRowPhaseCertificate_of_poweredBlockOrthogonality
    P f pure hpure left right hblock hoverlap
      hsameZero hindependent (hrows left right) hpoweredRows

/-- Under these two BO resources, an actual generated table has an
actual generated PP support presentation of its nonzero row-ray
relation. -/
theorem NonplanarRealizable.nonzeroRowRayRelation_pp_of_primeAndPoweredBO
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (hprime : HasPrimePurifiedSingletonBO P f)
    (hpowered : HasPoweredEmbeddedBO P f) :
    NonplanarPPRelation P L (n + n)
      (NonplanarNonzeroRowRayRelation P f) := by
  exact hf.nonzeroRowRayRelation_pp_of_phaseCertificates
    P L (CaiChen.rowDetectorStep d)
      (CaiChen.rowDetectorStep_pos d)
      (hasIndependentPhaseCertificates_of_primeAndPoweredBO
        P f hprime hpowered)

end SymPlGH.Problem
