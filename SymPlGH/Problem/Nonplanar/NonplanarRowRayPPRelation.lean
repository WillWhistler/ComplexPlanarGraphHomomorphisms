module

public import SymPlGH.Problem.Nonplanar.NonplanarRowRays
public import SymPlGH.Problem.Nonplanar.NonplanarPPClosure
public import SymPlGH.Problem.Nonplanar.NonplanarFiniteTypeStructuralCertificate

/-!
# The projective row relation is a PP support relation

The phase Gram kernel is an actual realizable function. Under finite
type, its nonzero entries are exactly pairs of nonzero projectively
equal rows. Consequently the row-equivalence relation needed by the
Cai–Chen witness construction lies in the proved PP-support closure.
This is a semantic theorem; it does not construct a costed witness
algorithm or row classifier.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {d n : ℕ}

/-- Pairs of prefixes whose final-coordinate rows lie on the same
nonzero projective ray. The first nonzero condition excludes the zero
ray, which has no Cai–Chen row class. -/
def NonplanarNonzeroRowRayRelation
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (assignment : Fin (n + n) → Fin d) : Prop :=
  let left := assignment ∘ Fin.castAdd n
  let right := assignment ∘ Fin.natAdd n
  nonplanarRowVector f left ≠ 0 ∧
    projectiveRay P.K (nonplanarRowVector f left) =
      projectiveRay P.K (nonplanarRowVector f right)

/-- Finite type realizes the nonzero projective row relation as the
support of the phase Gram kernel. In particular it belongs to the
primitive-positive support closure used by the common Mal'tsev table. -/
theorem NonplanarRealizable.nonzeroRowRayRelation_pp
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f) :
    NonplanarPPRelation P L (n + n)
      (NonplanarNonzeroRowRayRelation P f) := by
  let phase := nonplanarCrossGramKernel f
    (fun a => f a ^ (rootExponentOfPresentation P - 1))
  have hphase : NonplanarRealizable L (n + n) phase :=
    hf.phase_gram_kernel P L
  apply (NonplanarPPRelation.support hphase).congr P L
  intro assignment
  let left : Fin n → Fin d := assignment ∘ Fin.castAdd n
  let right : Fin n → Fin d := assignment ∘ Fin.natAdd n
  have hsplit : Fin.append left right = assignment :=
    Fin.append_castAdd_natAdd
  change phase assignment ≠ 0 ↔
    NonplanarNonzeroRowRayRelation P f assignment
  rw [← hsplit]
  have hleftSplit :
      Fin.append left right ∘ Fin.castAdd n = left := by
    funext i
    exact Fin.append_left left right i
  have hrightSplit :
      Fin.append left right ∘ Fin.natAdd n = right := by
    funext i
    exact Fin.append_right left right i
  simp only [NonplanarNonzeroRowRayRelation,
    hleftSplit, hrightSplit]
  constructor
  · intro hnonzero
    obtain ⟨colour, hleft, _⟩ :=
      phaseGram_nonzero_common_support P f left right hnonzero
    have hrow : nonplanarRowVector f left ≠ 0 := by
      intro hzero
      exact hleft (congrFun hzero colour)
    exact ⟨hrow,
      hf.phaseGram_nonzero_ray_eq P L hfinite
        (presentationComplexEmbedding P) left right hnonzero⟩
  · rintro ⟨hrow, hray⟩
    exact hf.phaseGram_nonzero_of_ray_eq P L hfinite
      left right hrow hray

end SymPlGH.Problem
