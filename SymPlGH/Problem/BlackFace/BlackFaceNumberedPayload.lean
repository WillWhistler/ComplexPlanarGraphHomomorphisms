module

public import SymPlGH.Problem.BlackFace.BlackFaceNumberedStep
public import SymPlGH.Problem.BlackFace.BlackFaceGraftPayload
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedRecovery
public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbedding
public import SymPlGH.Source.CanonicalRotationOrbitClass
public import SymPlGH.Source.CanonicalMapPermutations
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Source.Permutation.PermutationWalk
/-!
# Exact payload replay for one numbered graft step

The recovered source words are the literal payloads of the previous
diagram. Physical insertion preserves those payloads at the old dart
addresses; newly inserted coupon labels occupy only the new part.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram

/-- Literal preservation of a diagram's original low-address payloads. -/
def CopiesDartWords (old next : FacePatchCode) : Prop :=
  ∀ (kept : old.shape.flag_count ≤ next.shape.flag_count) (dart : Fin old.shape.flag_count),
    facePatchDartWord next (dart.castLE kept) = facePatchDartWord old dart

/-- Copying dart words composes along two graft steps. -/
theorem CopiesDartWords.comp {first middle last : FacePatchCode}
    (before : first.shape.flag_count ≤ middle.shape.flag_count)
    (after : middle.shape.flag_count ≤ last.shape.flag_count)
    (left : CopiesDartWords first middle) (right : CopiesDartWords middle last) :
    CopiesDartWords first last := by
  intro kept dart
  exact (right after (dart.castLE before)).trans (left before dart)

variable {K : Type} [Zero K] {d : ℕ}
variable (product : (Fin 3 → Domain d) → K) (trace : (Fin 1 → Domain d) → K)
variable (product_word traceWord : FaceHostWord)

/-- Raw labelled insertion seen by the addressed step. -/
def numberedFaceGraftInput (request : FaceGraftAddress) : NumberedFaceGraftInput :=
  decoratedFaceProductGraftInput product trace product_word traceWord (recoverFaceGraftInput request)

end SymPlGH.Record
