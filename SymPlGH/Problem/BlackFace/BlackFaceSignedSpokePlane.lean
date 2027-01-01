module

public import SymPlGH.Problem.BlackFace.BlackFaceRetainedPlaneTour
public import SymPlGH.Source.Permutation.PermutationSelectedSubdivisionEuler

/-!
# Signed-edge coupons in the public checkerboard map

The retained original flags support the two arms of each signed
coupon. A new flag at each original signed dart is its coupon end.
Spokes keep both of their physical flags and their centre tours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation
open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)

abbrev BlackFaceSignedSpokePlane.map := publicBlockFaceMap input
open BlackFaceSignedSpokePlane

private theorem oldPlanar : (map input).IsPlanar :=
  let old := input.toOrdinaryInput
  old.val.computedMap_isPlanar (Classical.choose old.property) (Classical.choose_spec old.property)

private abbrev oldWell := (oldPlanar input).1
private abbrev colour := computedCheckerboardBit (map input)

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

abbrev BlackFaceSignedSpokePlane.mate := publicRetainedSpokePair input success
abbrev BlackFaceSignedSpokePlane.turn := publicRetainedSpokeRotation input success

/-- Subdivide just the retained old edges, at both original signed
dart addresses. A black face spoke is already a single wire. -/
def publicRetainedSignedDart (d : PublicRetainedSpokeDart input success) : Bool :=
  match d.val with
  | .inl _ => true
  | .inr _ => false

/-- A dart and its mate have the same retained signed dart. -/
theorem publicRetainedSignedDart_stable (d : PublicRetainedSpokeDart input success) :
    publicRetainedSignedDart input success (mate input success d) = publicRetainedSignedDart input success d := by
  rcases d with ⟨d,hd⟩
  cases d with
  | inl d => rfl
  | inr spoke => rcases spoke with ⟨corner,side⟩; cases side <;> rfl

theorem BlackFaceSignedSpokePlane.mate_involutive : Function.Involutive (mate input success) := by
  intro d
  apply Subtype.ext
  exact faceSpokePair_involutive (colour input) ((map input).pairingPermutation (oldWell input))
    (oldWell input).2.1 d.val

private theorem mate_fixedFree (d : PublicRetainedSpokeDart input success) :
    mate input success d ≠ d :=
  fun equal => faceSpokePair_fixedPointFree (colour input) ((map input).pairingPermutation (oldWell input))
    ((map input).pairingPermutation_ne (oldWell input)) d.val (congrArg Subtype.val equal)

/-- Each actual end is an old retained flag or the coupon-side
end at one retained original signed dart. -/
abbrev PublicCheckerboardDart := SubdividedDart (publicRetainedSignedDart input success)

/-- The rotation of the public checkerboard darts. -/
def publicCheckerboardRotation : Equiv.Perm (PublicCheckerboardDart input success) :=
  selectedSubdivisionRotation (publicRetainedSignedDart input success) (mate input success)
    (publicRetainedSignedDart_stable input success) (turn input success)

/-- The pairing of the public checkerboard darts. -/
def publicCheckerboardPair : Equiv.Perm (PublicCheckerboardDart input success) :=
  selectedSubdivisionMate (publicRetainedSignedDart input success) (mate input success)
    (publicRetainedSignedDart_stable input success) (mate_involutive input success)

/-- The checkerboard pairing is an involution. -/
theorem publicCheckerboardPair_involutive : Function.Involutive (publicCheckerboardPair input success) :=
  selectedSubdivisionMate_involutive _ _ _ _

/-- The checkerboard pairing has no fixed points. -/
theorem publicCheckerboardPair_fixedFree (d : PublicCheckerboardDart input success) :
    publicCheckerboardPair input success d ≠ d :=
  selectedSubdivisionMate_fixedPointFree _ _ _ _ (mate_fixedFree input success) d

/-- The exact closed checkerboard skeleton is plane in each
component after the signed-edge subdivision. -/
theorem publicCheckerboard_euler :
    let R := publicCheckerboardRotation input success
    let Q := publicCheckerboardPair input success
    (orbitCount R : ℤ) + orbitCount (R * Q) -
      (Fintype.card (PublicCheckerboardDart input success) / 2 : ℕ) =
      2 * ((eulerComponentSystem R Q).componentCount : ℤ) := by
  intro R Q
  have value := selectedSubdivision_euler (publicRetainedSignedDart input success) (mate input success)
    (publicRetainedSignedDart_stable input success) (mate_involutive input success) (turn input success)
    (mate_fixedFree input success)
  have components := Nat.card_congr (selectedSubdivisionComponentEquiv (publicRetainedSignedDart input success)
    (mate input success) (publicRetainedSignedDart_stable input success) (mate_involutive input success) (turn input success))
  change (eulerComponentSystem R Q).componentCount =
    (eulerComponentSystem (turn input success) (mate input success)).componentCount at components
  rw [components]
  have source := publicRetainedSpoke_euler input success
  simp only [← card_orbitQuotient] at value source ⊢
  exact value.trans source

/-- Recover the original public occurrence from either end of
an arm or a face spoke. -/
def publicCheckerboardDartOrigin (d : PublicCheckerboardDart input success) : Fin (map input).dartCount :=
  match d with
  | .inl d => publicSpokeOrigin input success d
  | .inr d => publicSpokeOrigin input success d.val

/-- Iterating the inverse checkerboard rotation from a retained spoke start agrees with iterating
    the inverse turn on that spoke start. -/
theorem publicCheckerboard_centreTour (seed : PublicBlackDart input) (position : ℕ) :
    ((publicCheckerboardRotation input success).symm^[position])
        (.inl (publicRetainedSpokeStart input success seed)) =
      .inl (((turn input success).symm^[position]) (publicRetainedSpokeStart input success seed)) := by
  have step (d : PublicRetainedSpokeDart input success) :
      (publicCheckerboardRotation input success).symm (.inl d) =
        .inl ((turn input success).symm d) := rfl
  induction position with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,step,Function.iterate_succ_apply']

end SymPlGH.Record
