module

public import SymPlGH.Source.Map.MapFaceSpokeEuler

/-!
# Components of the black-face spoke graph

Every new spoke end reaches its original site. The rotation at
a face centre traverses the original face's component. Projecting
back to original darts and lifting their paths therefore induces
an equivalence of components.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open Permutation

variable {A : Type} (bit : A → Bool)
variable (face : Equiv.Perm A) (constant : ∀ d, bit (face d) = bit d)
variable (pair rotate : Equiv.Perm A)

abbrev MapFaceSpokeComponents.oldSystem := eulerComponentSystem rotate pair
open MapFaceSpokeComponents
abbrev MapFaceSpokeComponents.newSystem := eulerComponentSystem
  (faceSpokeRotation bit face constant pair) (faceSpokePair bit pair)

def MapFaceSpokeComponents.originalDart : FaceSpokeDart bit → A
  | .inl d => d
  | .inr (d,_) => d.val

/-- The original and expanded maps have the very same generated
components after forgetting each spoke's endpoint tag. -/
def faceSpokeComponentEquiv (involutive : Function.Involutive pair) (oldFace : face = pair.trans rotate) :
    (newSystem bit face constant pair).ComponentQuotient ≃ (oldSystem pair rotate).ComponentQuotient := by
  let before := oldSystem pair rotate
  let after := newSystem bit face constant pair
  let original := originalDart bit
  let keep : A → FaceSpokeDart bit := Sum.inl
  have around (d : A) : before.Connected d (face d) := by
    have next : face d = rotate (pair d) := congrFun (congrArg Equiv.toFun oldFace) d
    rw [next]
    exact Relation.EqvGen.trans _ (pair d) _
      (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl))
  have intoSite (d : FaceDartOfColour bit true) :
      after.Connected (.inr (d,false)) (.inl d.val) :=
    Relation.EqvGen.rel _ _ (Or.inl (faceSpokeRotation_afterSite bit face constant pair d))
  have forward (d e : FaceSpokeDart bit) (step : after.Step d e) :
      before.Connected (original d) (original e) := by
    rcases step with moved | across
    · change faceSpokeRotation bit face constant pair d = e at moved
      subst e
      rcases d with d | ⟨d,side⟩
      · rw [faceSpokeRotation_atOld bit face constant pair rotate involutive oldFace]
        split
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · cases side
        · rw [faceSpokeRotation_afterSite]
          exact Relation.EqvGen.refl _
        · rw [faceSpokeRotation_atCentre]
          change before.Connected d.val (face.symm d.val)
          have path := around (face.symm d.val)
          rw [face.apply_symm_apply] at path
          exact Relation.EqvGen.symm _ _ path
    · change faceSpokePair bit pair d = e at across
      subst e
      rcases d with d | ⟨d,side⟩
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · cases side <;> exact Relation.EqvGen.refl _
  have backward (d e : A) (step : before.Step d e) : after.Connected (keep d) (keep e) := by
    rcases step with moved | across
    · change rotate d = e at moved
      subst e
      have read := faceSpokeRotation_atOld bit face constant pair rotate involutive oldFace d
      by_cases dark : bit (rotate d) = true
      · rw [dite_eq_left dark] at read
        let corner : FaceDartOfColour bit true := ⟨rotate d,dark⟩
        have first : after.Step (keep d) (.inr (corner,false)) := Or.inl read
        exact Relation.EqvGen.trans _ (.inr (corner,false)) _
          (Relation.EqvGen.rel _ _ first) (intoSite corner)
      · rw [dite_eq_right dark] at read
        exact Relation.EqvGen.rel _ _ (Or.inl read)
    · change pair d = e at across
      subst e
      exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  refine
    { toFun := Quotient.lift (fun d => ⟦original d⟧)
        (fun _ _ h => Quotient.sound (eqvGen_map_of_rel original forward h))
      invFun := Quotient.lift (fun d => ⟦keep d⟧)
        (fun _ _ h => Quotient.sound (eqvGen_map_of_rel keep backward h))
      left_inv := ?_
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }
  intro orbit
  refine Quotient.inductionOn orbit (fun d => ?_)
  rcases d with d | ⟨d,side⟩
  · rfl
  · apply Quotient.sound
    apply Relation.EqvGen.symm
    cases side
    · exact intoSite d
    · apply Relation.EqvGen.trans _ (.inr (d,false)) _
      · apply Relation.EqvGen.rel
        right
        change faceSpokePair bit pair (.inr (d,true)) = .inr (d,false)
        simp [faceSpokePair]
      · exact intoSite d

end SymPlGH.Source
