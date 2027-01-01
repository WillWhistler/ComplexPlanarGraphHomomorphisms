module

public import SymPlGH.Source.Map.MapFaceSpokeExpansion

/-!
# Every expanded site retains a spoke

A checkerboard changes colour across each original edge, so it also
changes colour across every original site rotation arrow. From an
original dart the expanded rotation reaches a site-side spoke in
at most two steps. This covers sites after all positive edges are
removed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

variable {A : Type} (bit : A → Bool)
variable (face : Equiv.Perm A) (constant : ∀ d, bit (face d) = bit d)
variable (pair rotate : Equiv.Perm A)

include constant in
private theorem rotation_colour_flip (involutive : Function.Involutive pair)
    (oldFace : face = pair.trans rotate) (opposite : ∀ d, bit (pair d) = !bit d)
    (d : A) : bit (rotate d) = !bit d := by
  have colour := constant (pair d)
  have next : face (pair d) = rotate d := by
    rw [oldFace]
    change rotate (pair (pair d)) = _
    rw [involutive]
  rw [next,opposite] at colour
  exact colour

/-- The two spoke ends survive at every black corner. Their
existence below is independent of which old edges are retained. -/
theorem faceSpokeRotation_coveredBySpokes
    (involutive : Function.Involutive pair) (oldFace : face = pair.trans rotate)
    (opposite : ∀ d, bit (pair d) = !bit d)
    (keep : FaceSpokeDart bit → Prop)
    (spokes : ∀ s : FaceDartOfColour bit true, ∀ side, keep (.inr (s,side))) :
    ∀ d, ∃ e : {e // keep e}, (faceSpokeRotation bit face constant pair).SameCycle d e.val := by
  let turn := faceSpokeRotation bit face constant pair
  have move (x y : FaceSpokeDart bit) (h : turn x = y) : turn.SameCycle x y :=
    ⟨1,by simpa only [zpow_one] using h⟩
  intro d
  rcases d with d | ⟨d,endSide⟩
  · have step := faceSpokeRotation_atOld bit face constant pair rotate involutive oldFace d
    by_cases dark : bit (rotate d) = true
    · let corner : FaceDartOfColour bit true := ⟨rotate d,dark⟩
      rw [dite_eq_left dark] at step
      exact ⟨⟨.inr (corner,false),spokes corner false⟩,move _ _ step⟩
    · rw [dite_eq_right dark] at step
      have nextBlack : bit (rotate (rotate d)) = true := by
        rw [rotation_colour_flip bit face constant pair rotate involutive oldFace opposite,
          Bool.eq_false_of_not_eq_true dark]
        rfl
      let corner : FaceDartOfColour bit true := ⟨rotate (rotate d),nextBlack⟩
      have next := faceSpokeRotation_atOld bit face constant pair rotate involutive oldFace (rotate d)
      rw [dite_eq_left nextBlack] at next
      exact ⟨⟨.inr (corner,false),spokes corner false⟩,(move _ _ step).trans (move _ _ next)⟩
  · exact ⟨⟨.inr (d,endSide),spokes d endSide⟩,Equiv.Perm.SameCycle.refl _ _⟩

end SymPlGH.Source
