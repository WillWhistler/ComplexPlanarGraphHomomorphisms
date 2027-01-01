module

public import SymPlGH.Problem.NativeSeam.NativeSeamCutContraction

/-!
# Retain the exact colours of the same named exterior wires
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open scoped Classical

variable {l r : ℕ} {P : Presentation l r}
  {X Y W V : Type} {XPort : X → Type} {YPort : Y → Type}
  (before : NativeSeamGraph P XPort W) (after : NativeSeamGraph P YPort V)
  (insideBefore : Set W) (insideAfter : Set V)
  (named : {w : W // w ∉ insideBefore} ≃ {v : V // v ∉ insideAfter})
  (sameShore : ∀ w, after.side (named w).val = before.side w.val)

def exteriorWireAtShore (shore : Bool) :
    {w : before.TypedWire shore // w.val ∉ insideBefore} ≃
      {w : after.TypedWire shore // w.val ∉ insideAfter} where
  toFun w :=
    let v := named ⟨w.val.val,w.property⟩
    ⟨⟨v.val,(sameShore ⟨w.val.val,w.property⟩).trans w.val.property⟩,v.property⟩
  invFun w :=
    let v := named.symm ⟨w.val.val,w.property⟩
    ⟨⟨v.val,(sameShore v).symm.trans (by rw [Equiv.apply_symm_apply]; exact w.val.property)⟩,v.property⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    change (named.symm (named ⟨w.val.val,w.property⟩)).val = w.val.val
    exact congrArg (fun p : {x : W // x ∉ insideBefore} => p.val)
      (named.symm_apply_apply ⟨w.val.val,w.property⟩)
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    change (named (named.symm ⟨w.val.val,w.property⟩)).val = w.val.val
    exact congrArg (fun p : {x : V // x ∉ insideAfter} => p.val)
      (named.apply_symm_apply ⟨w.val.val,w.property⟩)

/-- The common physical exterior wire names determine the
two shores' complete colour correspondence. -/
def cutExteriorOfWireNames : before.CutExterior insideBefore ≃ after.CutExterior insideAfter :=
  ((exteriorWireAtShore before after insideBefore insideAfter named sameShore false).arrowCongr (Equiv.refl (Fin l))).prodCongr
    ((exteriorWireAtShore before after insideBefore insideAfter named sameShore true).arrowCongr (Equiv.refl (Fin r)))

/-- The same measured, shore-preserving wire reads exactly its old
colour. Both actual internal colour assignments may vary freely. -/
theorem cutExteriorOfWireNames_sharedColour
    (a : before.CutExterior insideBefore)
    (old_pins : before.CutInterior insideBefore) (newPins : after.CutInterior insideAfter)
    (wire : {w : W // w ∉ insideBefore}) :
    before.sharedColour ((before.cutColourChart insideBefore).symm (a,old_pins)) wire.val =
      after.sharedColour ((after.cutColourChart insideAfter).symm
        (cutExteriorOfWireNames before after insideBefore insideAfter named sameShore a,newPins)) (named wire).val := by
  let b := cutExteriorOfWireNames before after insideBefore insideAfter named sameShore a
  by_cases isLeft : before.side wire.val = false
  · let old : before.TypedWire false := ⟨wire.val,isLeft⟩
    let new : after.TypedWire false := ⟨(named wire).val,(sameShore wire).trans isLeft⟩
    change before.sharedColour ((before.cutColourChart insideBefore).symm (a,old_pins)) old.val =
      after.sharedColour ((after.cutColourChart insideAfter).symm (b,newPins)) new.val
    rw [before.sharedColour_left _ old,after.sharedColour_left _ new]
    change Sum.inl (if h : old.val ∈ insideBefore then old_pins.1 ⟨old,h⟩ else a.1 ⟨old,h⟩) =
      Sum.inl (if h : new.val ∈ insideAfter then newPins.1 ⟨new,h⟩ else b.1 ⟨new,h⟩)
    rw [dite_eq_right wire.property,dite_eq_right (named wire).property]
    let E := exteriorWireAtShore before after insideBefore insideAfter named sameShore false
    have chosen : E ⟨old,wire.property⟩ = ⟨new,(named wire).property⟩ := rfl
    change Sum.inl (a.1 ⟨old,wire.property⟩) = Sum.inl (a.1 (E.symm ⟨new,(named wire).property⟩))
    rw [← chosen,Equiv.symm_apply_apply]
  · have isRight := Bool.eq_true_of_ne_false isLeft
    let old : before.TypedWire true := ⟨wire.val,isRight⟩
    let new : after.TypedWire true := ⟨(named wire).val,(sameShore wire).trans isRight⟩
    change before.sharedColour ((before.cutColourChart insideBefore).symm (a,old_pins)) old.val =
      after.sharedColour ((after.cutColourChart insideAfter).symm (b,newPins)) new.val
    rw [before.sharedColour_right _ old,after.sharedColour_right _ new]
    change Sum.inr (if h : old.val ∈ insideBefore then old_pins.2 ⟨old,h⟩ else a.2 ⟨old,h⟩) =
      Sum.inr (if h : new.val ∈ insideAfter then newPins.2 ⟨new,h⟩ else b.2 ⟨new,h⟩)
    rw [dite_eq_right wire.property,dite_eq_right (named wire).property]
    let E := exteriorWireAtShore before after insideBefore insideAfter named sameShore true
    have chosen : E ⟨old,wire.property⟩ = ⟨new,(named wire).property⟩ := rfl
    change Sum.inr (a.2 ⟨old,wire.property⟩) = Sum.inr (a.2 (E.symm ⟨new,(named wire).property⟩))
    rw [← chosen,Equiv.symm_apply_apply]

end SymPlGH.TwoSorted.NativeSeamGraph
