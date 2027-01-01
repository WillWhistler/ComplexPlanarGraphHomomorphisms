module

public import SymPlGH.Problem.Native.NativeRetainedWedgeSupport

/-!
# Carry the original charts at the retained sockets of a wedge
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z}
  {edited : Set S}

namespace SelectedTileDisks

variable {domain other : Set S}

/-- Combine declarations of measured charts on the same drawing. -/
def union (first : A.SelectedTileDisks domain) (last : A.SelectedTileDisks other) :
    A.SelectedTileDisks (domain ∪ other) where
  room s := if h : s.val ∈ domain then first.room ⟨s.val,h⟩
    else last.room ⟨s.val,s.property.elim (fun hit => (h hit).elim) id⟩
  fits s := by
    split
    · rename_i h
      exact first.fits ⟨s.val,h⟩
    · rename_i h
      exact last.fits ⟨s.val,s.property.elim (fun hit => (h hit).elim) id⟩
  portOn e := by
    split
    · rename_i h
      exact first.portOn ⟨e.val,h⟩
    · rename_i h
      exact last.portOn ⟨e.val,e.property.elim (fun hit => (h hit).elim) id⟩

end SelectedTileDisks

namespace RetainedFactors

variable (keep : RetainedFactors A B edited)

/-- The exact geometric point at a retained wire end. -/
theorem point_atEndName (w : W) (b : Bool) :
    B.drawing.point (.inl (keep.endName (w,b))) = A.drawing.point (.inl (w,b)) := by
  cases b
  · calc
      _ = B.placement.connector (keep.wire w) 0 := (B.drawing.curve_zero (.inr (keep.wire w))).symm
      _ = A.placement.connector w 0 := congrArg (fun f => f 0) (keep.curve w)
      _ = _ := A.drawing.curve_zero (.inr w)
  · calc
      _ = B.placement.connector (keep.wire w) 1 := (B.drawing.curve_one (.inr (keep.wire w))).symm
      _ = A.placement.connector w 1 := congrArg (fun f => f 1) (keep.curve w)
      _ = _ := A.drawing.curve_one (.inr w)

variable (allPorts : ∀ (s : {s : S // s ∉ edited}) (p : Other (keep.site s)),
  ∃ q : Port s.val, B.ends ⟨keep.site s,p⟩ = keep.endName (A.ends ⟨s.val,q⟩))

end RetainedFactors
end SymPlGH.TwoSorted.NativeSeamPlacement
