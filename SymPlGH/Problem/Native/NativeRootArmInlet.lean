module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredRetainedRoom
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredHostPaths
public import SymPlGH.Problem.Native.NativeCopyPatchRetention
/-!
# Read the exterior attachment of a paid root arm
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open Set

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z}

local notation "mate[" p "]" => ((p).1,!(p).2)

/-- A COPY outlet meets the paid leaf directly, or through one
crossing tile whose output is the mate of the exact leaf inlet.
Both the far owner and the leaf lie outside the COPY region. -/
structure RootArmInlet (A : NativeSeamPlacement R Port W) (region : Set S)
    (outlet inlet : W × Bool) : Prop where
  farOutside : (A.ends.symm mate[outlet]).1 ∉ region
  inletOutside : (A.ends.symm inlet).1 ∉ region
  facing : mate[outlet] = inlet ∨ (A.ends.symm mate[outlet]).1 = (A.ends.symm mate[inlet]).1

namespace RootArmInlet

variable {region : Set S} {outlet inlet : W × Bool}

variable {selected : Set S} {newRegion : Set T}

private theorem transport (read : A.RootArmInlet region outlet inlet)
    (wire : W → Z) (site : {s : S // s ∉ selected} → T)
    (owner : ∀ (p : W × Bool) (outside : (A.ends.symm p).1 ∉ selected),
      (B.ends.symm (wire p.1,p.2)).1 = site ⟨(A.ends.symm p).1,outside⟩)
    (far : (A.ends.symm mate[outlet]).1 ∉ selected)
    (leaf : (A.ends.symm inlet).1 ∉ selected)
    (outside : ∀ s : {c : S // c ∉ selected}, s.val ∉ region → site s ∉ newRegion) :
    B.RootArmInlet newRegion (wire outlet.1,outlet.2) (wire inlet.1,inlet.2) := by
  have atFar := owner mate[outlet] far
  have atLeaf := owner inlet leaf
  refine ⟨atFar.symm ▸ outside ⟨_,far⟩ read.farOutside,
    atLeaf.symm ▸ outside ⟨_,leaf⟩ read.inletOutside,?_⟩
  rcases read.facing with joined | crossing
  · exact Or.inl (congrArg (fun p : W × Bool => (wire p.1,p.2)) joined)
  · have other : (A.ends.symm mate[inlet]).1 ∉ selected := crossing ▸ far
    have atOther := owner mate[inlet] other
    exact Or.inr (atFar.trans ((congrArg site (Subtype.ext crossing)).trans atOther.symm))

/-- Later root refinements preserve the far owner and both ends of
the routed arm when its original exterior sites are retained. -/
theorem retained (keep : RetainedFactors A B selected) (ports : keep.ReadsPorts)
    (read : A.RootArmInlet region outlet inlet)
    (far : (A.ends.symm mate[outlet]).1 ∉ selected)
    (leaf : (A.ends.symm inlet).1 ∉ selected)
    (outside : ∀ s : {c : S // c ∉ selected}, s.val ∉ region → keep.site s ∉ newRegion) :
    B.RootArmInlet newRegion (keep.endName outlet) (keep.endName inlet) :=
  read.transport keep.wire keep.site (keep.owner_atEndName ports) far leaf outside

end RootArmInlet
end SymPlGH.TwoSorted.NativeSeamPlacement
