module

public import SymPlGH.Problem.Native.NativeRetainedWedgeSupport
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredHostProductBand
public import SymPlGH.Problem.SavedHostMeasuredRetention

/-!
# Follow named surviving tiles through a refinement and a region replacement
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.RetainedFactors

open Set

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z U X : Type} {Port : S → Type} {Ports : T → Type} {Next : U → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Ports Z}
  {C : NativeSeamPlacement R Next X} {selected whole : Set S} {later : Set T}
  (first : RetainedFactors A B selected) (second : RetainedMeasuredFactors B C later)
  (inside : selected ⊆ whole)
  (outside : ∀ s : {c : S // c ∉ whole}, first.site ⟨s.val,fun h => s.property (inside h)⟩ ∉ later)

private def firstSite (s : {c : S // c ∉ whole}) : {c : S // c ∉ selected} :=
  ⟨s.val,fun h => s.property (inside h)⟩

end SymPlGH.TwoSorted.NativeSeamPlacement.RetainedFactors
