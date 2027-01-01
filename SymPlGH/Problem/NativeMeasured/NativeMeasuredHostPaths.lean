module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredRetainedComposition
public import SymPlGH.Problem.SavedHostMeasuredRetention

/-!
# Preserve the ports of a host path through measured refinements
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open Set SymPlGH.Record
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z U X : Type} {Port : S → Type} {Ports : T → Type} {Next : U → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Ports Z}
  {C : NativeSeamPlacement R Next X} {selected whole : Set S} {later : Set T}

/-- Read the actual port of any retained tile, including tiles used
only as intermediate steps of a host path. -/
def RetainedMeasuredFactors.ReadsPorts (keep : RetainedMeasuredFactors A B selected) : Prop :=
  ∀ s : {s : S // s ∉ selected}, ∀ p : Port s.val,
    ∃ out : Ports (keep.site s), B.ends ⟨keep.site s,out⟩ = keep.endName (A.ends ⟨s.val,p⟩)

namespace RetainedMeasuredFactors

variable (keep : RetainedMeasuredFactors A B selected)

end RetainedMeasuredFactors
end SymPlGH.TwoSorted.NativeSeamPlacement
