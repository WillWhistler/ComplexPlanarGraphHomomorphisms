module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyBoundary
public import SymPlGH.Problem.Native.NativeNeutralCopyContour

/-!
# The measured COPY boundary retains its ordered connector circuit
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyBoundary

open Set PlanarHom.MultiGraph SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open scoped Classical

variable {q arms : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z} {edited : Set S}
  (old : A.MeasuredCopyBoundary side arms) (keep : RetainedFactors A B edited)
  (live : ∀ s ∈ old.inventory.region, s ∉ edited) (ports : keep.ReadsPorts) (ends : keep.ReadsEnds)
  (regions : keep.ReadsRegions)

/-- Keep the measured room of every paid COPY tile and the original
decoder anchor and arm ranks through an unrelated replacement. -/
def retainInOriginalRooms : B.MeasuredCopyBoundary side arms :=
  { old.retain keep live ports ends with
    inventory := old.inventory.retainInOriginalRooms keep live ports ends regions }

/-- Rebase the same measured inventory at one of its existing directed cut ends. -/
def rebase (ranks : Option (Fin arms) ≃ Option (Fin arms)) : A.MeasuredCopyBoundary side arms := by
  let base := old.name (ranks none)
  let site := (A.ends.symm base).1
  have owned : site ∈ old.inventory.region := by
    change (A.ends.symm (old.name (ranks none))).1 ∈ old.inventory.region
    rw [← old.at_name]
    exact (old.order (ranks none)).property
  exact {
    inventory := { old.inventory with
      root := site
      rootIn := owned
      reaches := fun c
          live => (reachable_symm (old.inventory.reaches site owned)).trans (old.inventory.reaches c live) }
    name := old.name ∘ ranks
    order := ranks.trans old.order
    at_name := fun r => old.at_name (ranks r)
    rootAt := rfl }

end SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyBoundary
