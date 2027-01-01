module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyInventory

/-!
# Exact site membership after an unrelated measured replacement
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory

open Set

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {Site Wire S W : Type} {Port : Site → Type} {Other : S → Type}
  {A : NativeSeamPlacement R Port Wire} {B : NativeSeamPlacement R Other W} {edited : Set Site}
  (old : A.MeasuredCopyInventory side) (keep : RetainedFactors A B edited)
  (live : ∀ s ∈ old.region, s ∉ edited) (ports : keep.ReadsPorts)

/-- No additional site is included when every paid COPY tile is
retained under its existing site embedding. -/
theorem mem_retain_iff (c : S) : c ∈ (old.retain keep live ports).region ↔
    ∃ u : {u // u ∈ old.region}, keep.site ⟨u.val,live u.val u.property⟩ = c := by
  constructor
  · intro included
    obtain ⟨u,_,atSite⟩ := Finset.mem_map.mp included
    exact ⟨u,atSite⟩
  · rintro ⟨u,rfl⟩
    exact old.retain_mem keep live ports u.val u.property

end SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory
