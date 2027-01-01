module

public import SymPlGH.Problem.Native.NativeWedgeExteriorReach

/-!
# Keep the selected return support through a measured refinement
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true

namespace SymPlGH.TwoSorted.NativeSeamPlacement.RetainedFactors

open PlanarHom MultiGraph Set

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z : Type} {Port : S → Type} {NewPort : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R NewPort Z}
  {edited : Set S} (keep : RetainedFactors A B edited) (reads : keep.ReadsPorts)

include reads in
/-- An unchanged tile still owns the same directed end. -/
theorem owner_atEndName (p : W × Bool) (stays : (A.ends.symm p).1 ∉ edited) :
    (B.ends.symm (keep.endName p)).1 = keep.site ⟨(A.ends.symm p).1,stays⟩ := by
  let socket := A.ends.symm p
  let site := (⟨socket.1,stays⟩ : {s : S // s ∉ edited})
  obtain ⟨next,found⟩ := reads site socket.2
  have atOld : (⟨site.val,socket.2⟩ : Σ s, Port s) = socket := by
    change Sigma.mk socket.1 socket.2 = socket
    cases socket
    rfl
  rw [atOld,A.ends.apply_symm_apply] at found
  rw [← found,B.ends.symm_apply_apply]

end SymPlGH.TwoSorted.NativeSeamPlacement.RetainedFactors
