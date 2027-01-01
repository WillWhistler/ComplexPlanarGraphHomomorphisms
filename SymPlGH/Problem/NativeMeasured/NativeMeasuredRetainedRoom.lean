module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredFactorEnds
public import SymPlGH.Problem.Native.NativeRetainedWedgeDisks

/-!
# Keep the measured chart of an unchanged factor
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom.MultiGraph Set

variable {q n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z} {edited : Set S}
  {word : Fin n → Bool} {gadget : ResidueBoundaryGadget R word}

/-- A retained tile keeps its old room, base and times on the
existing port order. The unchanged connector endpoints certify
the measured marks directly. -/
def RetainedFactors.factorInOriginalRoom (keep : RetainedFactors A B edited)
    (ends : keep.ReadsEnds) (regions : keep.ReadsRegions) (s : {c : S // c ∉ edited})
    (old : A.MeasuredFactor s.val gadget) : B.MeasuredFactor (keep.site s) gadget := by
  let measured := keep.factor s old
  refine { measured with
    room := old.room
    base := old.base
    time := old.time
    fits := (regions s).symm ▸ old.fits
    live := old.live
    sorted := old.sorted
    point := ?_ }
  intro i
  let name := A.ends ⟨s.val,old.order i⟩
  let target := B.ends ⟨keep.site s,measured.order i⟩
  have current : target = keep.endName name := ends s old i
  exact (old.point i).trans
    ((A.drawing_point_socket s.val (old.order i)).symm.trans
      (((keep.point_atEndName name.1 name.2).symm.trans
        (congrArg (fun e => B.drawing.point (.inl e)) current.symm)).trans
        (B.drawing_point_socket (keep.site s) (measured.order i))))

/-- The retained factor keeps the old measured chart without
changing its directed wire lookup. -/
def LocatedFactor.retainInOriginalRoom (factor : A.LocatedFactor gadget)
    (keep : RetainedFactors A B edited) (ends : keep.ReadsEnds) (regions : keep.ReadsRegions)
    (live : factor.site ∉ edited) : B.LocatedFactor gadget :=
  ⟨keep.site ⟨factor.site,live⟩,keep.factorInOriginalRoom ends regions ⟨factor.site,live⟩ factor.measured⟩

end SymPlGH.TwoSorted.NativeSeamPlacement
