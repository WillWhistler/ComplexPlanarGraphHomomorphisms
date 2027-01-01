module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyInventory

/-!
# Three measured tiles along the paid COPY spine
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q} {embed : P.field.K →+* ℂ}
  (control : CheckerboardEncoderControl R side colour embed)
  (atColour : ∀ i, colour i = cyclicShoreColour side i)
  {Site Wire : Type} {Port : Site → Type} {A : NativeSeamPlacement R Port Wire}

namespace MeasuredCopyTile

/-- The original wire on the neutral occupied line contributes its
literal paid unit. -/
def ofHostWire {s : Site} (F : A.MeasuredFactor s control.wire.gadget) : A.MeasuredCopyTile side s :=
  ofMeasured F (fun i => by fin_cases i <;> rfl) control.wireScale
    (control.measuredHostWire_delta F atColour)

/-- The split on the actual occupied line retains its paid COPY unit. -/
def ofHostCopy {s : Site} (F : A.MeasuredFactor s control.paidHostCopy.placed.gadget) : A.MeasuredCopyTile side s :=
  ofMeasured F (fun i => by fin_cases i <;> rfl) control.paidHostCopy.scale
    (control.measuredPaidHostCopy_delta F atColour)

end MeasuredCopyTile

namespace MeasuredCopyInventory

section MeasuredSplit

variable {firstWord lastWord : Fin 2 → Bool} {copyWord : Fin 3 → Bool}
  {firstGadget : ResidueBoundaryGadget R firstWord} {lastGadget : ResidueBoundaryGadget R lastWord}
  {copyGadget : ResidueBoundaryGadget R copyWord}
  (lead : A.LocatedFactor firstGadget) (trail : A.LocatedFactor lastGadget) (copy : A.LocatedFactor copyGadget)
  (leading : A.MeasuredCopyTile side lead.site) (trailing : A.MeasuredCopyTile side trail.site)
  (branching : A.MeasuredCopyTile side copy.site)

/-- Join the two paid sleeves and the one paid COPY on their actual
measured wires. Each tile retains its own field and original scale. -/
def ofMeasuredSplit
    (first : copy.atPin (0 : Fin 3) = ((lead.atPin (1 : Fin 2)).1,!(lead.atPin (1 : Fin 2)).2))
    (second : trail.atPin (0 : Fin 2) = ((copy.atPin (2 : Fin 3)).1,!(copy.atPin (2 : Fin 3)).2)) :
    A.MeasuredCopyInventory side := by
  let inlet := single leading
  let branch := single branching
  let tail := single trailing
  have leadAt : (A.ends.symm (lead.atPin (1 : Fin 2))).1 ∈ inlet.region := by
    rw [lead.owner_atPin]
    exact inlet.rootIn
  have copyAt : (A.ends.symm (copy.atPin (0 : Fin 3))).1 ∈ branch.region := by
    rw [copy.owner_atPin]
    exact branch.rootIn
  let before := inlet.join branch _ _ first leadAt copyAt
  have joins : (A.ends.symm (copy.atPin (2 : Fin 3))).1 ∈ before.region := by
    rw [copy.owner_atPin]
    exact Finset.mem_union_right _ branch.rootIn
  have tailAt : (A.ends.symm (trail.atPin (0 : Fin 2))).1 ∈ tail.region := by
    rw [trail.owner_atPin]
    exact tail.rootIn
  exact before.join tail _ _ second joins tailAt

end MeasuredSplit

variable (lead trail : A.LocatedFactor control.wire.gadget) (copy : A.LocatedFactor control.paidHostCopy.placed.gadget)
  (first : copy.atPin (0 : Fin 3) = ((lead.atPin (1 : Fin 2)).1,!(lead.atPin (1 : Fin 2)).2))
  (second : trail.atPin (0 : Fin 2) = ((copy.atPin (2 : Fin 3)).1,!(copy.atPin (2 : Fin 3)).2))

/-- The actual neutral sleeves and the occupied COPY form a
connected paid region. The other COPY output stays on its original
connector to the unselected branch. -/
def ofSplit (first : copy.atPin (0 : Fin 3) = ((lead.atPin (1 : Fin 2)).1,!(lead.atPin (1 : Fin 2)).2))
    (second : trail.atPin (0 : Fin 2) = ((copy.atPin (2 : Fin 3)).1,!(copy.atPin (2 : Fin 3)).2)) :
    A.MeasuredCopyInventory side := by
  exact ofMeasuredSplit lead trail copy (MeasuredCopyTile.ofHostWire control atColour lead.measured)
    (MeasuredCopyTile.ofHostWire control atColour trail.measured)
    (MeasuredCopyTile.ofHostCopy control atColour copy.measured) first second

end MeasuredCopyInventory
end SymPlGH.TwoSorted.NativeSeamPlacement
