module

public import SymPlGH.Problem.AnchorProfileAddresses
public import SymPlGH.Problem.Marked.MarkedCentralRecordOperations

/-!
# Physical COPY and pullback of the exact typed record anchors

The anchor charts are the original marked words of their sorts.
Only active input positions contribute ports. The finite native
menu gives the whole COPY and the indicated coordinate route,
with the exact field factors retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Record SymPlGH.TwoSorted.AnchorWord SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {LabelSort Key : Type} (sortOf : Fin d → LabelSort) (dimension : Key → ℕ)

local notation "K" => P.field.K
local notation "Profile[" n "]" => (Fin n → Option LabelSort)
local notation "Assignment[" n "]" => (Fin n → Fin d)

/-- The outputs of the marked centre. -/
structure MarkedCentreOutputs (R : ResiduePalette P) (dimension : Key → ℕ) where
  width : Finset Key → ℕ
  side : ∀ outputs, Fin (width outputs) → Bool
  current : ∀ outputs, Fin (width outputs) → R.PortCurrent
  central : ∀ outputs, Submodule K (PortState P (width outputs))
  openCentre : ∀ outputs, PortState P (width outputs) →ₗ[K] (CentrePins dimension outputs → K)

namespace MarkedCentreOutputs

variable {dimension} (outputs : MarkedCentreOutputs R dimension)
variable (atom : ∀ s, MarkedAnchorChart R (SortedLabel sortOf s))

local notation "PChart[" n "," p "]" => profileChart sortOf n p
local notation "Anchor[" n "," p "]" => MarkedAnchorChart.word atom (ProfileChart.word (PChart[n,p]))

/-- Form the input cut by reading the original typed positions.
The output frame bundles are supplied independently. -/
def withTypedInputs : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension where
  inputWidth n profile := (Anchor[n,profile]).width
  inputWord n profile := (Anchor[n,profile]).side
  inputCurrent n profile := (Anchor[n,profile]).current
  outputWidth := outputs.width
  outputWord := outputs.side
  outputCurrent := outputs.current
  write n profile a := if fits : MatchesRecordSorts sortOf profile a then
    (Anchor[n,profile]).state ((PChart[n,profile]).write a fits) else 0
  central := outputs.central
  openCentre := outputs.openCentre

local notation "C" => withTypedInputs sortOf outputs atom

variable (menu : MarkedAnchorMenu atom)

end MarkedCentreOutputs
end SymPlGH.TwoSorted
