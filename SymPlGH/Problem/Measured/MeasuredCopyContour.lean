module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyBoundary
public import SymPlGH.Problem.Live.LiveHostCornerAddresses
public import SymPlGH.Source.Permutation.PermutationMarkedWordFilter

/-!
# Read an issued endpoint fan on the same measured COPY contour
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted NativeSeamPlacement
open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open scoped Classical

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  {cut : FieldedCheckerboardCutRead source well step} {roots : RootRoster}
  {dir : RootFringeDirectory} {width negative : ℕ} {base : Fin cut.current.dartCount}
  {mark : LiveHostProjectorMark}

local notation "black" => step.1.2.map Prod.fst
local notation "anchor" => ((false,mark.2) : DecoratedRootSlot)
local notation "visible" => fun row => physicalVisitsOfRootContourProgram.run ((black),row)
local notation "issued" => (degreeTwoEndpointFanProgram.run ((step,roots),mark.2)).2

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type} {A : NativeSeamPlacement R Port Wire}
  {side : Bool} {m : ℕ}

end SymPlGH.Record
