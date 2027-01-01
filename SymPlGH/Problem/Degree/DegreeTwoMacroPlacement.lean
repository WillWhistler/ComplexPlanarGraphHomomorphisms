module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroPlacement
public import SymPlGH.Problem.Fielded.FieldedChronologicalDegreeTwo
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.SumTwoWay

/-!
# Keep the old macro graph through the selected degree-two move

The root and host splice is written by the paid core move. A
detached old component stays in its ambient face. If its original
face flag is retired, read the first surviving flag of that face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured
open SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian Equiv Equiv.Perm

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Names := listBitEncoding N
private abbrev State := numericCheckerboardScheduleStateBits
private abbrev Step := fieldedCheckerboardStepBits
private abbrev Ctx := prodBitEncoding (prodBitEncoding Names Names) Names
private abbrev P := checkerboardMacroPlacementBits
private abbrev A := checkerboardMacroAnchorBits
private abbrev Anchors := listBitEncoding A
private abbrev Ref := prodBitEncoding N B
private abbrev Face := optionBitEncoding (sumBitEncoding N Ref)
private abbrev SiteRows := listBitEncoding (optionBitEncoding checkerboardMacroSiteBits)
private abbrev ArcRows := listBitEncoding (optionBitEncoding checkerboardMacroArcBits)

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}

end SymPlGH.Record
