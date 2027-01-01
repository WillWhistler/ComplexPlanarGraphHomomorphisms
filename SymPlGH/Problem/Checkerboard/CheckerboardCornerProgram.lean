module

public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardDartRows
public import SymPlGH.Problem.Fielded.FieldedCheckerboardColours
public import SymPlGH.Source.Checkerboard.CheckerboardCornerForest
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Print the retained physical black-corner addresses

The marked prefix supplies the original-dart crosswalk. Filter it
using the original computed colours, keeping the printed order.
Each retained address names the two physical tracks at one corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Row := listBitEncoding N
private abbrev Paired := prodBitEncoding N B
private abbrev Entry := prodBitEncoding checkerboardDartRowBits N

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

end SymPlGH.Record
