module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanSavedRoot
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanRootPorts
public import SymPlGH.Problem.White.WhiteBigonProjectedFaceRoster

/-!
# Read a paid decoder at a projected corner of the successor face

The stored passage path certifies the face and its corner position.
The decoder and its physical path come from the folded successor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured

attribute [local irreducible] blackBigonStackFanSavedRootProgram liveCornerLayoutAtProgram

end SymPlGH.Record
