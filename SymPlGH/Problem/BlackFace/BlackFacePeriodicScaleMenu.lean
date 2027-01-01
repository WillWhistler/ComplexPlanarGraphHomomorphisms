module

public import SymPlGH.Problem.BlackFace.BlackFaceSiteScaleWriter
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTComponentProgram

/-!
# Fixed local scale tables for a cyclic checkerboard palette

The root and split coefficients use their fixed charge residues.
The mark word pays the product of its own normalization factors.
The nullary case uses its declared counit coefficient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Bridge.FiniteNetworkCyclicSmith (fixedNaturalModuloProgram fixedNaturalModuloProgram_run)

private abbrev N := natBitEncoding
private abbrev W := checkerboardMarkWordBits
private abbrev I := prodBitEncoding N W
variable {d : ℕ} (F : SymPlGH.Statement.Presentation d)
private abbrev V := valueBitEncoding F

end SymPlGH.Record
