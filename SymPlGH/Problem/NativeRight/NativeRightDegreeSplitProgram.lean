module

public import SymPlGH.Problem.NativeRight.NativeRightDegreeSplitLabels
public import SymPlGH.Problem.NativeRight.NativeRightEntranceMenu
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSitePlans
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTComponentProgram
public import SymPlGH.Complexity.Structured.FramedListAttachRetained

/-!
# Print the original right split tags at a declared site

The original signed arm list pays for the unary count. A fixed
table of residues names each actual elementary split. The existing
site row, including its measured arm and mark names, is retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers SymPlGH.TwoSorted.RightCarryLabel
open SymPlGH.Bridge.FiniteNetworkCyclicSmith (fixedNaturalModuloProgram fixedNaturalModuloProgram_run)

variable {period phasePeriod : ℕ}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

private abbrev N := natBitEncoding
private abbrev U := unaryNatBitEncoding
private abbrev Ns := listBitEncoding N
private abbrev NN := prodBitEncoding N N
private abbrev Site := checkerboardSiteSocketControlBits

end SymPlGH.Record
