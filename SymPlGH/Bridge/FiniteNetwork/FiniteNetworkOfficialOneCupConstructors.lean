module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialOneCup
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialPaletteDomainsValid
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialPinnedDomainsProgram

/-!
# Direct cup readout from certified official domain constructors

An arbitrary supplied domain frame need not be valid. Exact fixed
palette tables and their source-paid pin filters do produce valid
frames on every official planar input. These compiled clients need
no per-instance validity premise in their answer theorems.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private abbrev QL := listBitEncoding ratBitEncoding
private abbrev Out := optionBitEncoding QL
private abbrev Pin := prodBitEncoding natBitEncoding
  (prodBitEncoding natBitEncoding natBitEncoding)
private abbrev Pins := listBitEncoding Pin

end SymPlGH.Bridge
