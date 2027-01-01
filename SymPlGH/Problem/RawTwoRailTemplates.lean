module

public import SymPlGH.Problem.RawRailSite
public import SymPlGH.Problem.Native.NativeRailRosterProgram
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Allocate two raw marked templates at one shared seam
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_rawTwoRailTemplates := natBitEncoding
private abbrev U := unaryNatBitEncoding
private abbrev Counts := prodBitEncoding U U
abbrev Emitted := serializedRailTemplateBits

private abbrev Numbers := prodBitEncoding N_rawTwoRailTemplates N_rawTwoRailTemplates
abbrev RawTwoRailTemplates.Sockets := listBitEncoding templateSocketBits
open RawTwoRailTemplates
abbrev RawTwoRailTemplates.Positions := listBitEncoding N_rawTwoRailTemplates
abbrev RawTwoRailTemplates.PortBits := prodBitEncoding Sockets (prodBitEncoding Positions Sockets)

/-- A raw rail template: a raw native rail site with its socket rows. -/
abbrev RawRailTemplate := RawNativeRailSite × (List TemplateSocket × (List ℕ × List TemplateSocket))
/-- The bit encoding of `RawRailTemplate`, as pairs of `rawNativeRailSiteBits` and `PortBits`. -/
abbrev rawRailTemplateBits : BitEncoding RawRailTemplate := prodBitEncoding rawNativeRailSiteBits PortBits

private abbrev Roster := prodBitEncoding Counts (prodBitEncoding rawRailTemplateBits rawRailTemplateBits)

variable {l r : ℕ} (P : Presentation l r)

end SymPlGH.TwoSorted.NativeRailPiece
