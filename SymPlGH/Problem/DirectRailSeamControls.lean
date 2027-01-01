module

public import SymPlGH.Problem.CompactShoreNumbers
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Write the shared address rows of a marked interval seam

The common ports keep their matching order. The retained right
interval reverses on the exterior, and both coupons refer to the
same shared vertex at each sewn occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Counts := prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding
private abbrev Ends := prodBitEncoding N N
private abbrev Socket := templateSocketBits
private abbrev Sockets := listBitEncoding Socket
private abbrev Both := prodBitEncoding Sockets Sockets
private abbrev Word := listBitEncoding B
private abbrev Retained := prodBitEncoding Ends Sockets

/-- The input of the seam controls. -/
abbrev DirectRailSeamControlInput := (ℕ × ℕ) × (List TemplateSocket × List TemplateSocket)

end SymPlGH.TwoSorted.NativeRailPiece
