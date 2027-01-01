module

public import SymPlGH.Problem.Initial.InitialBlackLeafOwnerRecord
public import SymPlGH.Problem.Native.NativeEntranceSignedDeck

/-!
# Extend the original decoder tape with the entrance ribbon menu

The source-one names start at the sum of the two fixed field
menus. The original decoder addresses and their letter names
remain available in the same tape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev I := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev count (x : Input D) := (graph D x).val.leftVertices + (graph D x).val.rightVertices
private abbrev Darts := listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)
private abbrev Handles := listBitEncoding natBitEncoding

end SymPlGH.Record
