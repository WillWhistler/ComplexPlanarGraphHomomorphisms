module

public import SymPlGH.Problem.Initial.InitialDecoderOwnerRecord
public import SymPlGH.Problem.Degree.DegreeTwoPhysicalVisits

/-!
# Select the initial decoder owner by its black dart

The initial contours locate the old site. The original fringe
directory gives that site's decoder address. The stencil reads
the ordered sockets at the same original placement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Source
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeRailPiece

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Word := listBitEncoding physicalRootPortBits
private abbrev Bindings := prodBitEncoding (listBitEncoding N) (listBitEncoding B)
private abbrev SiteBits := optionBitEncoding N

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R) {Q : Presentation l r}

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev I := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev source (x : Input D) := publicBlockFaceMap (graph D x)

private abbrev Templates := listBitEncoding (templateOccurrenceBits Q)
private abbrev InputBits := prodBitEncoding (prodBitEncoding (I D) (Templates (Q := Q))) N

variable {Kind : Type} {a w cols count : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols) (col : Fin cols)

local notation "Result" => InitialDecoderOwnerRecord Kind a w cols
local notation "ResultBits" => initialDecoderOwnerRecordBits kindBits a w cols

end SymPlGH.Record
