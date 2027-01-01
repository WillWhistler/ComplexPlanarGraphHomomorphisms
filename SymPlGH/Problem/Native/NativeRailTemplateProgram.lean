module

public import SymPlGH.Problem.Native.NativeRailPlacedPiece
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Serialize a literal native coupon at its shared sockets

The physical port marks a local vertex and carries a logical
socket index. A private vertex receives its rank among the
unused old vertices on its shore, offset by the private prefix.
The original edge and mark lists are copied in full.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured

/-- A template socket: a side and a number. -/
abbrev TemplateSocket := Bool × ℕ
/-- The bit encoding of pairs of `boolBitEncoding` and `natBitEncoding`. -/
abbrev templateSocketBits := prodBitEncoding boolBitEncoding natBitEncoding

abbrev N_nativeRailTemplateProgram := natBitEncoding
abbrev U_nativeRailTemplateProgram := unaryNatBitEncoding
abbrev NativeRailTemplateProgram.B := boolBitEncoding
open NativeRailTemplateProgram
abbrev NativeRailTemplateProgram.Row := listBitEncoding N_nativeRailTemplateProgram
abbrev NativeRailTemplateProgram.Socket := templateSocketBits
abbrev NativeRailTemplateProgram.Sockets := listBitEncoding Socket
abbrev NativeRailTemplateProgram.Prefix := prodBitEncoding N_nativeRailTemplateProgram N_nativeRailTemplateProgram

/-- The template ports in physical order, their logical indices,
the logical shared addresses, and the two private prefix starts. -/
abbrev TemplateAddresses :=
  (List TemplateSocket × (List ℕ × List TemplateSocket)) × (ℕ × ℕ)

/-- The bit encoding of `TemplateAddresses`. -/
abbrev templateAddressesBits : BitEncoding TemplateAddresses :=
  prodBitEncoding (prodBitEncoding Sockets (prodBitEncoding Row Sockets)) Prefix

/-- The physical shared sockets of a request. -/
def TemplateAddresses.physicalShared (request : TemplateAddresses) : List TemplateSocket :=
  request.1.2.1.map (fun i => request.1.2.2[i]?.getD (false,0))

/-- The private vertices of a request on a shore. -/
def TemplateAddresses.privateVertices (request : TemplateAddresses) (right : Bool)
    (count : ℕ) : List ℕ :=
  (List.range count).filter (fun v => !decide (request.1.1.idxOf (right,v) < request.1.1.length))

/-- A vertex is private for a template request exactly when it is below the count and not among the
    request's port vertices on that side. -/
theorem TemplateAddresses.mem_privateVertices (request : TemplateAddresses) (right : Bool)
    (count v : ℕ) :
    v ∈ request.privateVertices right count ↔ v < count ∧ (right,v) ∉ request.1.1 := by
  simp [TemplateAddresses.privateVertices,List.idxOf_lt_length_iff]

/-- The address of a private vertex. -/
def TemplateAddresses.privateAddress (request : TemplateAddresses) (right : Bool) (count v : ℕ) : ℕ :=
  (if right then request.2.2 else request.2.1) + (request.privateVertices right count).idxOf v

/-- The address of a vertex. -/
def TemplateAddresses.vertexAddress (request : TemplateAddresses) (right : Bool) (count v : ℕ) : ℕ :=
  let index := request.1.1.idxOf (right,v)
  if index < request.1.1.length then
    (request.physicalShared[index]?.getD (false,0)).2
  else request.privateAddress right count v

abbrev TemplateBits := templateAddressesBits
abbrev NativeRailTemplateProgram.Shape := prodBitEncoding Sockets (prodBitEncoding Row Sockets)
abbrev LocalPair := prodBitEncoding Sockets Sockets

def NativeRailTemplateProgram.portsProgram : Program TemplateAddresses (List TemplateSocket) TemplateBits Sockets :=
  (projectFirst Sockets (prodBitEncoding Row Sockets)).comp (projectFirst Shape Prefix)

def physicalSharedProgram : Program TemplateAddresses (List TemplateSocket) TemplateBits Sockets :=
  let controls := (projectSecond Sockets (prodBitEncoding Row Sockets)).comp (projectFirst Shape Prefix)
  let logical := (projectSecond Row Sockets).comp controls
  let order := (projectFirst Row Sockets).comp controls
  (retainedWordRow ((selectFramedListGetD Socket (false,0)).comp (swapProduct Sockets N_nativeRailTemplateProgram))).comp
    (logical.fanout order)

private theorem physicalSharedProgram_run (request : TemplateAddresses) :
    physicalSharedProgram.run request = request.physicalShared := by
  simp only [physicalSharedProgram,TemplateAddresses.physicalShared,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,retainedWordRow_run,selectFramedListGetD_run,swapProduct_run]

abbrev RangeInput := prodBitEncoding Sockets U_nativeRailTemplateProgram

def actuallyPrivate (right : Bool) :
    Program ((List TemplateSocket × ℕ) × ℕ) Bool (prodBitEncoding RangeInput N_nativeRailTemplateProgram) B :=
  let args := prodBitEncoding RangeInput N_nativeRailTemplateProgram
  let ports := (projectFirst Sockets U_nativeRailTemplateProgram).comp (projectFirst RangeInput N_nativeRailTemplateProgram)
  let vertex := (constant args B right).fanout (projectSecond RangeInput N_nativeRailTemplateProgram)
  let index := (firstIndexFramedList Socket).comp (vertex.fanout ports)
  let count := (lengthFramedList Socket).comp ports
  (ofFiniteDomain B B Bool.not).comp (lessThan.comp (index.fanout count))

def privateVerticesProgram (right : Bool) :
    Program (List TemplateSocket × ℕ) (List ℕ) RangeInput Row :=
  retainedFramedFilter RangeInput N_nativeRailTemplateProgram (unaryRange.comp (projectSecond Sockets U_nativeRailTemplateProgram)) (actuallyPrivate right)

private theorem privateVerticesProgram_run (request : TemplateAddresses) (right : Bool) (count : ℕ) :
    (privateVerticesProgram right).run (request.1.1,count) = request.privateVertices right count := by
  simp only [privateVerticesProgram,TemplateAddresses.privateVertices,retainedFramedFilter_run,Program.comp_run,
    unaryRange_run,projectSecond_run,actuallyPrivate,ofFiniteDomain_run,lessThan_run,
    Program.fanout_run,projectFirst_run,constant_run,firstIndexFramedList_run,lengthFramedList_run]

abbrev PrivateBits := prodBitEncoding N_nativeRailTemplateProgram Row
abbrev AddressContext := prodBitEncoding LocalPair PrivateBits
abbrev NativeRailTemplateProgram.AddressInput := prodBitEncoding AddressContext N_nativeRailTemplateProgram

def placedVertexProgram (right : Bool) :
    Program (((List TemplateSocket × List TemplateSocket) × (ℕ × List ℕ)) × ℕ) ℕ AddressInput N_nativeRailTemplateProgram :=
  let tables := (projectFirst LocalPair PrivateBits).comp (projectFirst AddressContext N_nativeRailTemplateProgram)
  let privateTable := (projectSecond LocalPair PrivateBits).comp (projectFirst AddressContext N_nativeRailTemplateProgram)
  let localPorts := (projectFirst Sockets Sockets).comp tables
  let shared := (projectSecond Sockets Sockets).comp tables
  let vertex := projectSecond AddressContext N_nativeRailTemplateProgram
  let key := (constant AddressInput B right).fanout vertex
  let index := (firstIndexFramedList Socket).comp (key.fanout localPorts)
  let present := lessThan.comp (index.fanout ((lengthFramedList Socket).comp localPorts))
  let sharedNumber := (projectSecond B N_nativeRailTemplateProgram).comp ((selectFramedListGetD Socket (false,0)).comp (index.fanout shared))
  let privateRank := (firstIndexFramedList N_nativeRailTemplateProgram).comp (vertex.fanout ((projectSecond N_nativeRailTemplateProgram Row).comp privateTable))
  let privateNumber := add.comp (((projectFirst N_nativeRailTemplateProgram Row).comp privateTable).fanout privateRank)
  (selectByBool N_nativeRailTemplateProgram).comp (present.fanout (sharedNumber.fanout privateNumber))

private theorem placedVertexProgram_run (request : TemplateAddresses) (right : Bool) (count v : ℕ) :
    (placedVertexProgram right).run
        (((request.1.1,request.physicalShared),
          (if right then request.2.2 else request.2.1,request.privateVertices right count)),v) =
      request.vertexAddress right count v := by
  simp only [placedVertexProgram,TemplateAddresses.vertexAddress,TemplateAddresses.privateAddress,Program.comp_run,
    Program.fanout_run,projectFirst_run,projectSecond_run,constant_run,firstIndexFramedList_run,lessThan_run,
    lengthFramedList_run,selectFramedListGetD_run,add_run,selectByBool_run,decide_eq_true_eq]

def addressedShoreProgram (right : Bool) :
    Program (TemplateAddresses × ℕ) (ℕ × List ℕ) (prodBitEncoding TemplateBits U_nativeRailTemplateProgram) (prodBitEncoding N_nativeRailTemplateProgram Row) :=
  let request := projectFirst TemplateBits U_nativeRailTemplateProgram
  let count := projectSecond TemplateBits U_nativeRailTemplateProgram
  let ports := portsProgram.comp request
  let shared := physicalSharedProgram.comp request
  let privateWord := (privateVerticesProgram right).comp (ports.fanout count)
  let base := (if right then projectSecond N_nativeRailTemplateProgram N_nativeRailTemplateProgram else projectFirst N_nativeRailTemplateProgram N_nativeRailTemplateProgram).comp ((projectSecond Shape Prefix).comp request)
  let context := (ports.fanout shared).fanout (base.fanout privateWord)
  let addresses := (retainedWordRow (placedVertexProgram right)).comp (context.fanout (unaryRange.comp count))
  ((lengthFramedList N_nativeRailTemplateProgram).comp privateWord).fanout addresses

private theorem addressedShoreProgram_run (request : TemplateAddresses) (right : Bool) (count : ℕ) :
    (addressedShoreProgram right).run (request,count) =
      ((request.privateVertices right count).length,
       (List.range count).map (request.vertexAddress right count)) := by
  simp only [addressedShoreProgram,Program.fanout_run,Program.comp_run,projectFirst_run,projectSecond_run,
    portsProgram,lengthFramedList_run,privateVerticesProgram_run,physicalSharedProgram_run,
    retainedWordRow_run,unaryRange_run]
  have base : (if right then projectSecond N_nativeRailTemplateProgram N_nativeRailTemplateProgram else projectFirst N_nativeRailTemplateProgram N_nativeRailTemplateProgram).run request.2 =
      if right then request.2.2 else request.2.1 := by
    cases right <;> rfl
  rw [base]
  simp only [placedVertexProgram_run]

/-- Compact private counts and an address word for all old vertices,
followed by the original marked graph in its original local numbering. -/
abbrev SerializedRailTemplate := (ℕ × ℕ) × NativeRailPiece
/-- The bit encoding of pairs of `Prefix` and `nativeRailPieceBits`. -/
abbrev serializedRailTemplateBits := prodBitEncoding Prefix nativeRailPieceBits

variable {l r : ℕ} (P : Presentation l r)

/-- The bit encoding of template inputs. -/
abbrev templateInputBits := prodBitEncoding (fieldedInputBits P) TemplateBits

/-- The program serializing a literal template. -/
def templateSerializer : Program (FieldedInput P × TemplateAddresses) SerializedRailTemplate
    (templateInputBits P) serializedRailTemplateBits :=
  let source := projectFirst (fieldedInputBits P) TemplateBits
  let request := projectSecond (fieldedInputBits P) TemplateBits
  let graph := PlaneInput.publicToNumericProgram.comp ((fieldedGraphProgram P).comp source)
  let left := (addressedShoreProgram false).comp (request.fanout (GraphCode.leftCountProgram.comp graph))
  let right := (addressedShoreProgram true).comp (request.fanout (GraphCode.rightCountProgram.comp graph))
  let count := projectFirst N_nativeRailTemplateProgram Row
  let word := projectSecond N_nativeRailTemplateProgram Row
  let words := (word.comp left).fanout (word.comp right)
  ((count.comp left).fanout (count.comp right)).fanout
    ((ofFieldedProgram P).comp (words.fanout source))

/-- The template serializer returns the numbers of left and right private vertices of the request,
    together with the placed piece whose left and right vertices sit at the request's vertex
    addresses. -/
theorem templateSerializer_run (piece : FieldedInput P) (request : TemplateAddresses) :
    (templateSerializer P).run (piece,request) =
      (((request.privateVertices false piece.graph.val.leftVertices).length,
        (request.privateVertices true piece.graph.val.rightVertices).length),
        ofFielded P (((List.range piece.graph.val.leftVertices).map
          (request.vertexAddress false piece.graph.val.leftVertices),
          (List.range piece.graph.val.rightVertices).map
          (request.vertexAddress true piece.graph.val.rightVertices)),piece)) := by
  simp only [templateSerializer,Program.fanout_run,Program.comp_run,projectFirst_run,projectSecond_run,
    GraphCode.leftCountProgram_run,GraphCode.rightCountProgram_run,ofFieldedProgram_run]
  simp only [addressedShoreProgram_run]
  rfl

/-- A numerical graph and its two mark tables, before a planarity
and fixed-palette certificate is attached. -/
abbrev RawNativeRailSite := GraphCode × (MarkRows × MarkRows)
/-- The bit encoding of `RawNativeRailSite`. -/
abbrev rawNativeRailSiteBits : BitEncoding RawNativeRailSite :=
  prodBitEncoding graphNumericEncoding (prodBitEncoding (listBitEncoding Row) (listBitEncoding Row))

end SymPlGH.TwoSorted.NativeRailPiece
