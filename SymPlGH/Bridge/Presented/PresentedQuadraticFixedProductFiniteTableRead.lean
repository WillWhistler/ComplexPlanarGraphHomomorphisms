module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductAnnihilatorLift
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Finite table readings with paid affine support rows
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity.Structured FiniteNetworkCyclicSmith
open scoped Classical

abbrev N_presentedQuadraticFixedProductFiniteTableRead := natBitEncoding
abbrev U_presentedQuadraticFixedProductFiniteTableRead := unaryNatBitEncoding
abbrev PresentedQuadraticFixedProductFiniteTableRead.W := listBitEncoding N_presentedQuadraticFixedProductFiniteTableRead
open PresentedQuadraticFixedProductFiniteTableRead
abbrev PresentedQuadraticFixedProductFiniteTableRead.Ids := prodBitEncoding N_presentedQuadraticFixedProductFiniteTableRead N_presentedQuadraticFixedProductFiniteTableRead

/-- An affine support system with a field table at two physical
positions. A unary table repeats its position and uses one argument. -/
abbrev FixedProductFiniteTablePacket {d : ℕ} (P : Presentation d) :=
  List FiniteNetworkCyclicSmith.NumericRow × ((ℕ × ℕ) × List (List P.K))

/-- The bit encoding of finite table rows. -/
abbrev fixedProductFiniteTableRowsBits := listBitEncoding (prodBitEncoding (listBitEncoding Ids) N_presentedQuadraticFixedProductFiniteTableRead)

/-- The bit encoding of finite tables. -/
abbrev fixedProductFiniteTableBits {d : ℕ} (P : Presentation d) :=
  prodBitEncoding fixedProductFiniteTableRowsBits
    (prodBitEncoding Ids (listBitEncoding (listBitEncoding P.bitEncoding)))

/-- A finite table word: two counts and a list of packets. -/
abbrev FixedProductFiniteTableWord {d : ℕ} (P : Presentation d) :=
  ℕ × (ℕ × List (FixedProductFiniteTablePacket P))

/-- The bit encoding of finite table words. -/
abbrev fixedProductFiniteTableWordBits {d : ℕ} (P : Presentation d) :=
  prodBitEncoding U_presentedQuadraticFixedProductFiniteTableRead (prodBitEncoding U_presentedQuadraticFixedProductFiniteTableRead (listBitEncoding (fixedProductFiniteTableBits P)))

variable {d : ℕ} (P : Presentation d)

/-- The value of a table packet at a labelling. -/
def fixedProductFiniteTableRead (labels : List ℕ) (packet : FixedProductFiniteTablePacket P) : P.K :=
  let first := labels[packet.2.1.1]?.getD 0
  let second := labels[packet.2.1.2]?.getD 0
  ((packet.2.2[first]?.getD [])[second]?).getD 0

/-- The polynomial-time program sending `(labels,packet)` to `fixedProductFiniteTableRead P labels
    packet`. -/
def fixedProductFiniteTableReadProgram :
    Program (List ℕ × FixedProductFiniteTablePacket P) P.K
      (prodBitEncoding W (fixedProductFiniteTableBits P)) P.bitEncoding := by
  let table := listBitEncoding (listBitEncoding P.bitEncoding)
  let labels := projectFirst W (fixedProductFiniteTableBits P)
  let packet := projectSecond W (fixedProductFiniteTableBits P)
  let weight := (projectSecond fixedProductFiniteTableRowsBits (prodBitEncoding Ids table)).comp packet
  let positions := (projectFirst Ids table).comp weight
  let first := (selectFramedListGetD N_presentedQuadraticFixedProductFiniteTableRead 0).comp
    (((projectFirst N_presentedQuadraticFixedProductFiniteTableRead N_presentedQuadraticFixedProductFiniteTableRead).comp positions).fanout labels)
  let second := (selectFramedListGetD N_presentedQuadraticFixedProductFiniteTableRead 0).comp
    (((projectSecond N_presentedQuadraticFixedProductFiniteTableRead N_presentedQuadraticFixedProductFiniteTableRead).comp positions).fanout labels)
  let row := (selectFramedListGetD (listBitEncoding P.bitEncoding) []).comp
    (first.fanout ((projectSecond Ids table).comp weight))
  exact (selectFramedListGetD P.bitEncoding 0).comp (second.fanout row)

/-- `fixedProductFiniteTableReadProgram` computes `fixedProductFiniteTableRead`. -/
@[simp] theorem fixedProductFiniteTableReadProgram_run
    (labels : List ℕ) (packet : FixedProductFiniteTablePacket P) :
    (fixedProductFiniteTableReadProgram P).run (labels,packet) =
      fixedProductFiniteTableRead P labels packet := by
  simp [fixedProductFiniteTableReadProgram,fixedProductFiniteTableRead]

/-- Print the actual affine equations. The evaluator reads the field
weights separately on this support. -/
def fixedProductFiniteTableSupportProgram :
    Program (FixedProductFiniteTableWord P) (FixedProductQuadraticNetworkWord P)
      (fixedProductFiniteTableWordBits P) (fixedProductQuadraticNetworkEncoding P) := by
  let packets := listBitEncoding (fixedProductFiniteTableBits P)
  let tail := projectSecond U_presentedQuadraticFixedProductFiniteTableRead (prodBitEncoding U_presentedQuadraticFixedProductFiniteTableRead packets)
  let count := projectFirst U_presentedQuadraticFixedProductFiniteTableRead (prodBitEncoding U_presentedQuadraticFixedProductFiniteTableRead packets)
  let width := (projectFirst U_presentedQuadraticFixedProductFiniteTableRead packets).comp tail
  let rows := (flattenFramedList (prodBitEncoding (listBitEncoding Ids) N_presentedQuadraticFixedProductFiniteTableRead)).comp
    ((mapFramedList (projectFirst fixedProductFiniteTableRowsBits
      (prodBitEncoding Ids (listBitEncoding (listBitEncoding P.bitEncoding))))).comp
      ((projectSecond U_presentedQuadraticFixedProductFiniteTableRead packets).comp tail))
  let defaults := constant (fixedProductFiniteTableWordBits P)
    (prodBitEncoding P.bitEncoding (prodBitEncoding (listBitEncoding P.bitEncoding)
      (listBitEncoding (listBitEncoding P.bitEncoding)))) (1,[],[])
  exact count.fanout ((width.fanout rows).fanout defaults)

/-- The support program computes the support of a finite table. -/
@[simp] theorem fixedProductFiniteTableSupportProgram_run
    (input : FixedProductFiniteTableWord P) :
    (fixedProductFiniteTableSupportProgram P).run input =
      (input.1,((input.2.1,(input.2.2.map Prod.fst).flatten),(1,[],[]))) := by
  simp only [fixedProductFiniteTableSupportProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,mapFramedList_run,flattenFramedList_run,constant_run]
  rfl

variable {G : Type*} [AddCommGroup G] (C : FixedAffineProductPresentation G)
  (basis : Fin d ≃ G)

/-- Decode the original vertex colours, then multiply the table
entries at the issued positions. Every edge occurrence has its own
packet even when several occurrences share their endpoints. -/
def fixedProductFiniteTableProductProgram :
    Program (FixedProductFiniteTableWord P × List ℕ) P.K
      (prodBitEncoding (fixedProductFiniteTableWordBits P) W) P.bitEncoding := by
  let packets := listBitEncoding (fixedProductFiniteTableBits P)
  let word := projectFirst (fixedProductFiniteTableWordBits P) W
  let flat := projectSecond (fixedProductFiniteTableWordBits P) W
  let count := (projectFirst U_presentedQuadraticFixedProductFiniteTableRead (prodBitEncoding U_presentedQuadraticFixedProductFiniteTableRead packets)).comp word
  let sites := ((projectSecond U_presentedQuadraticFixedProductFiniteTableRead packets).comp (projectSecond U_presentedQuadraticFixedProductFiniteTableRead (prodBitEncoding U_presentedQuadraticFixedProductFiniteTableRead packets))).comp word
  let labels := (C.decodeLabelWordProgram basis).comp ((unaryMarkers.comp count).fanout flat)
  exact P.fieldListProduct.comp
    ((retainedWordRow (fixedProductFiniteTableReadProgram P)).comp (labels.fanout sites))

/-- The product program reads the product of the table entries at an assignment. -/
@[simp] theorem fixedProductFiniteTableProductProgram_read
    (input : FixedProductFiniteTableWord P) (assignment : Fin input.1 → Fin d) :
    (fixedProductFiniteTableProductProgram P C basis).run
      (input,C.encodeLabelWord basis (List.ofFn fun i => (assignment i).val)) =
      (input.2.2.map (fixedProductFiniteTableRead P (List.ofFn fun i => (assignment i).val))).prod := by
  simp only [fixedProductFiniteTableProductProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,unaryMarkers,C.decodeLabelWordProgram_run,
    C.decodeLabelWord_encode_typed basis assignment _ (List.length_replicate ..),
    retainedWordRow_run,P.fieldListProduct_run,fixedProductFiniteTableReadProgram_run]

end SymPlGH.Bridge
