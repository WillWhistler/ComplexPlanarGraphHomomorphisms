module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductRootExtensionEvaluator
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Local affine-quadratic packets for a fixed-product network

Each local packet carries affine rows on the common coordinate word,
a scalar, unary generator phases, and a polarization table. Local
table entries missing from a row default to one, matching the exact
fixed-field coefficient-word evaluator. The global compiler preserves
the ordered affine-row concatenation and multiplies the scalar and
every phase/polarization cell across all local packets.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_presentedQuadraticFixedProductLocalNetwork := natBitEncoding
abbrev U_presentedQuadraticFixedProductLocalNetwork := unaryNatBitEncoding
abbrev Pair_presentedQuadraticFixedProductLocalNetwork := prodBitEncoding N_presentedQuadraticFixedProductLocalNetwork N_presentedQuadraticFixedProductLocalNetwork
abbrev Row_presentedQuadraticFixedProductLocalNetwork := prodBitEncoding (listBitEncoding Pair_presentedQuadraticFixedProductLocalNetwork) N_presentedQuadraticFixedProductLocalNetwork
abbrev Rows_presentedQuadraticFixedProductLocalNetwork := listBitEncoding Row_presentedQuadraticFixedProductLocalNetwork
noncomputable abbrev E_presentedQuadraticFixedProductLocalNetwork {d : ℕ}
    (P : Presentation d) := P.bitEncoding
noncomputable abbrev EL_presentedQuadraticFixedProductLocalNetwork {d : ℕ}
    (P : Presentation d) := listBitEncoding (E_presentedQuadraticFixedProductLocalNetwork P)
noncomputable abbrev ELL_presentedQuadraticFixedProductLocalNetwork {d : ℕ}
    (P : Presentation d) := listBitEncoding (EL_presentedQuadraticFixedProductLocalNetwork P)

/-- One local factor already expressed in the fixed common-modulus
coordinates of the entire network. A palette client can print
one such packet from each fixed local signature. -/
abbrev FixedProductLocalQuadraticPacket
    {d : ℕ} (P : Presentation d) :=
  List FiniteNetworkCyclicSmith.NumericRow ×
    (P.K × (List P.K × List (List P.K)))

noncomputable abbrev LocalMetaEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (E_presentedQuadraticFixedProductLocalNetwork P)
    (prodBitEncoding (EL_presentedQuadraticFixedProductLocalNetwork P) (ELL_presentedQuadraticFixedProductLocalNetwork P))

/-- The bit encoding of `FixedProductLocalQuadraticPacket P`. -/
noncomputable abbrev fixedProductLocalQuadraticPacketEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (FixedProductLocalQuadraticPacket P) :=
  prodBitEncoding Rows_presentedQuadraticFixedProductLocalNetwork (LocalMetaEncoding P)

noncomputable abbrev LocalPacketEncoding
    {d : ℕ} (P : Presentation d) :=
  fixedProductLocalQuadraticPacketEncoding P
noncomputable abbrev LocalPacketsEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding (LocalPacketEncoding P)

/-- The physical edge count and the common-modulus coordinate width
are both unary-paid; each local packet is framed separately. -/
abbrev FixedProductLocalQuadraticNetworkWord
    {d : ℕ} (P : Presentation d) :=
  ℕ × (ℕ × List (FixedProductLocalQuadraticPacket P))

/-- The bit encoding of `FixedProductLocalQuadraticNetworkWord P`. -/
noncomputable abbrev fixedProductLocalQuadraticNetworkEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (FixedProductLocalQuadraticNetworkWord P) :=
  prodBitEncoding U_presentedQuadraticFixedProductLocalNetwork
    (prodBitEncoding U_presentedQuadraticFixedProductLocalNetwork
      (listBitEncoding
        (fixedProductLocalQuadraticPacketEncoding P)))

/-- Ordered conjunction of every local affine row. -/
def fixedProductLocalRows
    {d : ℕ} {P : Presentation d}
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    List FiniteNetworkCyclicSmith.NumericRow :=
  (packets.map Prod.fst).flatten

/-- The exact product of all local scalar values. -/
def fixedProductLocalScalar
    {d : ℕ} {P : Presentation d}
    (packets : List (FixedProductLocalQuadraticPacket P)) : P.K :=
  (packets.map fun packet => packet.2.1).prod

/-- A local unary phase defaults to one beyond its printed row. -/
def fixedProductLocalPhaseEntry
    {d : ℕ} {P : Presentation d}
    (packet : FixedProductLocalQuadraticPacket P)
    (index : ℕ) : P.K :=
  packet.2.2.1[index]?.getD 1

/-- A local polarization cell defaults to one beyond either printed
row bound. The row order is generator first, then generator second. -/
def fixedProductLocalPolarEntry
    {d : ℕ} {P : Presentation d}
    (packet : FixedProductLocalQuadraticPacket P)
    (first second : ℕ) : P.K :=
  ((packet.2.2.2[first]?.getD [])[second]?).getD 1

/-- The exact product of all local unary phases at one coordinate. -/
def fixedProductLocalPhaseAt
    {d : ℕ} {P : Presentation d}
    (packets : List (FixedProductLocalQuadraticPacket P))
    (index : ℕ) : P.K :=
  (packets.map fun packet =>
    fixedProductLocalPhaseEntry packet index).prod

/-- The exact product of all local polarization cells at one ordered
coordinate pair. -/
def fixedProductLocalPolarAt
    {d : ℕ} {P : Presentation d}
    (packets : List (FixedProductLocalQuadraticPacket P))
    (first second : ℕ) : P.K :=
  (packets.map fun packet =>
    fixedProductLocalPolarEntry packet first second).prod

/-- The source-paid printer retains original local row order and
frame boundaries before flattening. -/
noncomputable def fixedProductLocalRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program (List (FixedProductLocalQuadraticPacket P))
      (List FiniteNetworkCyclicSmith.NumericRow)
      (listBitEncoding
        (fixedProductLocalQuadraticPacketEncoding P))
      Rows_presentedQuadraticFixedProductLocalNetwork :=
  (flattenFramedList Row_presentedQuadraticFixedProductLocalNetwork).comp
    (mapFramedList
      (projectFirst Rows_presentedQuadraticFixedProductLocalNetwork (LocalMetaEncoding P)))

/-- `fixedProductLocalRowsProgram` computes `fixedProductLocalRows`. -/
@[simp] theorem fixedProductLocalRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    (fixedProductLocalRowsProgram P).run packets =
      fixedProductLocalRows packets := by
  rfl

/-- The source-paid global scalar is a fixed-field framed-list
product; an empty network has scalar one. -/
noncomputable def fixedProductLocalScalarProgram
    {d : ℕ} (P : Presentation d) :
    Program (List (FixedProductLocalQuadraticPacket P))
      P.K
      (listBitEncoding
        (fixedProductLocalQuadraticPacketEncoding P))
      P.bitEncoding :=
  P.fieldListProduct.comp
    (mapFramedList
      ((projectFirst P.bitEncoding
        (prodBitEncoding (EL_presentedQuadraticFixedProductLocalNetwork P) (ELL_presentedQuadraticFixedProductLocalNetwork P))).comp
        (projectSecond Rows_presentedQuadraticFixedProductLocalNetwork (LocalMetaEncoding P))))

/-- `fixedProductLocalScalarProgram` computes `fixedProductLocalScalar`. -/
@[simp] theorem fixedProductLocalScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    (fixedProductLocalScalarProgram P).run packets =
      fixedProductLocalScalar packets := by
  rfl

/-- Standard-TM2 readout of one local unary phase cell. -/
noncomputable def fixedProductLocalPhaseEntryProgram
    {d : ℕ} (P : Presentation d) :
    Program (ℕ × FixedProductLocalQuadraticPacket P) P.K
      (prodBitEncoding N_presentedQuadraticFixedProductLocalNetwork (LocalPacketEncoding P))
      (E_presentedQuadraticFixedProductLocalNetwork P) := by
  let index : Program _ ℕ _ N_presentedQuadraticFixedProductLocalNetwork :=
    projectFirst N_presentedQuadraticFixedProductLocalNetwork (LocalPacketEncoding P)
  let packet : Program _ (FixedProductLocalQuadraticPacket P) _
      (LocalPacketEncoding P) :=
    projectSecond N_presentedQuadraticFixedProductLocalNetwork (LocalPacketEncoding P)
  let metadata : Program _
      (P.K × (List P.K × List (List P.K))) _
      (LocalMetaEncoding P) :=
    (projectSecond Rows_presentedQuadraticFixedProductLocalNetwork (LocalMetaEncoding P)).comp packet
  let table : Program _ (List P.K × List (List P.K)) _
      (prodBitEncoding (EL_presentedQuadraticFixedProductLocalNetwork P) (ELL_presentedQuadraticFixedProductLocalNetwork P)) :=
    (projectSecond (E_presentedQuadraticFixedProductLocalNetwork P)
      (prodBitEncoding (EL_presentedQuadraticFixedProductLocalNetwork P) (ELL_presentedQuadraticFixedProductLocalNetwork P))).comp metadata
  let phases : Program _ (List P.K) _ (EL_presentedQuadraticFixedProductLocalNetwork P) :=
    (projectFirst (EL_presentedQuadraticFixedProductLocalNetwork P) (ELL_presentedQuadraticFixedProductLocalNetwork P)).comp table
  exact (selectFramedListGetD (E_presentedQuadraticFixedProductLocalNetwork P) 1).comp
    (index.fanout phases)

/-- `fixedProductLocalPhaseEntryProgram` computes `fixedProductLocalPhaseEntry`. -/
@[simp] theorem fixedProductLocalPhaseEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (index : ℕ)
    (packet : FixedProductLocalQuadraticPacket P) :
    (fixedProductLocalPhaseEntryProgram P).run
      (index, packet) =
      fixedProductLocalPhaseEntry packet index := by
  rfl

/-- Standard-TM2 readout of one local polarization cell, including
the default-one rule for absent rows and absent entries. -/
noncomputable def fixedProductLocalPolarEntryProgram
    {d : ℕ} (P : Presentation d) :
    Program ((ℕ × ℕ) × FixedProductLocalQuadraticPacket P) P.K
      (prodBitEncoding Pair_presentedQuadraticFixedProductLocalNetwork (LocalPacketEncoding P))
      (E_presentedQuadraticFixedProductLocalNetwork P) := by
  let indices : Program _ (ℕ × ℕ) _ Pair_presentedQuadraticFixedProductLocalNetwork :=
    projectFirst Pair_presentedQuadraticFixedProductLocalNetwork (LocalPacketEncoding P)
  let first : Program _ ℕ _ N_presentedQuadraticFixedProductLocalNetwork :=
    (projectFirst N_presentedQuadraticFixedProductLocalNetwork N_presentedQuadraticFixedProductLocalNetwork).comp indices
  let second : Program _ ℕ _ N_presentedQuadraticFixedProductLocalNetwork :=
    (projectSecond N_presentedQuadraticFixedProductLocalNetwork N_presentedQuadraticFixedProductLocalNetwork).comp indices
  let packet : Program _ (FixedProductLocalQuadraticPacket P) _
      (LocalPacketEncoding P) :=
    projectSecond Pair_presentedQuadraticFixedProductLocalNetwork (LocalPacketEncoding P)
  let metadata : Program _
      (P.K × (List P.K × List (List P.K))) _
      (LocalMetaEncoding P) :=
    (projectSecond Rows_presentedQuadraticFixedProductLocalNetwork (LocalMetaEncoding P)).comp packet
  let table : Program _ (List P.K × List (List P.K)) _
      (prodBitEncoding (EL_presentedQuadraticFixedProductLocalNetwork P) (ELL_presentedQuadraticFixedProductLocalNetwork P)) :=
    (projectSecond (E_presentedQuadraticFixedProductLocalNetwork P)
      (prodBitEncoding (EL_presentedQuadraticFixedProductLocalNetwork P) (ELL_presentedQuadraticFixedProductLocalNetwork P))).comp metadata
  let polar : Program _ (List (List P.K)) _ (ELL_presentedQuadraticFixedProductLocalNetwork P) :=
    (projectSecond (EL_presentedQuadraticFixedProductLocalNetwork P) (ELL_presentedQuadraticFixedProductLocalNetwork P)).comp table
  let row : Program _ (List P.K) _ (EL_presentedQuadraticFixedProductLocalNetwork P) :=
    (selectFramedListGetD (EL_presentedQuadraticFixedProductLocalNetwork P) []).comp
      (first.fanout polar)
  exact (selectFramedListGetD (E_presentedQuadraticFixedProductLocalNetwork P) 1).comp
    (second.fanout row)

/-- `fixedProductLocalPolarEntryProgram` computes `fixedProductLocalPolarEntry`. -/
@[simp] theorem fixedProductLocalPolarEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (first second : ℕ)
    (packet : FixedProductLocalQuadraticPacket P) :
    (fixedProductLocalPolarEntryProgram P).run
      ((first, second), packet) =
      fixedProductLocalPolarEntry packet first second := by
  rfl

/-- One printed global phase is the exact fixed-field product of all
local phase entries. An empty packet list prints one. -/
noncomputable def fixedProductLocalPhaseAtProgram
    {d : ℕ} (P : Presentation d) :
    Program (ℕ × List (FixedProductLocalQuadraticPacket P)) P.K
      (prodBitEncoding N_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)) (E_presentedQuadraticFixedProductLocalNetwork P) :=
  P.fieldListProduct.comp
    (retainedWordRow (fixedProductLocalPhaseEntryProgram P))

/-- `fixedProductLocalPhaseAtProgram` computes `fixedProductLocalPhaseAt`. -/
@[simp] theorem fixedProductLocalPhaseAtProgram_run
    {d : ℕ} (P : Presentation d)
    (index : ℕ)
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    (fixedProductLocalPhaseAtProgram P).run
      (index, packets) =
      fixedProductLocalPhaseAt packets index := by
  rfl

/-- One printed global polarization cell is the exact fixed-field
product of all local cells, including their default-one values. -/
noncomputable def fixedProductLocalPolarAtProgram
    {d : ℕ} (P : Presentation d) :
    Program ((ℕ × ℕ) ×
      List (FixedProductLocalQuadraticPacket P)) P.K
      (prodBitEncoding Pair_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)) (E_presentedQuadraticFixedProductLocalNetwork P) :=
  P.fieldListProduct.comp
    (retainedWordRow (fixedProductLocalPolarEntryProgram P))

/-- `fixedProductLocalPolarAtProgram` computes `fixedProductLocalPolarAt`. -/
@[simp] theorem fixedProductLocalPolarAtProgram_run
    {d : ℕ} (P : Presentation d)
    (first second : ℕ)
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    (fixedProductLocalPolarAtProgram P).run
      ((first, second), packets) =
      fixedProductLocalPolarAt packets first second := by
  rfl

/-- The complete global unary phase row, ordered by common-modulus
coordinate index. -/
def fixedProductLocalPhases
    {d : ℕ} {P : Presentation d}
    (width : ℕ)
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    List P.K :=
  (List.range width).map
    (fixedProductLocalPhaseAt packets)

/-- The complete global polarization square, with row-major ordering
and the same unary-paid width on both axes. -/
def fixedProductLocalPolarRows
    {d : ℕ} {P : Presentation d}
    (width : ℕ)
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    List (List P.K) :=
  (List.range width).map fun first =>
    (List.range width).map fun second =>
      fixedProductLocalPolarAt packets first second

/-- Standard-TM2 printer for the complete phase row. -/
noncomputable def fixedProductLocalPhasesProgram
    {d : ℕ} (P : Presentation d) :
    Program (ℕ × List (FixedProductLocalQuadraticPacket P))
      (List P.K)
      (prodBitEncoding U_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P))
      (EL_presentedQuadraticFixedProductLocalNetwork P) := by
  let width : Program _ ℕ _ U_presentedQuadraticFixedProductLocalNetwork :=
    projectFirst U_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)
  let packets : Program _ (List (FixedProductLocalQuadraticPacket P)) _
      (LocalPacketsEncoding P) :=
    projectSecond U_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)
  let indices : Program _ (List ℕ) _ (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork) :=
    unaryRange.comp width
  let client : Program
      (List (FixedProductLocalQuadraticPacket P) × ℕ)
      P.K
      (prodBitEncoding (LocalPacketsEncoding P) N_presentedQuadraticFixedProductLocalNetwork)
      (E_presentedQuadraticFixedProductLocalNetwork P) :=
    (fixedProductLocalPhaseAtProgram P).comp
      (swapProduct (LocalPacketsEncoding P) N_presentedQuadraticFixedProductLocalNetwork)
  exact (retainedWordRow client).comp
    (packets.fanout indices)

/-- `fixedProductLocalPhasesProgram` computes `fixedProductLocalPhases`. -/
@[simp] theorem fixedProductLocalPhasesProgram_run
    {d : ℕ} (P : Presentation d)
    (width : ℕ)
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    (fixedProductLocalPhasesProgram P).run
      (width, packets) =
      fixedProductLocalPhases width packets := by
  simp [fixedProductLocalPhasesProgram,
    fixedProductLocalPhases]

/-- A fixed first coordinate and a framed second-coordinate range
are combined with the retained packet list to print one polar row. -/
noncomputable def fixedProductLocalPolarRowProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (ℕ × (List (FixedProductLocalQuadraticPacket P) × List ℕ))
      (List P.K)
      (prodBitEncoding N_presentedQuadraticFixedProductLocalNetwork
        (prodBitEncoding (LocalPacketsEncoding P)
          (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork)))
      (EL_presentedQuadraticFixedProductLocalNetwork P) := by
  let Input := prodBitEncoding N_presentedQuadraticFixedProductLocalNetwork
    (prodBitEncoding (LocalPacketsEncoding P)
      (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork))
  let first : Program _ ℕ Input N_presentedQuadraticFixedProductLocalNetwork :=
    projectFirst N_presentedQuadraticFixedProductLocalNetwork
      (prodBitEncoding (LocalPacketsEncoding P)
        (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork))
  let tail : Program _
      (List (FixedProductLocalQuadraticPacket P) × List ℕ)
      Input
      (prodBitEncoding (LocalPacketsEncoding P)
        (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork)) :=
    projectSecond N_presentedQuadraticFixedProductLocalNetwork
      (prodBitEncoding (LocalPacketsEncoding P)
        (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork))
  let packets : Program _ (List (FixedProductLocalQuadraticPacket P))
      Input (LocalPacketsEncoding P) :=
    (projectFirst (LocalPacketsEncoding P)
      (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork)).comp tail
  let indices : Program _ (List ℕ) Input (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork) :=
    (projectSecond (LocalPacketsEncoding P)
      (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork)).comp tail
  let client : Program
      ((ℕ × List (FixedProductLocalQuadraticPacket P)) × ℕ)
      P.K
      (prodBitEncoding
        (prodBitEncoding N_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)) N_presentedQuadraticFixedProductLocalNetwork)
      (E_presentedQuadraticFixedProductLocalNetwork P) := by
    let retained : Program _
        (ℕ × List (FixedProductLocalQuadraticPacket P)) _
        (prodBitEncoding N_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)) :=
      projectFirst
        (prodBitEncoding N_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)) N_presentedQuadraticFixedProductLocalNetwork
    let second : Program _ ℕ _ N_presentedQuadraticFixedProductLocalNetwork :=
      projectSecond
        (prodBitEncoding N_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)) N_presentedQuadraticFixedProductLocalNetwork
    let i : Program _ ℕ _ N_presentedQuadraticFixedProductLocalNetwork :=
      (projectFirst N_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)).comp retained
    let sites : Program _
        (List (FixedProductLocalQuadraticPacket P)) _
        (LocalPacketsEncoding P) :=
      (projectSecond N_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)).comp retained
    exact (fixedProductLocalPolarAtProgram P).comp
      ((i.fanout second).fanout sites)
  exact (retainedWordRow client).comp
    ((first.fanout packets).fanout indices)

/-- The local polar row program lists the polar values of `first` with each index. -/
@[simp] theorem fixedProductLocalPolarRowProgram_run
    {d : ℕ} (P : Presentation d)
    (first : ℕ)
    (packets : List (FixedProductLocalQuadraticPacket P))
    (indices : List ℕ) :
    (fixedProductLocalPolarRowProgram P).run
      (first, (packets, indices)) =
      indices.map fun second =>
        fixedProductLocalPolarAt packets first second := by
  rfl

/-- Standard-TM2 printer for the complete polarization square. -/
noncomputable def fixedProductLocalPolarRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program (ℕ × List (FixedProductLocalQuadraticPacket P))
      (List (List P.K))
      (prodBitEncoding U_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P))
      (ELL_presentedQuadraticFixedProductLocalNetwork P) := by
  let width : Program _ ℕ _ U_presentedQuadraticFixedProductLocalNetwork :=
    projectFirst U_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)
  let packets : Program _ (List (FixedProductLocalQuadraticPacket P)) _
      (LocalPacketsEncoding P) :=
    projectSecond U_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)
  let indices : Program _ (List ℕ) _ (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork) :=
    unaryRange.comp width
  let context : Program _
      (List (FixedProductLocalQuadraticPacket P) × List ℕ) _
      (prodBitEncoding (LocalPacketsEncoding P)
        (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork)) :=
    packets.fanout indices
  let client : Program
      ((List (FixedProductLocalQuadraticPacket P) × List ℕ) × ℕ)
      (List P.K)
      (prodBitEncoding
        (prodBitEncoding (LocalPacketsEncoding P)
          (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork)) N_presentedQuadraticFixedProductLocalNetwork)
      (EL_presentedQuadraticFixedProductLocalNetwork P) :=
    (fixedProductLocalPolarRowProgram P).comp
      (swapProduct
        (prodBitEncoding (LocalPacketsEncoding P)
          (listBitEncoding N_presentedQuadraticFixedProductLocalNetwork)) N_presentedQuadraticFixedProductLocalNetwork)
  exact (retainedWordRow client).comp
    (context.fanout indices)

/-- `fixedProductLocalPolarRowsProgram` computes `fixedProductLocalPolarRows`. -/
@[simp] theorem fixedProductLocalPolarRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (width : ℕ)
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    (fixedProductLocalPolarRowsProgram P).run
      (width, packets) =
      fixedProductLocalPolarRows width packets := by
  simp [fixedProductLocalPolarRowsProgram,
    fixedProductLocalPolarRows]

/-- The actual global network word assembled from local packets. The
affine rows retain local packet order and original order within each
packet. -/
def fixedProductLocalAssembledNetwork
    {d : ℕ} {P : Presentation d}
    (input : FixedProductLocalQuadraticNetworkWord P) :
    FixedProductQuadraticNetworkWord P :=
  (input.1,
    ((input.2.1, fixedProductLocalRows input.2.2),
      (fixedProductLocalScalar input.2.2,
        (fixedProductLocalPhases input.2.1 input.2.2,
          fixedProductLocalPolarRows input.2.1 input.2.2))))

/-- Source-paid global assembly into the established fixed-product
quadratic evaluator input. Both the physical edge count and the
common-modulus width are unary-paid in the source. -/
noncomputable def fixedProductLocalAssembledNetworkProgram
    {d : ℕ} (P : Presentation d) :
    Program (FixedProductLocalQuadraticNetworkWord P)
      (FixedProductQuadraticNetworkWord P)
      (fixedProductLocalQuadraticNetworkEncoding P)
      (fixedProductQuadraticNetworkEncoding P) := by
  let Input := fixedProductLocalQuadraticNetworkEncoding P
  let Tail := prodBitEncoding U_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)
  let edges : Program _ ℕ Input U_presentedQuadraticFixedProductLocalNetwork :=
    projectFirst U_presentedQuadraticFixedProductLocalNetwork Tail
  let tail : Program _ (ℕ × List (FixedProductLocalQuadraticPacket P))
      Input Tail :=
    projectSecond U_presentedQuadraticFixedProductLocalNetwork Tail
  let width : Program _ ℕ Input U_presentedQuadraticFixedProductLocalNetwork :=
    (projectFirst U_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)).comp tail
  let packets : Program _
      (List (FixedProductLocalQuadraticPacket P))
      Input (LocalPacketsEncoding P) :=
    (projectSecond U_presentedQuadraticFixedProductLocalNetwork (LocalPacketsEncoding P)).comp tail
  let rows : Program _ (List FiniteNetworkCyclicSmith.NumericRow)
      Input Rows_presentedQuadraticFixedProductLocalNetwork :=
    (fixedProductLocalRowsProgram P).comp packets
  let scalar : Program _ P.K Input (E_presentedQuadraticFixedProductLocalNetwork P) :=
    (fixedProductLocalScalarProgram P).comp packets
  let phases : Program _ (List P.K) Input (EL_presentedQuadraticFixedProductLocalNetwork P) :=
    (fixedProductLocalPhasesProgram P).comp tail
  let polar : Program _ (List (List P.K)) Input (ELL_presentedQuadraticFixedProductLocalNetwork P) :=
    (fixedProductLocalPolarRowsProgram P).comp tail
  exact edges.fanout
    ((width.fanout rows).fanout
      (scalar.fanout (phases.fanout polar)))

/-- `fixedProductLocalAssembledNetworkProgram` computes `fixedProductLocalAssembledNetwork`. -/
@[simp] theorem fixedProductLocalAssembledNetworkProgram_run
    {d : ℕ} (P : Presentation d)
    (input : FixedProductLocalQuadraticNetworkWord P) :
    (fixedProductLocalAssembledNetworkProgram P).run input =
      fixedProductLocalAssembledNetwork input := by
  rcases input with ⟨edges, width, packets⟩
  simp [fixedProductLocalAssembledNetworkProgram,
    fixedProductLocalAssembledNetwork]

/-- The emitted unary phase row has exactly the declared width. -/
@[simp] theorem fixedProductLocalPhases_length
    {d : ℕ} {P : Presentation d}
    (width : ℕ)
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    (fixedProductLocalPhases width packets).length = width := by
  simp [fixedProductLocalPhases]

/-- The emitted polarization table is an exact square. -/
@[simp] theorem fixedProductLocalPolarRows_length
    {d : ℕ} {P : Presentation d}
    (width : ℕ)
    (packets : List (FixedProductLocalQuadraticPacket P)) :
    (fixedProductLocalPolarRows width packets).length = width := by
  simp [fixedProductLocalPolarRows]

end SymPlGH.Bridge
