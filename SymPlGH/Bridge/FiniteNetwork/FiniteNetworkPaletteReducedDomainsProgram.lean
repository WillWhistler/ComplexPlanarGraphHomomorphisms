module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialClosedReducedDomains
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Physical palette tables to occurrence domains

A physical table records one reduced tuple list per palette signature on
each bipartition side. The official closed-shape constructor orders its
vertices as left rows followed by right rows. This program looks up the
appropriate table block for every such vertex and emits the per-occurrence
domain frames consumed by the checked finite-network cup solver.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkPaletteReducedDomainsProgram := natBitEncoding
abbrev FiniteNetworkPaletteReducedDomainsProgram.LN := listBitEncoding N_finiteNetworkPaletteReducedDomainsProgram
open FiniteNetworkPaletteReducedDomainsProgram
abbrev FiniteNetworkPaletteReducedDomainsProgram.LLN := listBitEncoding LN
abbrev FiniteNetworkPaletteReducedDomainsProgram.LLLN := listBitEncoding LLN
abbrev U_finiteNetworkPaletteReducedDomainsProgram := listBitEncoding unitBitEncoding
abbrev FiniteNetworkPaletteReducedDomainsProgram.Label := prodBitEncoding boolBitEncoding N_finiteNetworkPaletteReducedDomainsProgram

/-- Left and right signature-domain tables, indexed by physical palette
label. One table entry is a finite list of physical port-label tuples. -/
abbrev FiniteNetworkPaletteDomains :=
  List (List (List ℕ)) × List (List (List ℕ))

/-- The bit encoding of `FiniteNetworkPaletteDomains`, as pairs of `LLLN` and `LLLN`. -/
abbrev finiteNetworkPaletteDomainsEncoding :
    BitEncoding FiniteNetworkPaletteDomains :=
  prodBitEncoding LLLN LLLN

/-- Total lookup on arbitrary physical tables and labels. On certified
inputs all palette labels are in range. -/
def finiteNetworkPaletteDomainAt
    (tables : FiniteNetworkPaletteDomains)
    (sideLabel : Bool × ℕ) : List (List ℕ) :=
  ((if sideLabel.1 then tables.2 else tables.1)[sideLabel.2]?).getD []

/-- Standard TM2 lookup of a palette signature's reduced tuple block. -/
noncomputable def finiteNetworkPaletteDomainLookupProgram :
    Program (FiniteNetworkPaletteDomains × (Bool × ℕ))
      (List (List ℕ))
      (prodBitEncoding finiteNetworkPaletteDomainsEncoding Label)
      LLN := by
  let tables : Program _ FiniteNetworkPaletteDomains
      (prodBitEncoding finiteNetworkPaletteDomainsEncoding Label)
      finiteNetworkPaletteDomainsEncoding :=
    projectFirst finiteNetworkPaletteDomainsEncoding Label
  let sideLabel : Program _ (Bool × ℕ)
      (prodBitEncoding finiteNetworkPaletteDomainsEncoding Label)
      Label :=
    projectSecond finiteNetworkPaletteDomainsEncoding Label
  let side : Program _ Bool
      (prodBitEncoding finiteNetworkPaletteDomainsEncoding Label)
      boolBitEncoding :=
    (projectFirst boolBitEncoding N_finiteNetworkPaletteReducedDomainsProgram).comp sideLabel
  let index : Program _ ℕ
      (prodBitEncoding finiteNetworkPaletteDomainsEncoding Label)
      N_finiteNetworkPaletteReducedDomainsProgram :=
    (projectSecond boolBitEncoding N_finiteNetworkPaletteReducedDomainsProgram).comp sideLabel
  let left : Program _ (List (List (List ℕ)))
      (prodBitEncoding finiteNetworkPaletteDomainsEncoding Label)
      LLLN :=
    (projectFirst LLLN LLLN).comp tables
  let right : Program _ (List (List (List ℕ)))
      (prodBitEncoding finiteNetworkPaletteDomainsEncoding Label)
      LLLN :=
    (projectSecond LLLN LLLN).comp tables
  let selected : Program _ (List (List (List ℕ)))
      (prodBitEncoding finiteNetworkPaletteDomainsEncoding Label)
      LLLN :=
    (selectByBool LLLN).comp (side.fanout (right.fanout left))
  exact (selectFramedListGetD LLN []).comp (index.fanout selected)

/-- The domain lookup program reads the palette domain of a side label. -/
@[simp] theorem finiteNetworkPaletteDomainLookupProgram_run
    (tables : FiniteNetworkPaletteDomains)
    (sideLabel : Bool × ℕ) :
    finiteNetworkPaletteDomainLookupProgram.run (tables, sideLabel) =
      finiteNetworkPaletteDomainAt tables sideLabel := by
  simp [finiteNetworkPaletteDomainLookupProgram,
    finiteNetworkPaletteDomainAt]

/-- Copy a fixed physical palette table to every occurrence in the
source's closed vertex order. -/
noncomputable def finiteNetworkPaletteDomainMapProgram :
    Program (FiniteNetworkPaletteDomains × List (Bool × ℕ))
      (List (List (List ℕ)))
      (prodBitEncoding finiteNetworkPaletteDomainsEncoding
        (listBitEncoding Label)) LLLN :=
  retainedWordRow finiteNetworkPaletteDomainLookupProgram

/-- The domain map program reads the palette domain of each label. -/
@[simp] theorem finiteNetworkPaletteDomainMapProgram_run
    (tables : FiniteNetworkPaletteDomains)
    (labels : List (Bool × ℕ)) :
    finiteNetworkPaletteDomainMapProgram.run (tables, labels) =
      labels.map (finiteNetworkPaletteDomainAt tables) := by
  simp [finiteNetworkPaletteDomainMapProgram]

/-- Physical input: an official planar bipartite code followed by the
two finite signature-domain tables. -/
noncomputable abbrev finiteNetworkOfficialPaletteDomainsInputEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (PlaneInput P × FiniteNetworkPaletteDomains) :=
  prodBitEncoding (planeInputBitEncoding P)
    finiteNetworkPaletteDomainsEncoding

/-- The source-paid compiler retains the official closed shape, prints
`d` global label markers, then copies one permitted-domain table block
per vertex in the exact left/right order of the statement code. -/
noncomputable def finiteNetworkOfficialPaletteDomainsProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P × FiniteNetworkPaletteDomains)
      FiniteNetworkReducedDomainsInput
      (finiteNetworkOfficialPaletteDomainsInputEncoding P)
      finiteNetworkReducedDomainsInputEncoding := by
  let plane : Program _ (PlaneInput P)
      (finiteNetworkOfficialPaletteDomainsInputEncoding P)
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P)
      finiteNetworkPaletteDomainsEncoding
  let tables : Program _ FiniteNetworkPaletteDomains
      (finiteNetworkOfficialPaletteDomainsInputEncoding P)
      finiteNetworkPaletteDomainsEncoding :=
    projectSecond (planeInputBitEncoding P)
      finiteNetworkPaletteDomainsEncoding
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let labels : Program _ (List (Bool × ℕ))
      (finiteNetworkOfficialPaletteDomainsInputEncoding P)
      (listBitEncoding Label) :=
    (ClosedLabelsUniform.program.comp erase).comp plane
  let shape : Program _ ShapeCode
      (finiteNetworkOfficialPaletteDomainsInputEncoding P)
      ShapeCode.rawBackedBitEncoding :=
    (finiteNetworkOfficialClosedShapeProgram P).comp plane
  let domains : Program _ (List (List (List ℕ)))
      (finiteNetworkOfficialPaletteDomainsInputEncoding P) LLLN :=
    finiteNetworkPaletteDomainMapProgram.comp
      (tables.fanout labels)
  let markers : Program _ (List Unit)
      (finiteNetworkOfficialPaletteDomainsInputEncoding P) U_finiteNetworkPaletteReducedDomainsProgram :=
    constant (finiteNetworkOfficialPaletteDomainsInputEncoding P)
      U_finiteNetworkPaletteReducedDomainsProgram (List.replicate d ())
  exact shape.fanout (markers.fanout domains)

/-- The palette domains program computes the closed network of the input with the occurrence
    domains read from the palette tables. -/
@[simp] theorem finiteNetworkOfficialPaletteDomainsProgram_run
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P × FiniteNetworkPaletteDomains) :
    (finiteNetworkOfficialPaletteDomainsProgram P).run input =
      (closedShape input.1.val input.1.property.1.2.2.1
          input.1.property.1.2.2.2,
        (List.replicate d (),
          (closedRawLabelRows input.1.val).map
            (finiteNetworkPaletteDomainAt input.2))) := rfl

end SymPlGH.Bridge
