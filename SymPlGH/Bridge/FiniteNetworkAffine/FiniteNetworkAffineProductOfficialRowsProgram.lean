module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialTemplates
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductAnnihilatorRows
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid fixed product-coordinate affine rows

The official source enumerates its coupon occurrences. The fixed
palette tables supply expanded row templates; the physical raw code
resolves ports and the common-modulus product dimension. A missing
port is printed as an out-of-range variable, so the resulting numeric
system is invalid rather than silently dropping a constraint.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_finiteNetworkAffineProductOfficialRowsProgram := natBitEncoding
abbrev Pair_finiteNetworkAffineProductOfficialRowsProgram := prodBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram N_finiteNetworkAffineProductOfficialRowsProgram
abbrev Triple_finiteNetworkAffineProductOfficialRowsProgram := prodBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram Pair_finiteNetworkAffineProductOfficialRowsProgram
abbrev Triples_finiteNetworkAffineProductOfficialRowsProgram := listBitEncoding Triple_finiteNetworkAffineProductOfficialRowsProgram
abbrev FiniteNetworkAffineProductOfficialRowsProgram.Spec := prodBitEncoding Triples_finiteNetworkAffineProductOfficialRowsProgram N_finiteNetworkAffineProductOfficialRowsProgram
open FiniteNetworkAffineProductOfficialRowsProgram
abbrev FiniteNetworkAffineProductOfficialRowsProgram.Block := listBitEncoding Spec
abbrev FiniteNetworkAffineProductOfficialRowsProgram.IndexedBlock := prodBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram Block
abbrev FiniteNetworkAffineProductOfficialRowsProgram.MaybePair := optionBitEncoding Pair_finiteNetworkAffineProductOfficialRowsProgram
abbrev FiniteNetworkAffineProductOfficialRowsProgram.MaybePairs := listBitEncoding MaybePair
abbrev Row_finiteNetworkAffineProductOfficialRowsProgram := prodBitEncoding (listBitEncoding Pair_finiteNetworkAffineProductOfficialRowsProgram) N_finiteNetworkAffineProductOfficialRowsProgram
abbrev Rows_finiteNetworkAffineProductOfficialRowsProgram := listBitEncoding Row_finiteNetworkAffineProductOfficialRowsProgram
abbrev FiniteNetworkAffineProductOfficialRowsProgram.Blocks := listBitEncoding Rows_finiteNetworkAffineProductOfficialRowsProgram
abbrev DimMaybe := prodBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram MaybePair
abbrev FiniteNetworkAffineProductOfficialRowsProgram.RawVertex := prodBitEncoding rawCodeBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram
abbrev FiniteNetworkAffineProductOfficialRowsProgram.RawIndexedBlock := prodBitEncoding rawCodeBitEncoding IndexedBlock
abbrev RawVertexSpec := prodBitEncoding RawVertex Spec

/-- Missing physical ports become an out-of-range variable. -/
def affineProductNumericTerm (dimension : ℕ)
    (term : Option (ℕ × ℕ)) : ℕ × ℕ :=
  term.getD (dimension, 0)

/-- Standard-TM2 numeric conversion of one resolved term. -/
noncomputable def affineProductNumericTermProgram :
    Program (ℕ × Option (ℕ × ℕ)) (ℕ × ℕ)
      DimMaybe Pair_finiteNetworkAffineProductOfficialRowsProgram := by
  let dimension : Program _ ℕ DimMaybe N_finiteNetworkAffineProductOfficialRowsProgram := projectFirst N_finiteNetworkAffineProductOfficialRowsProgram MaybePair
  let term : Program _ (Option (ℕ × ℕ)) DimMaybe MaybePair :=
    projectSecond N_finiteNetworkAffineProductOfficialRowsProgram MaybePair
  let present : Program _ Bool DimMaybe boolBitEncoding :=
    (optionIsSome Pair_finiteNetworkAffineProductOfficialRowsProgram).comp term
  let pair : Program _ (ℕ × ℕ) DimMaybe Pair_finiteNetworkAffineProductOfficialRowsProgram :=
    (optionGetD Pair_finiteNetworkAffineProductOfficialRowsProgram (0, 0)).comp term
  let sentinel : Program _ (ℕ × ℕ) DimMaybe Pair_finiteNetworkAffineProductOfficialRowsProgram :=
    dimension.fanout (constant DimMaybe N_finiteNetworkAffineProductOfficialRowsProgram 0)
  exact (selectByBool Pair_finiteNetworkAffineProductOfficialRowsProgram).comp
    (present.fanout (pair.fanout sentinel))

/-- The numeric term program computes the numeric term. -/
@[simp] theorem affineProductNumericTermProgram_run
    (dimension : ℕ) (term : Option (ℕ × ℕ)) :
    affineProductNumericTermProgram.run (dimension, term) =
      affineProductNumericTerm dimension term := by
  cases term with
  | none => simp [affineProductNumericTermProgram,
      affineProductNumericTerm]
  | some pair => simp [affineProductNumericTermProgram,
      affineProductNumericTerm]

/-- Resolve one expanded row and retain its scaled target. -/
noncomputable def rawAffineProductNumericRowProgram
    (factorCount : ℕ) :
    Program (RawCode × (ℕ × FixedAffineProductRowSpec))
      NumericRow
      (prodBitEncoding rawCodeBitEncoding (prodBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram Spec))
      Row_finiteNetworkAffineProductOfficialRowsProgram := by
  let Source := prodBitEncoding rawCodeBitEncoding
    (prodBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram Spec)
  let code : Program _ RawCode Source rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding (prodBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram Spec)
  let tail : Program _ (ℕ × FixedAffineProductRowSpec) Source
      (prodBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram Spec) :=
    projectSecond rawCodeBitEncoding (prodBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram Spec)
  let vertex : Program _ ℕ Source N_finiteNetworkAffineProductOfficialRowsProgram := (projectFirst N_finiteNetworkAffineProductOfficialRowsProgram Spec).comp tail
  let spec : Program _ FixedAffineProductRowSpec Source Spec :=
    (projectSecond N_finiteNetworkAffineProductOfficialRowsProgram Spec).comp tail
  let terms : Program _ (List (ℕ × (ℕ × ℕ))) Source Triples_finiteNetworkAffineProductOfficialRowsProgram :=
    (projectFirst Triples_finiteNetworkAffineProductOfficialRowsProgram N_finiteNetworkAffineProductOfficialRowsProgram).comp spec
  let target : Program _ ℕ Source N_finiteNetworkAffineProductOfficialRowsProgram :=
    (projectSecond Triples_finiteNetworkAffineProductOfficialRowsProgram N_finiteNetworkAffineProductOfficialRowsProgram).comp spec
  let count : Program _ ℕ Source N_finiteNetworkAffineProductOfficialRowsProgram :=
    SidePortSort.rawEdgeCountProgram.comp code
  let fixedCount : Program _ ℕ Source N_finiteNetworkAffineProductOfficialRowsProgram :=
    constant Source N_finiteNetworkAffineProductOfficialRowsProgram factorCount
  let dimension : Program _ ℕ Source N_finiteNetworkAffineProductOfficialRowsProgram :=
    multiplication.comp (count.fanout fixedCount)
  let printed : Program _ (List (Option (ℕ × ℕ))) Source
      MaybePairs :=
    (rawAffineProductOccurrenceRowProgram factorCount).comp
      (code.fanout (vertex.fanout terms))
  let numeric : Program _ (List (ℕ × ℕ)) Source
      (listBitEncoding Pair_finiteNetworkAffineProductOfficialRowsProgram) :=
    (retainedWordRow affineProductNumericTermProgram).comp
      (dimension.fanout printed)
  exact numeric.fanout target

/-- The numeric row program writes the affine product row of a vertex. -/
@[simp] theorem rawAffineProductNumericRowProgram_run
    (factorCount : ℕ) (code : RawCode) (vertex : ℕ)
    (spec : FixedAffineProductRowSpec) :
    (rawAffineProductNumericRowProgram factorCount).run
      (code, (vertex, spec)) =
      (((rawAffineProductOccurrenceRowProgram factorCount).run
        (code, (vertex, spec.1))).map
          (affineProductNumericTerm
            (code.edgeCount * factorCount)), spec.2) := by
  simp [rawAffineProductNumericRowProgram, retainedWordRow_run,
    SidePortSort.rawEdgeCountProgram]

/-- Apply the physical row writer to every row of one coupon block. -/
noncomputable def rawAffineProductNumericBlockProgram
    (factorCount : ℕ) :
    Program (RawCode × (ℕ × List FixedAffineProductRowSpec))
      (List NumericRow)
      RawIndexedBlock Rows_finiteNetworkAffineProductOfficialRowsProgram := by
  let code : Program _ RawCode RawIndexedBlock
      rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding IndexedBlock
  let indexed : Program _ (ℕ × List FixedAffineProductRowSpec)
      RawIndexedBlock IndexedBlock :=
    projectSecond rawCodeBitEncoding IndexedBlock
  let vertex : Program _ ℕ RawIndexedBlock N_finiteNetworkAffineProductOfficialRowsProgram :=
    (projectFirst N_finiteNetworkAffineProductOfficialRowsProgram Block).comp indexed
  let specs : Program _ (List FixedAffineProductRowSpec)
      RawIndexedBlock Block :=
    (projectSecond N_finiteNetworkAffineProductOfficialRowsProgram Block).comp indexed
  let retained : Program _ (RawCode × ℕ)
      RawIndexedBlock RawVertex := code.fanout vertex
  let rowClient : Program _ NumericRow RawVertexSpec Row_finiteNetworkAffineProductOfficialRowsProgram := by
    let head : Program _ (RawCode × ℕ) RawVertexSpec RawVertex :=
      projectFirst RawVertex Spec
    let code : Program _ RawCode RawVertexSpec rawCodeBitEncoding :=
      (projectFirst rawCodeBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram).comp head
    let vertex : Program _ ℕ RawVertexSpec N_finiteNetworkAffineProductOfficialRowsProgram :=
      (projectSecond rawCodeBitEncoding N_finiteNetworkAffineProductOfficialRowsProgram).comp head
    let spec : Program _ FixedAffineProductRowSpec RawVertexSpec Spec :=
      projectSecond RawVertex Spec
    exact (rawAffineProductNumericRowProgram factorCount).comp
      (code.fanout (vertex.fanout spec))
  exact (retainedWordRow rowClient).comp (retained.fanout specs)

/-- The numeric block program computes the numeric terms of an occurrence. -/
@[simp] theorem rawAffineProductNumericBlockProgram_run
    (factorCount : ℕ) (code : RawCode) (vertex : ℕ)
    (specs : List FixedAffineProductRowSpec) :
    (rawAffineProductNumericBlockProgram factorCount).run
      (code, (vertex, specs)) =
      specs.map fun spec =>
        (rawAffineProductNumericRowProgram factorCount).run
          (code, (vertex, spec)) := by
  simp [rawAffineProductNumericBlockProgram, retainedWordRow_run]

/-- All official affine coupon rows, in vertex and fixed row order. -/
noncomputable def officialAffineProductRowsProgram
    {d : ℕ} (P : Presentation d)
    (factorCount : ℕ)
    (tables : FixedAffineProductTemplateTables) :
    Program (PlaneInput P) (List NumericRow)
      (planeInputBitEncoding P) Rows_finiteNetworkAffineProductOfficialRowsProgram := by
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let templates : Program _ (List (ℕ × List FixedAffineProductRowSpec))
      (planeInputBitEncoding P) (listBitEncoding IndexedBlock) :=
    officialAffineProductTemplatesProgram P tables
  let blocks : Program _ (List (List NumericRow))
      (planeInputBitEncoding P) Blocks :=
    (retainedWordRow
      (rawAffineProductNumericBlockProgram factorCount)).comp
        (erase.fanout templates)
  exact (flattenFramedList Row_finiteNetworkAffineProductOfficialRowsProgram).comp blocks

/-- The official rows program lists the affine product rows. -/
@[simp] theorem officialAffineProductRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (factorCount : ℕ)
    (tables : FixedAffineProductTemplateTables)
    (input : PlaneInput P) :
    (officialAffineProductRowsProgram P factorCount tables).run input =
      ((closedRawLabelRows input.val).mapIdx fun vertex label =>
        (fixedAffineProductTemplateAt tables label).map fun spec =>
          (rawAffineProductNumericRowProgram factorCount).run
            (input.val, (vertex, spec))).flatten := by
  simp [officialAffineProductRowsProgram,
    retainedWordRow_run, flattenFramedList_run]
  simp only [List.mapIdx_eq_ofFn, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp

end SymPlGH.Bridge
