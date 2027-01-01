module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductFixedTables

/-!
# Fixed product-coordinate rows at official coupon occurrences

The closed official source prints its numbered palette labels. Each
label selects its fixed list of expanded common-modulus rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkAffineProductOfficialTemplates := natBitEncoding
abbrev B_finiteNetworkAffineProductOfficialTemplates := boolBitEncoding
abbrev FiniteNetworkAffineProductOfficialTemplates.Label := prodBitEncoding B_finiteNetworkAffineProductOfficialTemplates N_finiteNetworkAffineProductOfficialTemplates
open FiniteNetworkAffineProductOfficialTemplates
abbrev Triple_finiteNetworkAffineProductOfficialTemplates := prodBitEncoding N_finiteNetworkAffineProductOfficialTemplates (prodBitEncoding N_finiteNetworkAffineProductOfficialTemplates N_finiteNetworkAffineProductOfficialTemplates)
abbrev FiniteNetworkAffineProductOfficialTemplates.Spec := prodBitEncoding (listBitEncoding Triple_finiteNetworkAffineProductOfficialTemplates) N_finiteNetworkAffineProductOfficialTemplates
abbrev FiniteNetworkAffineProductOfficialTemplates.Block := listBitEncoding Spec
abbrev FiniteNetworkAffineProductOfficialTemplates.IndexedLabel := prodBitEncoding N_finiteNetworkAffineProductOfficialTemplates Label
abbrev FiniteNetworkAffineProductOfficialTemplates.IndexedBlock := prodBitEncoding N_finiteNetworkAffineProductOfficialTemplates Block

/-- Attach the fixed row block to a numbered official coupon label. -/
noncomputable def affineProductTemplateOccurrenceProgram
    (tables : FixedAffineProductTemplateTables) :
    Program (ℕ × (Bool × ℕ))
      (ℕ × List FixedAffineProductRowSpec)
      IndexedLabel IndexedBlock := by
  let vertex : Program _ ℕ IndexedLabel N_finiteNetworkAffineProductOfficialTemplates := projectFirst N_finiteNetworkAffineProductOfficialTemplates Label
  let label : Program _ (Bool × ℕ) IndexedLabel Label :=
    projectSecond N_finiteNetworkAffineProductOfficialTemplates Label
  exact vertex.fanout
    ((fixedAffineProductTemplateLookupProgram tables).comp label)

/-- The template occurrence program pairs a vertex with the template of its label. -/
@[simp] theorem affineProductTemplateOccurrenceProgram_run
    (tables : FixedAffineProductTemplateTables)
    (vertex : ℕ) (label : Bool × ℕ) :
    (affineProductTemplateOccurrenceProgram tables).run
      (vertex, label) =
      (vertex, fixedAffineProductTemplateAt tables label) := by
  simp [affineProductTemplateOccurrenceProgram]

/-- Source-paid enumeration of all official affine row blocks. -/
noncomputable def officialAffineProductTemplatesProgram
    {d : ℕ} (P : Presentation d)
    (tables : FixedAffineProductTemplateTables) :
    Program (PlaneInput P)
      (List (ℕ × List FixedAffineProductRowSpec))
      (planeInputBitEncoding P)
      (listBitEncoding IndexedBlock) := by
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let labels : Program _ (List (Bool × ℕ))
      (planeInputBitEncoding P) (listBitEncoding Label) :=
    ClosedLabelsUniform.program.comp erase
  let indexed : Program _ (List (ℕ × (Bool × ℕ)))
      (planeInputBitEncoding P) (listBitEncoding IndexedLabel) :=
    (enumerateFramedList Label).comp labels
  exact (mapFramedList
    (affineProductTemplateOccurrenceProgram tables)).comp indexed

/-- The templates program lists the template of each vertex. -/
@[simp] theorem officialAffineProductTemplatesProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FixedAffineProductTemplateTables)
    (input : PlaneInput P) :
    (officialAffineProductTemplatesProgram P tables).run input =
      (closedRawLabelRows input.val).mapIdx fun vertex label =>
        (vertex, fixedAffineProductTemplateAt tables label) := by
  unfold officialAffineProductTemplatesProgram
  simp only [Program.comp, Function.comp_apply,
    mapFramedList_run, enumerateFramedList_run]
  change ((closedRawLabelRows input.val).mapIdx
      (fun vertex label => (vertex, label))).map
        (affineProductTemplateOccurrenceProgram tables).run = _
  simp only [List.mapIdx_eq_ofFn, List.map_ofFn]
  congr 1

end SymPlGH.Bridge
