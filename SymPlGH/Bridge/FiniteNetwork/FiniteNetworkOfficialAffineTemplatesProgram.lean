module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkFixedAffineTemplateLookup
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Source-paid affine templates at official occurrences

The official closed code prints its shore-tagged palette labels in
vertex order. The source-paid program enumerates those labels and
copies each coupon's fixed numeric affine equation templates. Empty
blocks represent non-affine coupons under the exact fixed masks.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkOfficialAffineTemplatesProgram := natBitEncoding
abbrev B_finiteNetworkOfficialAffineTemplatesProgram := boolBitEncoding
abbrev FiniteNetworkOfficialAffineTemplatesProgram.Label := prodBitEncoding B_finiteNetworkOfficialAffineTemplatesProgram N_finiteNetworkOfficialAffineTemplatesProgram
open FiniteNetworkOfficialAffineTemplatesProgram
abbrev FiniteNetworkOfficialAffineTemplatesProgram.Term := prodBitEncoding N_finiteNetworkOfficialAffineTemplatesProgram N_finiteNetworkOfficialAffineTemplatesProgram
abbrev FiniteNetworkOfficialAffineTemplatesProgram.Terms := listBitEncoding Term
abbrev FiniteNetworkOfficialAffineTemplatesProgram.Block := listBitEncoding Terms
abbrev FiniteNetworkOfficialAffineTemplatesProgram.IndexedLabel := prodBitEncoding N_finiteNetworkOfficialAffineTemplatesProgram Label
abbrev FiniteNetworkOfficialAffineTemplatesProgram.IndexedBlock := prodBitEncoding N_finiteNetworkOfficialAffineTemplatesProgram Block

/-- Read one numbered official coupon label and attach its fixed
numeric affine equation block. -/
noncomputable def finiteNetworkAffineTemplateOccurrenceProgram
    (tables : FiniteNetworkFixedAffineTemplateTables) :
    Program (ℕ × (Bool × ℕ))
      (ℕ × List (List (ℕ × ℕ)))
      IndexedLabel IndexedBlock := by
  let vertex : Program _ ℕ IndexedLabel N_finiteNetworkOfficialAffineTemplatesProgram :=
    projectFirst N_finiteNetworkOfficialAffineTemplatesProgram Label
  let label : Program _ (Bool × ℕ) IndexedLabel Label :=
    projectSecond N_finiteNetworkOfficialAffineTemplatesProgram Label
  exact vertex.fanout
    ((finiteNetworkFixedAffineTemplateLookupProgram tables).comp
      label)

/-- The template occurrence program pairs a vertex with the template of its label. -/
@[simp] theorem finiteNetworkAffineTemplateOccurrenceProgram_run
    (tables : FiniteNetworkFixedAffineTemplateTables)
    (vertex : ℕ) (label : Bool × ℕ) :
    (finiteNetworkAffineTemplateOccurrenceProgram tables).run
      (vertex, label) =
      (vertex, finiteNetworkFixedAffineTemplateAt tables label) := by
  change (vertex,
      (finiteNetworkFixedAffineTemplateLookupProgram tables).run label) = _
  rw [finiteNetworkFixedAffineTemplateLookupProgram_run]

/-- Source-paid enumeration of all official occurrence blocks, with
the fixed template table compiled into the program. -/
noncomputable def finiteNetworkOfficialAffineTemplatesProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkFixedAffineTemplateTables) :
    Program (PlaneInput P)
      (List (ℕ × List (List (ℕ × ℕ))))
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
      (planeInputBitEncoding P)
      (listBitEncoding IndexedLabel) :=
    (enumerateFramedList Label).comp labels
  exact (mapFramedList
    (finiteNetworkAffineTemplateOccurrenceProgram tables)).comp
      indexed

/-- The official templates program lists the affine templates of a plane input. -/
@[simp] theorem finiteNetworkOfficialAffineTemplatesProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkFixedAffineTemplateTables)
    (input : PlaneInput P) :
    (finiteNetworkOfficialAffineTemplatesProgram P tables).run
      input =
      (closedRawLabelRows input.val).mapIdx fun vertex label =>
        (vertex, finiteNetworkFixedAffineTemplateAt tables label) := by
  unfold finiteNetworkOfficialAffineTemplatesProgram
  simp only [Program.comp, Function.comp_apply,
    mapFramedList_run, enumerateFramedList_run]
  change ((closedRawLabelRows input.val).mapIdx
      (fun vertex label => (vertex, label))).map
        (finiteNetworkAffineTemplateOccurrenceProgram tables).run = _
  simp only [List.mapIdx_eq_ofFn, List.map_ofFn]
  congr 1

end SymPlGH.Bridge
