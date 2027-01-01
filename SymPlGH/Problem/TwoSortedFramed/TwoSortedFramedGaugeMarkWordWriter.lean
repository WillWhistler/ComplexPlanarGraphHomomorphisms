module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeMarkWordMachine
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeFieldWriter

/-!
# Costed degree-dependent field-word translation

A typed field-word selector expands each mark occurrence according to
its vertex degree. Numeric selectors pay for the complete translated
row output; typed selectors certify that every printed label belongs
to the target finite palette.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PairProjectionMachines
open SymPlGH
open SymPlGH.Complexity.Structured

abbrev TwoSortedFramedGaugeMarkWordWriter.FnNatBits := natBitEncoding
open TwoSortedFramedGaugeMarkWordWriter
abbrev TwoSortedFramedGaugeMarkWordWriter.FnRowBits := listBitEncoding FnNatBits
abbrev TwoSortedFramedGaugeMarkWordWriter.FnRowsBits := listBitEncoding FnRowBits
abbrev TwoSortedFramedGaugeMarkWordWriter.FnMarkPairBits := prodBitEncoding FnRowsBits FnRowsBits
abbrev TwoSortedFramedGaugeMarkWordWriter.FnGraphBits := publicInputBits

theorem sourceRows_to_local_word :
    FP BitEncoding.nat.list.list (BitEncoding.ofLocal FnRowsBits)
      (id : MarkRows → MarkRows) := by
  let localRow := BitEncoding.ofLocal FnRowBits
  let mapRows := PlanarHom.ListMapMachines.fp_map
    BitEncoding.nat.list localRow id
      (PlanarHom.LocalListRecode.fp_recode BitEncoding.nat)
  have h := mapRows.comp (PlanarHom.LocalListRecode.fp_recode localRow)
  exact h.congr (by intro rows; simp)

def degreeExpandedMarkRowsProgram
    (word : ℕ → ℕ → List ℕ)
    (hword : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => word p.1 p.2)) :
    Program (MarkRows × MarkRows) MarkRows
      (prodBitEncoding FnRowsBits FnRowsBits) FnRowsBits := by
  let input := BitEncoding.ofLocal (prodBitEncoding FnRowsBits FnRowsBits)
  let leftLocal : FP input (BitEncoding.ofLocal FnRowsBits) Prod.fst :=
    FP.ofLocalProgram (projectFirst FnRowsBits FnRowsBits)
  let rightLocal : FP input (BitEncoding.ofLocal FnRowsBits) Prod.snd :=
    FP.ofLocalProgram (projectSecond FnRowsBits FnRowsBits)
  let left := leftLocal.comp fieldedCanonicalRows_to_source
  let right := rightLocal.comp fieldedCanonicalRows_to_source
  have hsource : FP input BitEncoding.nat.list.list
      (fun p => degreeExpandedMarkRows word p.1 p.2) :=
    (left.pair right).comp (degreeExpandedMarkRows_fp word hword)
  have hlocal := hsource.comp sourceRows_to_local_word
  exact hlocal.toLocalProgram FnRowsBits (by intro rows; rfl)

/-- Rebuild a canonical graph-and-rows record after replacing each
source mark by its degree-dependent target word. -/
noncomputable def degreeExpandedRecordProgram
    (leftWord rightWord : ℕ → ℕ → List ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => leftWord p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => rightWord p.1 p.2)) :
    Program (PlaneInput × (MarkRows × MarkRows))
      (PlaneInput × (MarkRows × MarkRows))
      canonicalRecordBits canonicalRecordBits := by
  let graph := projectFirst FnGraphBits FnMarkPairBits
  let marks := projectSecond FnGraphBits FnMarkPairBits
  let sourceLeft := (projectFirst FnRowsBits FnRowsBits).comp marks
  let sourceRight := (projectSecond FnRowsBits FnRowsBits).comp marks
  let incidence := incidenceGaugeRecordProgram.comp graph
  let incidencePair := (projectSecond FnGraphBits FnMarkPairBits).comp incidence
  let incidenceLeft := (projectFirst FnRowsBits FnRowsBits).comp incidencePair
  let incidenceRight := (projectSecond FnRowsBits FnRowsBits).comp incidencePair
  let left := (degreeExpandedMarkRowsProgram leftWord hleft).comp
    (incidenceLeft.fanout sourceLeft)
  let right := (degreeExpandedMarkRowsProgram rightWord hright).comp
    (incidenceRight.fanout sourceRight)
  exact graph.fanout (left.fanout right)

/-- The degree-expanded record program expands each mark row by its degree. -/
@[simp] theorem degreeExpandedRecordProgram_run
    (leftWord rightWord : ℕ → ℕ → List ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => leftWord p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => rightWord p.1 p.2))
    (input : PlaneInput × (MarkRows × MarkRows)) :
    (degreeExpandedRecordProgram leftWord rightWord hleft hright).run input =
      (input.1,
        (degreeExpandedMarkRows leftWord input.1.val.leftIncidenceRows input.2.1,
         degreeExpandedMarkRows rightWord input.1.val.rightIncidenceRows input.2.2)) := by
  rfl

def fieldedDegreeExpandedRecordProgram
    {l r : ℕ} (Q : Presentation l r)
    (leftWord rightWord : ℕ → ℕ → List ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => leftWord p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => rightWord p.1 p.2)) :
    Program (FieldedInput Q) (PlaneInput × (MarkRows × MarkRows))
      (fieldedInputBits Q) canonicalRecordBits :=
  (degreeExpandedRecordProgram leftWord rightWord hleft hright).comp
    (fieldedCanonicalRecordProgram Q)

private theorem fieldedDegreeExpandedRecordProgram_run
    {l r : ℕ} (Q : Presentation l r)
    (leftWord rightWord : ℕ → ℕ → List ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => leftWord p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => rightWord p.1 p.2))
    (input : FieldedInput Q) :
    (fieldedDegreeExpandedRecordProgram Q leftWord rightWord hleft hright).run input =
      (input.graph,
        (List.ofFn (fun v : Fin input.graph.val.leftVertices =>
          ((input.leftMarks v).map Fin.val).flatMap
            (leftWord (input.graph.val.leftDegree v))),
         List.ofFn (fun v : Fin input.graph.val.rightVertices =>
          ((input.rightMarks v).map Fin.val).flatMap
            (rightWord (input.graph.val.rightDegree v))))) := by
  change (degreeExpandedRecordProgram leftWord rightWord hleft hright).run
      ((fieldedCanonicalRecordProgram Q).run input) = _
  rw [fieldedCanonicalRecordProgram_run, degreeExpandedRecordProgram_run]
  simp only [FieldedInput.publicRecord]
  rw [GraphCode.leftIncidenceRows_eq_ofFn,
    GraphCode.rightIncidenceRows_eq_ofFn]
  simp only [degreeExpandedMarkRows_ofFn]

/-- The fielded query obtained by replacing each occurrence with its
typed degree-dependent word. -/
def degreeExpandedFieldedInput {l r : ℕ}
    (Q P : Presentation l r)
    (leftMap : ℕ → Fin Q.leftFields.length → List (Fin P.leftFields.length))
    (rightMap : ℕ → Fin Q.rightFields.length → List (Fin P.rightFields.length))
    (input : FieldedInput Q) : FieldedInput P where
  graph := input.graph
  leftMarks := fun v => (input.leftMarks v).flatMap
    (leftMap (input.graph.val.leftDegree v))
  rightMarks := fun v => (input.rightMarks v).flatMap
    (rightMap (input.graph.val.rightDegree v))

theorem fieldedDegreeExpandedRecordProgram_eq_publicRecord
    {l r : ℕ} (Q P : Presentation l r)
    (leftMap : ℕ → Fin Q.leftFields.length → List (Fin P.leftFields.length))
    (rightMap : ℕ → Fin Q.rightFields.length → List (Fin P.rightFields.length))
    (leftWord rightWord : ℕ → ℕ → List ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => leftWord p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => rightWord p.1 p.2))
    (hleftEq : ∀ d mark,
      leftWord d mark.val = (leftMap d mark).map Fin.val)
    (hrightEq : ∀ d mark,
      rightWord d mark.val = (rightMap d mark).map Fin.val)
    (input : FieldedInput Q) :
    (fieldedDegreeExpandedRecordProgram Q leftWord rightWord hleft hright).run input =
      (degreeExpandedFieldedInput Q P leftMap rightMap input).publicRecord := by
  rw [fieldedDegreeExpandedRecordProgram_run]
  simp only [FieldedInput.publicRecord, degreeExpandedFieldedInput,
    Prod.mk.injEq, true_and]
  constructor
  · congr 1
    funext v
    simp only [List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro mark _
    exact hleftEq _ mark
  · congr 1
    funext v
    simp only [List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro mark _
    exact hrightEq _ mark

/-- Physically rewrite the official fielded input using costed
degree-dependent finite words of target labels. -/
noncomputable def degreeExpandedFieldedInputProgram
    {l r : ℕ} (Q P : Presentation l r)
    (leftMap : ℕ → Fin Q.leftFields.length → List (Fin P.leftFields.length))
    (rightMap : ℕ → Fin Q.rightFields.length → List (Fin P.rightFields.length))
    (leftWord rightWord : ℕ → ℕ → List ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => leftWord p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => rightWord p.1 p.2))
    (hleftEq : ∀ d mark,
      leftWord d mark.val = (leftMap d mark).map Fin.val)
    (hrightEq : ∀ d mark,
      rightWord d mark.val = (rightMap d mark).map Fin.val) :
    Program (FieldedInput Q) (FieldedInput P)
      (fieldedInputBits Q) (fieldedInputBits P) := by
  let record := fieldedDegreeExpandedRecordProgram Q
    leftWord rightWord hleft hright
  let certified := (record.transport
    (fun input => (degreeExpandedFieldedInput Q P leftMap rightMap input).publicRecord)
    (fieldedDegreeExpandedRecordProgram_eq_publicRecord Q P
      leftMap rightMap leftWord rightWord hleft hright hleftEq hrightEq)).certifyOutput
        (fun input => (degreeExpandedFieldedInput Q P leftMap rightMap input).publicRecord_valid)
  exact (certifiedRecordToFieldedProgram P).comp certified

/-- The writer replaces each mark of the fielded input by its degree-indexed mark word. -/
@[simp] theorem degreeExpandedFieldedInputProgram_run
    {l r : ℕ} (Q P : Presentation l r)
    (leftMap : ℕ → Fin Q.leftFields.length → List (Fin P.leftFields.length))
    (rightMap : ℕ → Fin Q.rightFields.length → List (Fin P.rightFields.length))
    (leftWord rightWord : ℕ → ℕ → List ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => leftWord p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat.list (fun p => rightWord p.1 p.2))
    (hleftEq : ∀ d mark,
      leftWord d mark.val = (leftMap d mark).map Fin.val)
    (hrightEq : ∀ d mark,
      rightWord d mark.val = (rightMap d mark).map Fin.val)
    (input : FieldedInput Q) :
    (degreeExpandedFieldedInputProgram Q P leftMap rightMap
      leftWord rightWord hleft hright hleftEq hrightEq).run input =
        degreeExpandedFieldedInput Q P leftMap rightMap input := by
  apply FieldedInput.publicRecord_injective P
  simp only [degreeExpandedFieldedInputProgram, Program.comp_run,
    certifiedRecordToFieldedProgram_run,
    CertifiedFieldedRecord.toFieldedInput_publicRecord]
  rfl

end SymPlGH.TwoSorted
