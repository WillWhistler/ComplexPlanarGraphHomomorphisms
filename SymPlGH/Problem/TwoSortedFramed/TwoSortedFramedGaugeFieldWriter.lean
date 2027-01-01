module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeMarkRowMachine
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRowsRecode

/-!
# Costed degree-dependent field translation

A fielded query carries a finite row of palette labels at each vertex.
This writer reads each vertex degree from the incidence rows, applies
a supplied polynomial-time label selector to every occurrence, and
prints the exact official fielded input for the translated palette.
The typed maps certify that all printed labels are in range.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted
open PlanarCounting.Statement
open PlanarHom.Complexity
open PairProjectionMachines
open SymPlGH
open SymPlGH.Complexity.Structured

abbrev TwoSortedFramedGaugeFieldWriter.FnNatBits := natBitEncoding
open TwoSortedFramedGaugeFieldWriter
abbrev TwoSortedFramedGaugeFieldWriter.FnRowBits := listBitEncoding FnNatBits
abbrev TwoSortedFramedGaugeFieldWriter.FnRowsBits := listBitEncoding FnRowBits
abbrev TwoSortedFramedGaugeFieldWriter.FnMarkPairBits := prodBitEncoding FnRowsBits FnRowsBits
abbrev TwoSortedFramedGaugeFieldWriter.FnGraphBits := publicInputBits

theorem sourceRows_to_local :
    FP BitEncoding.nat.list.list (BitEncoding.ofLocal FnRowsBits)
      (id : MarkRows → MarkRows) := by
  let localRow := BitEncoding.ofLocal FnRowBits
  let mapRows := PlanarHom.ListMapMachines.fp_map
    BitEncoding.nat.list localRow id
      (PlanarHom.LocalListRecode.fp_recode BitEncoding.nat)
  have h := mapRows.comp (PlanarHom.LocalListRecode.fp_recode localRow)
  exact h.congr (by intro rows; simp)

def degreeMappedMarkRowsProgram
    (label : ℕ → ℕ → ℕ)
    (hlabel : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => label p.1 p.2)) :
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
      (fun p => degreeMappedMarkRows label p.1 p.2) :=
    (left.pair right).comp (degreeMappedMarkRows_fp label hlabel)
  have hlocal := hsource.comp sourceRows_to_local
  exact hlocal.toLocalProgram FnRowsBits (by intro rows; rfl)

/-- Rebuild the canonical graph-and-rows record after translating
each field label according to its vertex degree. -/
noncomputable def degreeMappedRecordProgram
    (leftLabel rightLabel : ℕ → ℕ → ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => leftLabel p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => rightLabel p.1 p.2)) :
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
  let left := (degreeMappedMarkRowsProgram leftLabel hleft).comp
    (incidenceLeft.fanout sourceLeft)
  let right := (degreeMappedMarkRowsProgram rightLabel hright).comp
    (incidenceRight.fanout sourceRight)
  exact graph.fanout (left.fanout right)

/-- The degree mapped record program relabels each mark by its degree using the two label maps. -/
@[simp] theorem degreeMappedRecordProgram_run
    (leftLabel rightLabel : ℕ → ℕ → ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => leftLabel p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => rightLabel p.1 p.2))
    (input : PlaneInput × (MarkRows × MarkRows)) :
    (degreeMappedRecordProgram leftLabel rightLabel hleft hright).run input =
      (input.1,
        (degreeMappedMarkRows leftLabel input.1.val.leftIncidenceRows input.2.1,
         degreeMappedMarkRows rightLabel input.1.val.rightIncidenceRows input.2.2)) := by
  rfl

/-- On vertex-indexed rows, the incidence-row length is the supplied
degree, including for isolated vertices. -/
theorem degreeMappedMarkRows_ofFn {n : ℕ}
    (label : ℕ → ℕ → ℕ)
    (marks : Fin n → List ℕ) (degree : Fin n → ℕ) :
    degreeMappedMarkRows label
      (List.ofFn fun v => List.replicate (degree v) 0)
      (List.ofFn marks) =
      List.ofFn (fun v => (marks v).map (label (degree v))) := by
  apply List.ext_getElem
  · simp [degreeMappedMarkRows]
  · intro i hi hj
    have hin : i < n := by simpa [degreeMappedMarkRows] using hi
    have hgetD :
        (List.ofFn fun v : Fin n => List.replicate (degree v) 0).getD i [] =
          List.replicate (degree ⟨i, hin⟩) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hin])]
      simp
    simp only [degreeMappedMarkRows, List.getElem_map, List.getElem_zipIdx,
      List.getElem_ofFn, zero_add]
    rw [hgetD, List.length_replicate]

def fieldedDegreeMappedRecordProgram
    {l r : ℕ} (Q : Presentation l r)
    (leftLabel rightLabel : ℕ → ℕ → ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => leftLabel p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => rightLabel p.1 p.2)) :
    Program (FieldedInput Q) (PlaneInput × (MarkRows × MarkRows))
      (fieldedInputBits Q) canonicalRecordBits :=
  (degreeMappedRecordProgram leftLabel rightLabel hleft hright).comp
    (fieldedCanonicalRecordProgram Q)

private theorem fieldedDegreeMappedRecordProgram_run
    {l r : ℕ} (Q : Presentation l r)
    (leftLabel rightLabel : ℕ → ℕ → ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => leftLabel p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => rightLabel p.1 p.2))
    (input : FieldedInput Q) :
    (fieldedDegreeMappedRecordProgram Q leftLabel rightLabel hleft hright).run input =
      (input.graph,
        (List.ofFn (fun v : Fin input.graph.val.leftVertices =>
          ((input.leftMarks v).map Fin.val).map
            (leftLabel (input.graph.val.leftDegree v))),
         List.ofFn (fun v : Fin input.graph.val.rightVertices =>
          ((input.rightMarks v).map Fin.val).map
            (rightLabel (input.graph.val.rightDegree v))))) := by
  change (degreeMappedRecordProgram leftLabel rightLabel hleft hright).run
      ((fieldedCanonicalRecordProgram Q).run input) = _
  rw [fieldedCanonicalRecordProgram_run, degreeMappedRecordProgram_run]
  simp only [FieldedInput.publicRecord]
  rw [GraphCode.leftIncidenceRows_eq_ofFn,
    GraphCode.rightIncidenceRows_eq_ofFn]
  simp only [degreeMappedMarkRows_ofFn]

/-- The semantic query obtained by translating every field occurrence
according to the degree of its vertex. -/
def degreeMappedFieldedInput {l r : ℕ}
    (Q P : Presentation l r)
    (leftMap : ℕ → Fin Q.leftFields.length → Fin P.leftFields.length)
    (rightMap : ℕ → Fin Q.rightFields.length → Fin P.rightFields.length)
    (input : FieldedInput Q) : FieldedInput P where
  graph := input.graph
  leftMarks := fun v => (input.leftMarks v).map
    (leftMap (input.graph.val.leftDegree v))
  rightMarks := fun v => (input.rightMarks v).map
    (rightMap (input.graph.val.rightDegree v))

theorem fieldedDegreeMappedRecordProgram_eq_publicRecord
    {l r : ℕ} (Q P : Presentation l r)
    (leftMap : ℕ → Fin Q.leftFields.length → Fin P.leftFields.length)
    (rightMap : ℕ → Fin Q.rightFields.length → Fin P.rightFields.length)
    (leftLabel rightLabel : ℕ → ℕ → ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => leftLabel p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => rightLabel p.1 p.2))
    (hleftEq : ∀ d mark,
      leftLabel d mark.val = (leftMap d mark).val)
    (hrightEq : ∀ d mark,
      rightLabel d mark.val = (rightMap d mark).val)
    (input : FieldedInput Q) :
    (fieldedDegreeMappedRecordProgram Q leftLabel rightLabel hleft hright).run input =
      (degreeMappedFieldedInput Q P leftMap rightMap input).publicRecord := by
  rw [fieldedDegreeMappedRecordProgram_run]
  simp only [FieldedInput.publicRecord, degreeMappedFieldedInput,
    List.map_map, Prod.mk.injEq, true_and]
  constructor
  · congr 1
    funext v
    apply List.map_congr_left
    intro mark _
    exact hleftEq _ mark
  · congr 1
    funext v
    apply List.map_congr_left
    intro mark _
    exact hrightEq _ mark

/-- Physically rewrite every field occurrence using a costed selector
that can inspect the degree of its vertex. -/
noncomputable def degreeMappedFieldedInputProgram
    {l r : ℕ} (Q P : Presentation l r)
    (leftMap : ℕ → Fin Q.leftFields.length → Fin P.leftFields.length)
    (rightMap : ℕ → Fin Q.rightFields.length → Fin P.rightFields.length)
    (leftLabel rightLabel : ℕ → ℕ → ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => leftLabel p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => rightLabel p.1 p.2))
    (hleftEq : ∀ d mark,
      leftLabel d mark.val = (leftMap d mark).val)
    (hrightEq : ∀ d mark,
      rightLabel d mark.val = (rightMap d mark).val) :
    Program (FieldedInput Q) (FieldedInput P)
      (fieldedInputBits Q) (fieldedInputBits P) := by
  let record := fieldedDegreeMappedRecordProgram Q
    leftLabel rightLabel hleft hright
  let certified := (record.transport
    (fun input => (degreeMappedFieldedInput Q P leftMap rightMap input).publicRecord)
    (fieldedDegreeMappedRecordProgram_eq_publicRecord Q P
      leftMap rightMap leftLabel rightLabel hleft hright hleftEq hrightEq)).certifyOutput
        (fun input => (degreeMappedFieldedInput Q P leftMap rightMap input).publicRecord_valid)
  exact (certifiedRecordToFieldedProgram P).comp certified

/-- The writer relabels each mark of the fielded input by the degree-indexed map. -/
@[simp] theorem degreeMappedFieldedInputProgram_run
    {l r : ℕ} (Q P : Presentation l r)
    (leftMap : ℕ → Fin Q.leftFields.length → Fin P.leftFields.length)
    (rightMap : ℕ → Fin Q.rightFields.length → Fin P.rightFields.length)
    (leftLabel rightLabel : ℕ → ℕ → ℕ)
    (hleft : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => leftLabel p.1 p.2))
    (hright : FP (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat
      (fun p => rightLabel p.1 p.2))
    (hleftEq : ∀ d mark,
      leftLabel d mark.val = (leftMap d mark).val)
    (hrightEq : ∀ d mark,
      rightLabel d mark.val = (rightMap d mark).val)
    (input : FieldedInput Q) :
    (degreeMappedFieldedInputProgram Q P leftMap rightMap
      leftLabel rightLabel hleft hright hleftEq hrightEq).run input =
        degreeMappedFieldedInput Q P leftMap rightMap input := by
  apply FieldedInput.publicRecord_injective P
  simp only [degreeMappedFieldedInputProgram, Program.comp_run,
    certifiedRecordToFieldedProgram_run,
    CertifiedFieldedRecord.toFieldedInput_publicRecord]
  rfl

end SymPlGH.TwoSorted
