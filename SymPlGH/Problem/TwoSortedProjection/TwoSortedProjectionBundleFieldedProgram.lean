module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundlePlaneProgram
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleMarkRows
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundlePublicWord
public import SymPlGH.Problem.TwoSorted.TwoSortedEmptyFieldWriter

/-!
# Source-paid official marked root-bundle input

The paid plane graph writer and two paid uniform mark-row writers
assemble a certified canonical record. Its lossless serializer prints
the exact official fielded query word for every checked plane source.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix

/-- The physical graph and one-row-per-centre marks form a certified
canonical fielded record with no source-dependent palette labels. -/
noncomputable def rootBundleMarkedRecordProgram
    {l r : ℕ} (P : Presentation r l)
    (mark : Fin P.leftFields.length) (k : ℕ) :
    Program RootBundlePlaneSource (CertifiedFieldedRecord P)
      rootBundlePlaneSourceBits
      (BitEncoding.restrict canonicalRecordBits
        (FieldedRecordValid P)) := by
  let graph := rootBundlePlaneProgram k
  let numeric := PlaneInput.publicToNumericProgram.comp graph
  let left := (singletonMarkRowsProgram mark.val).comp
    (GraphCode.leftCountProgram.comp numeric)
  let right := emptyMarkRowsProgram.comp
    (GraphCode.rightCountProgram.comp numeric)
  let record : Program RootBundlePlaneSource
      (PlaneInput × (MarkRows × MarkRows))
      rootBundlePlaneSourceBits canonicalRecordBits :=
    graph.fanout (left.fanout right)
  have hrecord (source : RootBundlePlaneSource) :
      record.run source =
        (gramTwoCentreRootBundleMarkedInput P mark
          source.val source.property k).publicRecord := by
    simp [record, graph, numeric, left, right,
      rootBundlePlaneProgram_run,
      gramTwoCentreRootBundleMarkedInput_publicRecord,
      PlaneInput.publicToNumericProgram,
      gramTwoCentreRootBundlePlaneInput, PlaneInput.swapShores,
      GraphCode.swapShores, graphCodeOfTypedLabelledEdges,
      gramTwoCentreTypedEdges, edgesOfCode_length]
  exact (record.transport
    (fun source : RootBundlePlaneSource =>
      (gramTwoCentreRootBundleMarkedInput P mark
        source.val source.property k).publicRecord)
    hrecord).certifyOutput (by
      intro source
      rw [Program.transport_run]
      exact (gramTwoCentreRootBundleMarkedInput P mark
        source.val source.property k).publicRecord_valid)

/-- Running `rootBundleMarkedRecordProgram` on `source` returns
    `(gramTwoCentreRootBundleMarkedInput P mark source.val source.property k).certifiedRecord`. -/
@[simp] theorem rootBundleMarkedRecordProgram_run
    {l r : ℕ} (P : Presentation r l)
    (mark : Fin P.leftFields.length) (k : ℕ)
    (source : RootBundlePlaneSource) :
    (rootBundleMarkedRecordProgram P mark k).run source =
      (gramTwoCentreRootBundleMarkedInput P mark
        source.val source.property k).certifiedRecord := by
  apply Subtype.ext
  rfl

/-- The source-paid canonical record prints the exact official
marked `FieldedInput` word. -/
noncomputable def rootBundleMarkedInputProgram
    {l r : ℕ} (P : Presentation r l)
    (mark : Fin P.leftFields.length) (k : ℕ) :
    Program RootBundlePlaneSource (FieldedInput P)
      rootBundlePlaneSourceBits (fieldedInputBits P) :=
  (certifiedRecordToFieldedProgram P).comp
    (rootBundleMarkedRecordProgram P mark k)

/-- The program writes the fielded input with `k` root bundles marked by `mark`. -/
@[simp] theorem rootBundleMarkedInputProgram_run
    {l r : ℕ} (P : Presentation r l)
    (mark : Fin P.leftFields.length) (k : ℕ)
    (source : RootBundlePlaneSource) :
    (rootBundleMarkedInputProgram P mark k).run source =
      gramTwoCentreRootBundleMarkedInput P mark
        source.val source.property k := by
  apply FieldedInput.publicRecord_injective P
  change ((rootBundleMarkedRecordProgram P mark k).run source).toFieldedInput.publicRecord = _
  rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
  rw [rootBundleMarkedRecordProgram_run]
  rfl

end SymPlGH.TwoSorted
