module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRowsRecode
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedNumericWriter
public import PlanarHom.ListMapMachines
public import PlanarHom.ListMutationMachines

/-!
# Joining field marks to the intrinsic shore code

The bare graph writer supplies one shore indicator per vertex. Field
marks go before those reserved indicators. Their label block is
disjoint, so each shore indicator is shifted by the fixed field-palette
size while all vertices and edge occurrences stay in place.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives

abbrev TwoSortedFieldedMixedMerge.unaryEncoding := BitEncoding.nat.prod BitEncoding.nat
open TwoSortedFieldedMixedMerge
abbrev mergeInputEncoding :=
  MixedCode.encoding.prod
    (unaryEncoding.list.prod unaryEncoding.list)

/-- The mixed code with the field occurrences added and the existing unary labels shifted past the
    field labels. -/
def mergeFieldOccurrences (fieldCount : ℕ)
    (graph : MixedCode)
    (left right : List (ℕ × ℕ)) : MixedCode :=
  { graph with
    unaries := left ++ right ++
      graph.unaries.map
        (fun entry => (entry.1, fieldCount + entry.2)) }

/-- Join the source-paid field records to the costed intrinsic
shore code. The field-palette size is fixed by the language. -/
theorem fp_mergeFieldOccurrences (fieldCount : ℕ) :
    FP mergeInputEncoding MixedCode.encoding
      (fun input : MixedCode ×
        (List (ℕ × ℕ) × List (ℕ × ℕ)) =>
          mergeFieldOccurrences fieldCount
            input.1 input.2.1 input.2.2) := by
  let graph := fp_fst MixedCode.encoding
    (unaryEncoding.list.prod unaryEncoding.list)
  let marks := fp_snd MixedCode.encoding
    (unaryEncoding.list.prod unaryEncoding.list)
  let left := marks.comp
    (fp_fst unaryEncoding.list unaryEncoding.list)
  let right := marks.comp
    (fp_snd unaryEncoding.list unaryEncoding.list)
  let oldUnaries := graph.comp MixedCode.fp_unaries
  let shiftEntry : FP unaryEncoding unaryEncoding
      (fun entry : ℕ × ℕ =>
        (entry.1, fieldCount + entry.2)) := by
    let vertex := fp_fst BitEncoding.nat BitEncoding.nat
    let label := fp_snd BitEncoding.nat BitEncoding.nat
    let count := fp_const unaryEncoding BitEncoding.nat fieldCount
    exact vertex.pair ((count.pair label).comp
      PlanarHom.BinaryArithmetic.fp_addition)
  let shifted := oldUnaries.comp
    (PlanarHom.ListMapMachines.fp_map
      unaryEncoding unaryEncoding _ shiftEntry)
  let fields := (left.pair right).comp
    (PlanarHom.ListMutationMachines.fp_append unaryEncoding)
  let unaries := (fields.pair shifted).comp
    (PlanarHom.ListMutationMachines.fp_append unaryEncoding)
  let vertices := graph.comp MixedCode.fp_vertices
  let edges := graph.comp MixedCode.fp_edges
  exact (vertices.pair (edges.pair unaries)).transportOutput
    (by intro input; rfl)

/-- Merging the field occurrences into the marked mixed code gives the fielded mixed code. -/
theorem FieldedInput.mergeFieldOccurrences_eq_fieldedMixedCode
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    mergeFieldOccurrences
      (P.leftFields.length + P.rightFields.length)
      input.graph.markedMixedCode
      input.leftOccurrences input.rightOccurrences =
        input.fieldedMixedCode := by
  unfold mergeFieldOccurrences FieldedInput.fieldedMixedCode
    FieldedInput.fieldBaseCode PlaneInput.markedMixedCode
    withDomains
  simp [domainOccurrences,
    PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
    List.map_ofFn, Function.comp_def]

end SymPlGH.TwoSorted
