module

public import SymPlGH.Problem.TwoSorted.TwoSortedSingleResidueEdgeScale
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Reduction.StructuredFiniteQueryFP
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues

/-!
# Exact evaluation with one colour on each shore

A closed graph has one colour assignment. Its value is one fixed
factor per physical edge and one scalar per mark occurrence. The
record reader and fixed-field multiplication use the complete
encoded graph and mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity (FP)
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators

abbrev OneColourWordEvaluator.ValueBits (F : ExactFieldPresentation) : BitEncoding F.K :=
  valueBitEncoding F.toValueCodecPresentation
open OneColourWordEvaluator

abbrev OneColourWordEvaluator.RowBits := listBitEncoding natBitEncoding
abbrev OneColourWordEvaluator.RowsBits := listBitEncoding RowBits

def oneColourMarkProgram (F : ExactFieldPresentation) (fields : List (Fin 1 → F.K)) :
    Program ℕ F.K natBitEncoding (ValueBits F) :=
  fixedFiniteValueTableProgram natBitEncoding (ValueBits F) (List.range fields.length)
    (fun key => (fields[key]?.map (fun table => table 0)).getD 1) 1

private theorem oneColourMarkProgram_label (F : ExactFieldPresentation) (fields : List (Fin 1 → F.K))
    (label : Fin fields.length) :
    (oneColourMarkProgram F fields).run label.val = fields.get label 0 := by
  unfold oneColourMarkProgram
  rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.mpr label.isLt),
    List.getElem?_eq_getElem label.isLt]
  rfl

def oneColourRowProduct (F : ExactFieldPresentation) (fields : List (Fin 1 → F.K)) :
    Program (List ℕ) F.K RowBits (ValueBits F) :=
  (bitizedFieldListProductProgram F.toValueCodecPresentation).comp
    (mapFramedList (oneColourMarkProgram F fields))

set_option backward.isDefEq.respectTransparency false in
private theorem oneColourRowProduct_run (F : ExactFieldPresentation) (fields : List (Fin 1 → F.K))
    (word : List (Fin fields.length)) :
    (oneColourRowProduct F fields).run (word.map Fin.val) =
      (word.map fun mark => fields.get mark 0).prod := by
  simp only [oneColourRowProduct,Program.comp_run,bitizedFieldListProductProgram_run]
  change (((word.map Fin.val).map (oneColourMarkProgram F fields).run).prod) = _
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun label _ => oneColourMarkProgram_label F fields label))

def oneColourRowsProduct (F : ExactFieldPresentation) (fields : List (Fin 1 → F.K)) :
    Program MarkRows F.K RowsBits (ValueBits F) :=
  (bitizedFieldListProductProgram F.toValueCodecPresentation).comp
    (mapFramedList (oneColourRowProduct F fields))

set_option backward.isDefEq.respectTransparency false in
private theorem oneColourRowsProduct_run (F : ExactFieldPresentation) (fields : List (Fin 1 → F.K))
    {n : ℕ} (words : Fin n → List (Fin fields.length)) :
    (oneColourRowsProduct F fields).run (List.ofFn fun v => (words v).map Fin.val) =
      ∏ v, ((words v).map fun mark => fields.get mark 0).prod := by
  simp only [oneColourRowsProduct,Program.comp_run,bitizedFieldListProductProgram_run]
  change ((List.ofFn fun v => (words v).map Fin.val).map (oneColourRowProduct F fields).run).prod = _
  simp only [List.map_ofFn,Function.comp_apply,oneColourRowProduct_run,List.prod_ofFn]

/-- The unique colouring accounts for all edges and all mark words,
including empty rows and isolated sites. -/
theorem fieldedValue_oneColour (P : Presentation 1 1) (input : FieldedInput P) :
    fieldedValue P input = P.block 0 0 ^ input.graph.val.edges.length *
      (∏ v, ((input.leftMarks v).map (fun mark => P.leftFields.get mark 0)).prod) *
      (∏ v, ((input.rightMarks v).map (fun mark => P.rightFields.get mark 0)).prod) := by
  unfold fieldedValue
  simp only [Fintype.sum_unique,Fin.fin_one_eq_zero,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

/-- Evaluate the closed one-colour fielded problem by exact powers
and products in its fixed number field. -/
def oneColourFieldedProgram (P : Presentation 1 1) :
    Program (FieldedInput P) P.field.K (fieldedInputBits P) (ValueBits P.field) := by
  let graphBits := bitizedEncoding encodePlaneInput encodePlaneInput_injective
  let record := fieldedCanonicalRecordProgram P
  let graph := (PlaneInput.publicToNumericProgram.comp
    (projectFirst graphBits (prodBitEncoding RowsBits RowsBits))).comp record
  let rows := (projectSecond graphBits (prodBitEncoding RowsBits RowsBits)).comp record
  let edge := (graphEdgeScalarPowerProgram P.field (P.block 0 0)).comp graph
  let left := (oneColourRowsProduct P.field P.leftFields).comp ((projectFirst RowsBits RowsBits).comp rows)
  let right := (oneColourRowsProduct P.field P.rightFields).comp ((projectSecond RowsBits RowsBits).comp rows)
  let multiply := bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation
  exact multiply.comp ((multiply.comp (edge.fanout left)).fanout right)

set_option backward.isDefEq.respectTransparency false in
/-- Running `oneColourFieldedProgram` on `input` returns `fieldedValue P input`. -/
@[simp] theorem oneColourFieldedProgram_run (P : Presentation 1 1) (input : FieldedInput P) :
    (oneColourFieldedProgram P).run input = fieldedValue P input := by
  let record := (fieldedCanonicalRecordProgram P).run input
  change (bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation).run
    ((bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation).run
      ((graphEdgeScalarPowerProgram P.field (P.block 0 0)).run (PlaneInput.publicToNumericProgram.run record.1),
        (oneColourRowsProduct P.field P.leftFields).run record.2.1),
      (oneColourRowsProduct P.field P.rightFields).run record.2.2) = _
  dsimp only [record]
  rw [fieldedCanonicalRecordProgram_run]
  simp only [FieldedInput.publicRecord,bitizedFieldMultiplicationProgram_run,
    graphEdgeScalarPowerProgram_run,oneColourRowsProduct_run,fieldedValue_oneColour]
  rfl

/-- Restrict the actual fielded evaluator to any legal degree grades. -/
theorem residueValue_fp_of_oneColour {n : ℕ} (orderOne : n = 1)
    (P : Presentation n n) (R : ResiduePalette P) :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal (residueInputBits R))
      (PlanarHom.Complexity.BitEncoding.ofLocal (ValueBits P.field)) (residueValue R) := by
  subst n
  exact (FP.ofLocalProgram ((oneColourFieldedProgram P).restrictInput (predicate := R.Law))).congr
    (fun input => oneColourFieldedProgram_run P input.val)

end SymPlGH.TwoSorted
