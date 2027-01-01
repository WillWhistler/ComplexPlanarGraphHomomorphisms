module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryMarkerFold
public import SymPlGH.Bridge.ActualInsertionLabelBlocks
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionEncodingSize
public import SymPlGH.Diagram.CodeLabelledRawBackedEncoding
public import SymPlGH.Diagram.CodeLabelledEncodingSize
public import SymPlGH.Diagram.CodeEncoding
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Encoded size of fixed actual binary insertion prefixes

The erased parity bound in a physical host may be larger than the source
word. Size estimates therefore use the labels actually present in the
initial host and the one fixed gadget, together with the number of
processed markers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Encoding
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev Code := LabelledCode (fun _ => Bool × ℕ)
noncomputable abbrev BooleanCSPCaiFuOrderedBinaryGuardedSize.CodeBits := closedLabelledRawBackedBitEncoding
open BooleanCSPCaiFuOrderedBinaryGuardedSize

/-- An oriented insertion copies each output vertex label from either
the surviving host or the inserted gadget. The closed label encoding
does not depend on vertex arity. -/
private theorem inserted_closedLabelSize_le
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (bound : ℕ)
    (hhost : ∀ vertex : Fin input.host.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        (input.host.signatureCode vertex) ≤ bound)
    (hgadget : ∀ vertex : Fin input.gadget.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        (input.gadget.signatureCode vertex) ≤ bound)
    (vertex : Fin
      (LabelledCode.insertOrientedDependent input).shape.vertexCount) :
    (closedVertexLabelEncoding 0).size
      ((LabelledCode.insertOrientedDependent input).signatureCode vertex) ≤
        bound := by
  let index : Fin ((input.host.shape.vertexCount - 1) +
      input.gadget.shape.vertexCount) :=
    Fin.cast (insertOrientedDependent_vertexCount input) vertex
  have hlabel := congrFun (insertOrientedDependent_labelBlocks input) index
  have hcast :
      Fin.cast (insertOrientedDependent_vertexCount input).symm
        index = vertex := Fin.ext rfl
  rw [hcast] at hlabel
  rw [hlabel]
  refine Fin.addCases (fun survivor => ?_) (fun gadgetVertex => ?_) index
  · simpa only [Fin.addCases_left] using
      hhost ((input.host.shape.survivingVertexEquiv input.removed).symm
        survivor).val
  · simpa only [Fin.addCases_right] using hgadget gadgetVertex

/-- The fixed insertion machine keeps exactly the host or fixed gadget
label at every output vertex. -/
private theorem fixedBinaryActualInsertion_closedLabelSize_le
    (P : Presentation 2)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (input : CaiFuFixedBinaryActualSelectedInput)
    (bound : ℕ)
    (hhost : ∀ vertex : Fin input.val.code.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        (input.val.code.signatureCode vertex) ≤ bound)
    (hgadget : ∀ vertex : Fin actual.cert.labelledCode.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        (actual.cert.labelledCode.signatureCode vertex) ≤ bound)
    (vertex : Fin
      (actual.fixedBinaryActualInsertionProgram.run input).shape.vertexCount) :
    (closedVertexLabelEncoding 0).size
      ((actual.fixedBinaryActualInsertionProgram.run input).signatureCode
        vertex) ≤ bound := by
  change (closedVertexLabelEncoding 0).size
    ((LabelledCode.insertOrientedDependent
      (actual.fixedBinaryActualComponents input).toChecked).signatureCode
        vertex) ≤ bound
  apply inserted_closedLabelSize_le
    (actual.fixedBinaryActualComponents input).toChecked bound
  · exact hhost
  · exact hgadget

/-- Guarding the fixed insertion preserves any bound that covers the
current host labels and the one fixed gadget label row. -/
private theorem CaiFuEQcBinaryHost.step_closedLabelSize_le
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuEQcBinaryHost P table small) (bound : ℕ)
    (hstate : ∀ vertex : Fin state.val.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        (state.val.signatureCode vertex) ≤ bound)
    (hgadget : ∀ vertex : Fin actual.cert.labelledCode.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        (actual.cert.labelledCode.signatureCode vertex) ≤ bound) :
    ∀ vertex : Fin
      (state.step P table actual scalar hscalar htable).val.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        ((state.step P table actual scalar hscalar htable).val.signatureCode
          vertex) ≤ bound := by
  by_cases hpresent :
      (caiFuActualForeignPresentProgram P).run state.val = true
  · rw [CaiFuEQcBinaryHost.step_code, dite_eq_left hpresent]
    have hselected : ∀ vertex : Fin
        ((state.toPositive P table hpresent).firstSelected P table).val.code.shape.vertexCount,
        (closedVertexLabelEncoding 0).size
          (((state.toPositive P table hpresent).firstSelected P table).val.code.signatureCode
            vertex) ≤ bound := by
      rw [CaiFuEQcBinaryPositiveHost.firstSelected_code,
        CaiFuEQcBinaryHost.toPositive_code]
      exact hstate
    change ∀ vertex : Fin
        (actual.fixedBinaryActualInsertionProgram.run
          ((state.toPositive P table hpresent).firstSelected P table)).shape.vertexCount,
        (closedVertexLabelEncoding 0).size
          ((actual.fixedBinaryActualInsertionProgram.run
            ((state.toPositive P table hpresent).firstSelected P table)).signatureCode
              vertex) ≤ bound
    exact fun vertex => fixedBinaryActualInsertion_closedLabelSize_le
      P actual ((state.toPositive P table hpresent).firstSelected P table)
      bound hselected hgadget vertex
  · rw [CaiFuEQcBinaryHost.step_code, dite_eq_right hpresent]
    exact hstate

/-- Each label word occurs as one complete entry of the raw-backed
label table. -/
private theorem closedLabelSize_le_rawCodeSize
    (code : Code) (vertex : Fin code.shape.vertexCount) :
    (closedVertexLabelEncoding 0).size
      (code.signatureCode vertex) ≤ CodeBits.size code := by
  have hentry := finitePiBitEncoding_entry_size_le
    (fun index : Fin code.shape.vertexCount =>
      closedVertexLabelEncoding (code.shape.arity index))
    code.signatureCode vertex
  have hraw := LabelledCode.rawBackedBitEncoding_size
    closedVertexLabelEncoding code
  change CodeBits.size code =
    2 * ShapeCode.rawBackedBitEncoding.size code.shape + 1 +
      (finitePiBitEncoding
        (fun index : Fin code.shape.vertexCount =>
          closedVertexLabelEncoding (code.shape.arity index))).size
            code.signatureCode at hraw
  change (closedVertexLabelEncoding 0).size
      (code.signatureCode vertex) ≤
    (finitePiBitEncoding
      (fun index : Fin code.shape.vertexCount =>
        closedVertexLabelEncoding (code.shape.arity index))).size
          code.signatureCode at hentry
  omega

/-- Every marker prefix reuses labels from the initial source or the
fixed actual gadget. -/
private theorem caiFuEQcBinaryStateAfter_closedLabelSize_le
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (initial : CaiFuEQcBinaryHost P table small)
    (markers : List Unit) (bound : ℕ)
    (hinitial : ∀ vertex : Fin initial.val.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        (initial.val.signatureCode vertex) ≤ bound)
    (hgadget : ∀ vertex : Fin actual.cert.labelledCode.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        (actual.cert.labelledCode.signatureCode vertex) ≤ bound) :
    ∀ vertex : Fin
      (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
        initial markers).val.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        ((caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
          initial markers).val.signatureCode vertex) ≤ bound := by
  induction markers generalizing initial with
  | nil => exact hinitial
  | cons marker rest ih =>
      change ∀ vertex : Fin
        (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
          (initial.step P table actual scalar hscalar htable)
          rest).val.shape.vertexCount,
        (closedVertexLabelEncoding 0).size
          ((caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
            (initial.step P table actual scalar hscalar htable)
            rest).val.signatureCode vertex) ≤ bound
      exact ih _
        (initial.step_closedLabelSize_le P table actual scalar hscalar
          htable bound hinitial hgadget)

private theorem inserted_vertexCount_le
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ)) :
    (LabelledCode.insertOrientedDependent input).shape.vertexCount ≤
      input.host.shape.vertexCount + input.gadget.shape.vertexCount := by
  rw [LabelledCode.insertOrientedDependent_shape,
    ShapeCode.substituteReversedBoundary_vertexCount]
  omega

private theorem inserted_flagCount_le
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ)) :
    (LabelledCode.insertOrientedDependent input).shape.flag_count ≤
      input.host.shape.flag_count + input.gadget.shape.flag_count := by
  rw [LabelledCode.insertOrientedDependent_shape,
    ShapeCode.substituteReversedBoundary_flagCount]
  omega

/-- Gluing an ordered boundary can create at most one free circle per
interface port. This statement does not assume the stronger bipartite
same-shore cancellation. -/
private theorem inserted_circles_le
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ)) :
    (LabelledCode.insertOrientedDependent input).shape.circles ≤
      input.host.shape.circles + input.gadget.shape.circles +
        input.host.shape.arity input.removed := by
  let prepared := ShapeCode.prepareSubstitution
    input.host.shape input.hostWellFormed input.removed
    input.gadget.shape.reverseBoundary
    (input.gadget.shape.reverseBoundary_wellFormed
      input.gadgetWellFormed) input.interfaceEq
  have hbound := prepared.glueInterface_circles_le
  have hprepared : prepared.code.circles =
      input.host.shape.circles + input.gadget.shape.circles := by
    simp [prepared, ShapeCode.reverseBoundary]
  change (LabelledCode.insertOrientedDependent input).shape.circles ≤
    prepared.code.circles + input.host.shape.arity input.removed at hbound
  omega

private theorem fixedBinaryActualInsertion_vertexCount_le
    (P : Presentation 2) {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (input : CaiFuFixedBinaryActualSelectedInput) :
    (actual.fixedBinaryActualInsertionProgram.run input).shape.vertexCount ≤
      input.val.code.shape.vertexCount +
        actual.cert.labelledCode.shape.vertexCount := by
  change (LabelledCode.insertOrientedDependent
      (actual.fixedBinaryActualComponents input).toChecked).shape.vertexCount ≤
    input.val.code.shape.vertexCount +
      actual.cert.labelledCode.shape.vertexCount
  exact inserted_vertexCount_le _

private theorem fixedBinaryActualInsertion_flagCount_le
    (P : Presentation 2) {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (input : CaiFuFixedBinaryActualSelectedInput) :
    (actual.fixedBinaryActualInsertionProgram.run input).shape.flag_count ≤
      input.val.code.shape.flag_count +
        actual.cert.labelledCode.shape.flag_count := by
  change (LabelledCode.insertOrientedDependent
      (actual.fixedBinaryActualComponents input).toChecked).shape.flag_count ≤
    input.val.code.shape.flag_count +
      actual.cert.labelledCode.shape.flag_count
  exact inserted_flagCount_le _

private theorem fixedBinaryActualInsertion_circles_le
    (P : Presentation 2) {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (input : CaiFuFixedBinaryActualSelectedInput) :
    (actual.fixedBinaryActualInsertionProgram.run input).shape.circles ≤
      input.val.code.shape.circles +
        actual.cert.labelledCode.shape.circles + 3 := by
  let checked := (actual.fixedBinaryActualComponents input).toChecked
  have hbound := inserted_circles_le checked
  have harity : checked.host.shape.arity checked.removed = 2 :=
    input.property
  change (LabelledCode.insertOrientedDependent checked).shape.circles ≤
    checked.host.shape.circles + checked.gadget.shape.circles + 3
  omega

/-- One guarded physical step has a constant increment in vertex and
flag tables, and a fixed increment in the numeric circle counter. -/
private theorem CaiFuEQcBinaryHost.step_counts_le
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuEQcBinaryHost P table small) :
    (state.step P table actual scalar hscalar htable).val.shape.vertexCount ≤
        state.val.shape.vertexCount +
          actual.cert.labelledCode.shape.vertexCount ∧
    (state.step P table actual scalar hscalar htable).val.shape.flag_count ≤
        state.val.shape.flag_count +
          actual.cert.labelledCode.shape.flag_count ∧
    (state.step P table actual scalar hscalar htable).val.shape.circles ≤
        state.val.shape.circles +
          actual.cert.labelledCode.shape.circles + 3 := by
  by_cases hpresent :
      (caiFuActualForeignPresentProgram P).run state.val = true
  · rw [CaiFuEQcBinaryHost.step_code, dite_eq_left hpresent]
    let selected :=
      (state.toPositive P table hpresent).firstSelected P table
    have hselected : selected.val.code = state.val :=
      (CaiFuEQcBinaryPositiveHost.firstSelected_code P table
        (state.toPositive P table hpresent)).trans
        (CaiFuEQcBinaryHost.toPositive_code P table state hpresent)
    have hv := fixedBinaryActualInsertion_vertexCount_le P actual selected
    have hf := fixedBinaryActualInsertion_flagCount_le P actual selected
    have hc := fixedBinaryActualInsertion_circles_le P actual selected
    rw [hselected] at hv hf hc
    change
      (actual.fixedBinaryActualInsertionProgram.run selected).shape.vertexCount ≤
          state.val.shape.vertexCount +
            actual.cert.labelledCode.shape.vertexCount ∧
      (actual.fixedBinaryActualInsertionProgram.run selected).shape.flag_count ≤
          state.val.shape.flag_count +
            actual.cert.labelledCode.shape.flag_count ∧
      (actual.fixedBinaryActualInsertionProgram.run selected).shape.circles ≤
          state.val.shape.circles +
            actual.cert.labelledCode.shape.circles + 3
    exact ⟨hv, hf, hc⟩
  · rw [CaiFuEQcBinaryHost.step_code, dite_eq_right hpresent]
    exact ⟨by omega, by omega, by omega⟩

/-- Table dimensions and the numeric circle count grow linearly in
the number of consumed unit markers. -/
private theorem caiFuEQcBinaryStateAfter_counts_le
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (initial : CaiFuEQcBinaryHost P table small)
    (markers : List Unit) :
    (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
      initial markers).val.shape.vertexCount ≤
        initial.val.shape.vertexCount +
          markers.length * actual.cert.labelledCode.shape.vertexCount ∧
    (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
      initial markers).val.shape.flag_count ≤
        initial.val.shape.flag_count +
          markers.length * actual.cert.labelledCode.shape.flag_count ∧
    (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
      initial markers).val.shape.circles ≤
        initial.val.shape.circles +
          markers.length * (actual.cert.labelledCode.shape.circles + 3) := by
  induction markers generalizing initial with
  | nil => simp [caiFuEQcBinaryStateAfter, stateAfter]
  | cons marker rest ih =>
      have hstep := initial.step_counts_le P table actual scalar hscalar htable
      have htail := ih
        (initial.step P table actual scalar hscalar htable)
      change
        (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
          (initial.step P table actual scalar hscalar htable)
          rest).val.shape.vertexCount ≤
            initial.val.shape.vertexCount +
              (rest.length + 1) *
                actual.cert.labelledCode.shape.vertexCount ∧
        (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
          (initial.step P table actual scalar hscalar htable)
          rest).val.shape.flag_count ≤
            initial.val.shape.flag_count +
              (rest.length + 1) *
                actual.cert.labelledCode.shape.flag_count ∧
        (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
          (initial.step P table actual scalar hscalar htable)
          rest).val.shape.circles ≤
            initial.val.shape.circles +
              (rest.length + 1) *
                (actual.cert.labelledCode.shape.circles + 3)
      constructor
      · nlinarith [hstep.1, htail.1]
      constructor
      · nlinarith [hstep.2.1, htail.2.1]
      · nlinarith [hstep.2.2, htail.2.2]

private theorem CaiFuEQcBinaryHost.shapeTableItems_eq
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuEQcBinaryHost P table small) :
    shapeTableItems state.val =
      state.val.shape.vertexCount + 2 * state.val.shape.flag_count := by
  obtain ⟨large, _, host, hcode⟩ := state.property
  rw [← hcode]
  exact host.shapeTableItems_eq

private theorem caiFuEQcBinaryStateAfter_shapeTableItems_le
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (initial : CaiFuEQcBinaryHost P table small)
    (markers : List Unit) :
    shapeTableItems
      (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
        initial markers).val ≤
      shapeTableItems initial.val +
        markers.length *
          (actual.cert.labelledCode.shape.vertexCount +
            2 * actual.cert.labelledCode.shape.flag_count) := by
  have hcounts := caiFuEQcBinaryStateAfter_counts_le
    P table actual scalar hscalar htable initial markers
  rw [CaiFuEQcBinaryHost.shapeTableItems_eq,
    CaiFuEQcBinaryHost.shapeTableItems_eq]
  nlinarith [hcounts.1, hcounts.2.1]

private theorem caiFuEQcBinaryStateAfter_circleBits_le
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (initial : CaiFuEQcBinaryHost P table small)
    (markers : List Unit) :
    natBitEncoding.size
      (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
        initial markers).val.shape.circles ≤
      natBitEncoding.size initial.val.shape.circles +
        markers.length * (actual.cert.labelledCode.shape.circles + 3) := by
  have hcounts := (caiFuEQcBinaryStateAfter_counts_le
    P table actual scalar hscalar htable initial markers).2.2
  exact (natBitEncoding_size_mono hcounts).trans
    (natBitEncoding_size_add_le _ _)

private theorem shapeRawBits_le_rawCodeBits
    (code : Code) :
    ShapeCode.rawBackedBitEncoding.size code.shape ≤
      CodeBits.size code := by
  have hraw := LabelledCode.rawBackedBitEncoding_size
    closedVertexLabelEncoding code
  change CodeBits.size code =
    2 * ShapeCode.rawBackedBitEncoding.size code.shape + 1 +
      (finitePiBitEncoding
        (fun index : Fin code.shape.vertexCount =>
          closedVertexLabelEncoding (code.shape.arity index))).size
            code.signatureCode at hraw
  omega

private theorem CaiFuEQcBinaryHost.initial_shapeBudget
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuEQcBinaryHost P table small) :
    shapeTableItems state.val +
      natBitEncoding.size state.val.shape.circles ≤
        4 * CodeBits.size state.val := by
  obtain ⟨large, _, host, hcode⟩ := state.property
  have hbound := host.shapeTableItems_add_circleBits_le_rawShape
  rw [hcode] at hbound
  have hraw := shapeRawBits_le_rawCodeBits state.val
  omega

private theorem code_shapeBitSize_le_of_budget
    (code : Code) (coefficient x : ℕ)
    (hbudget : shapeTableItems code +
      natBitEncoding.size code.shape.circles + 1 ≤ coefficient * x) :
    ShapeCode.bitEncoding.size code.shape ≤
      1000 * (coefficient * x) ^ 3 := by
  have hshape := ShapeCode.bitEncoding_size_le_cubic_tableBits code.shape
  have hshape' : ShapeCode.bitEncoding.size code.shape ≤
      1000 * (shapeTableItems code +
        natBitEncoding.size code.shape.circles + 1) ^ 3 := by
    simpa only [shapeTableItems] using hshape
  exact hshape'.trans
    (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hbudget 3))

/-- Ordinary shape-table entries and the binary circle word fit in a
linear budget from the initial raw-backed host and marker count. -/
private theorem caiFuEQcBinaryStateAfter_shapeBudget_le
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (initial : CaiFuEQcBinaryHost P table small)
    (markers : List Unit) :
    shapeTableItems
      (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
        initial markers).val +
      natBitEncoding.size
        (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
          initial markers).val.shape.circles + 1 ≤
        (4 + actual.cert.labelledCode.shape.vertexCount +
          2 * actual.cert.labelledCode.shape.flag_count +
          actual.cert.labelledCode.shape.circles + 3) *
          (CodeBits.size initial.val + markers.length + 1) := by
  let final := caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
    initial markers
  let sourceBits := CodeBits.size initial.val
  let gadgetTable := actual.cert.labelledCode.shape.vertexCount +
    2 * actual.cert.labelledCode.shape.flag_count
  let gadgetCircles := actual.cert.labelledCode.shape.circles + 3
  let x := sourceBits + markers.length + 1
  let coefficient := 4 + actual.cert.labelledCode.shape.vertexCount +
    2 * actual.cert.labelledCode.shape.flag_count +
    actual.cert.labelledCode.shape.circles + 3
  change shapeTableItems final.val +
    natBitEncoding.size final.val.shape.circles + 1 ≤
      coefficient * x
  have htables := caiFuEQcBinaryStateAfter_shapeTableItems_le
    P table actual scalar hscalar htable initial markers
  have hcircles := caiFuEQcBinaryStateAfter_circleBits_le
    P table actual scalar hscalar htable initial markers
  have hinitial := CaiFuEQcBinaryHost.initial_shapeBudget P table initial
  change shapeTableItems final.val ≤
    shapeTableItems initial.val + markers.length * gadgetTable at htables
  change natBitEncoding.size final.val.shape.circles ≤
    natBitEncoding.size initial.val.shape.circles +
      markers.length * gadgetCircles at hcircles
  have hbudget :
      shapeTableItems final.val +
        natBitEncoding.size final.val.shape.circles + 1 ≤
          coefficient * x := by
    have hfirst :
        shapeTableItems final.val +
          natBitEncoding.size final.val.shape.circles + 1 ≤
        shapeTableItems initial.val +
          natBitEncoding.size initial.val.shape.circles +
          markers.length * (gadgetTable + gadgetCircles) + 1 := by
      calc
        _ ≤ (shapeTableItems initial.val +
              markers.length * gadgetTable) +
            (natBitEncoding.size initial.val.shape.circles +
              markers.length * gadgetCircles) + 1 := by omega
        _ = shapeTableItems initial.val +
              natBitEncoding.size initial.val.shape.circles +
              markers.length * (gadgetTable + gadgetCircles) + 1 := by ring
    have hsecond :
        shapeTableItems initial.val +
          natBitEncoding.size initial.val.shape.circles +
          markers.length * (gadgetTable + gadgetCircles) + 1 ≤
        4 * sourceBits +
          markers.length * (gadgetTable + gadgetCircles) + 1 := by
      dsimp only [sourceBits]
      omega
    have hthird :
        4 * sourceBits +
          markers.length * (gadgetTable + gadgetCircles) + 1 ≤
        coefficient * x := by
      have ha : 4 * sourceBits ≤ coefficient * sourceBits :=
        Nat.mul_le_mul_right sourceBits (by dsimp [coefficient]; omega)
      have hb : markers.length * (gadgetTable + gadgetCircles) ≤
          markers.length * coefficient :=
        Nat.mul_le_mul_left markers.length
          (by dsimp [coefficient]; omega)
      have hc : 1 ≤ coefficient := by dsimp [coefficient]; omega
      calc
        _ ≤ coefficient * sourceBits +
            markers.length * coefficient + coefficient := by omega
        _ = coefficient * x := by dsimp [x]; ring
    exact hfirst.trans (hsecond.trans hthird)
  exact hbudget

/-- The coefficient depends on the fixed actual binary code and is
independent of the erased source parity bound. -/
noncomputable def caiFuEQcBinaryGuardedSizeCoefficient
    (P : Presentation 2) {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false)) : ℕ :=
  let gadgetBits := CodeBits.size actual.cert.labelledCode
  let shapeFactor := 4 +
    actual.cert.labelledCode.shape.vertexCount +
    2 * actual.cert.labelledCode.shape.flag_count +
    actual.cert.labelledCode.shape.circles + 3
  2001 *
    (((2 * (gadgetBits + 1) + 5) *
      (1000 * shapeFactor ^ 3 + 1) + 1) ^ 3)

/-- Every prefix raw-backed host word has a degree-twelve bound in
the initial raw host word and the consumed marker count. -/
private theorem caiFuEQcBinaryStateAfter_rawBitSize_le
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (initial : CaiFuEQcBinaryHost P table small)
    (markers : List Unit) :
    CodeBits.size
      (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
        initial markers).val ≤
      caiFuEQcBinaryGuardedSizeCoefficient P actual *
        (CodeBits.size initial.val + markers.length + 1) ^ 12 := by
  let final := caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
    initial markers
  let sourceBits := CodeBits.size initial.val
  let gadgetBits := CodeBits.size actual.cert.labelledCode
  let labelBound := sourceBits + gadgetBits
  let x := sourceBits + markers.length + 1
  let shapeFactor := 4 +
    actual.cert.labelledCode.shape.vertexCount +
    2 * actual.cert.labelledCode.shape.flag_count +
    actual.cert.labelledCode.shape.circles + 3
  let directFactor := (2 * (gadgetBits + 1) + 5) *
    (1000 * shapeFactor ^ 3 + 1)
  change CodeBits.size final.val ≤
    (2001 * (directFactor + 1) ^ 3) * x ^ 12
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x hx
  have hx4 : 1 ≤ x ^ 4 := Nat.one_le_pow 4 x hx
  have hsource : sourceBits ≤ x := by dsimp [x]; omega
  have hgadgetMul : gadgetBits ≤ gadgetBits * x := by
    simpa only [mul_one] using Nat.mul_le_mul_left gadgetBits hx
  have hbound : labelBound ≤ (gadgetBits + 1) * x := by
    dsimp only [labelBound]
    rw [add_mul]
    omega
  have hfactor : 2 * labelBound + 5 ≤
      (2 * (gadgetBits + 1) + 5) * x := by
    calc
      _ ≤ 2 * ((gadgetBits + 1) * x) + 5 * x := by omega
      _ = (2 * (gadgetBits + 1) + 5) * x := by ring
  have hinitial : ∀ vertex : Fin initial.val.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        (initial.val.signatureCode vertex) ≤ labelBound := by
    intro vertex
    exact (closedLabelSize_le_rawCodeSize initial.val vertex).trans
      (by dsimp [labelBound]; omega)
  have hgadget : ∀ vertex : Fin actual.cert.labelledCode.shape.vertexCount,
      (closedVertexLabelEncoding 0).size
        (actual.cert.labelledCode.signatureCode vertex) ≤ labelBound := by
    intro vertex
    exact (closedLabelSize_le_rawCodeSize actual.cert.labelledCode vertex).trans
      (by dsimp [labelBound]; omega)
  have hlabels : ∀ vertex : Fin final.val.shape.vertexCount,
      (closedVertexLabelEncoding (final.val.shape.arity vertex)).size
        (final.val.signatureCode vertex) ≤ labelBound := by
    intro vertex
    exact caiFuEQcBinaryStateAfter_closedLabelSize_le
      P table actual scalar hscalar htable initial markers
      labelBound hinitial hgadget vertex
  have hlinear := LabelledCode.bitEncoding_size_le_linear_shape
    closedVertexLabelEncoding final.val labelBound hlabels
  change closedLabelledBitEncoding.size final.val ≤
    (2 * labelBound + 5) *
      (ShapeCode.bitEncoding.size final.val.shape + 1) at hlinear
  have hbudget := caiFuEQcBinaryStateAfter_shapeBudget_le
    P table actual scalar hscalar htable initial markers
  change shapeTableItems final.val +
      natBitEncoding.size final.val.shape.circles + 1 ≤
        shapeFactor * x at hbudget
  have hshape := code_shapeBitSize_le_of_budget
    final.val shapeFactor x hbudget
  have hshape' : ShapeCode.bitEncoding.size final.val.shape ≤
      (1000 * shapeFactor ^ 3) * x ^ 3 := by
    calc
      _ ≤ 1000 * (shapeFactor * x) ^ 3 := hshape
      _ = (1000 * shapeFactor ^ 3) * x ^ 3 := by ring
  have hshapePlus : ShapeCode.bitEncoding.size final.val.shape + 1 ≤
      (1000 * shapeFactor ^ 3 + 1) * x ^ 3 := by
    calc
      _ ≤ (1000 * shapeFactor ^ 3) * x ^ 3 + 1 := by omega
      _ ≤ (1000 * shapeFactor ^ 3) * x ^ 3 + x ^ 3 := by omega
      _ = (1000 * shapeFactor ^ 3 + 1) * x ^ 3 := by ring
  have hdirect : closedLabelledBitEncoding.size final.val ≤
      directFactor * x ^ 4 := by
    calc
      _ ≤ (2 * labelBound + 5) *
          (ShapeCode.bitEncoding.size final.val.shape + 1) := hlinear
      _ ≤ ((2 * (gadgetBits + 1) + 5) * x) *
          ((1000 * shapeFactor ^ 3 + 1) * x ^ 3) :=
        Nat.mul_le_mul hfactor hshapePlus
      _ = directFactor * x ^ 4 := by dsimp [directFactor]; ring
  have hraw := LabelledCode.rawBacked_size_le_direct_cubic
    closedVertexLabelEncoding final.val
  change CodeBits.size final.val ≤
    2001 * (closedLabelledBitEncoding.size final.val + 1) ^ 3 at hraw
  have hinner : closedLabelledBitEncoding.size final.val + 1 ≤
      (directFactor + 1) * x ^ 4 := by
    calc
      _ ≤ directFactor * x ^ 4 + 1 := by omega
      _ ≤ directFactor * x ^ 4 + x ^ 4 := by omega
      _ = (directFactor + 1) * x ^ 4 := by ring
  calc
    CodeBits.size final.val ≤
        2001 * (closedLabelledBitEncoding.size final.val + 1) ^ 3 := hraw
    _ ≤ 2001 * ((directFactor + 1) * x ^ 4) ^ 3 :=
      Nat.mul_le_mul_left 2001 (Nat.pow_le_pow_left hinner 3)
    _ = (2001 * (directFactor + 1) ^ 3) * x ^ 12 := by
      simp only [mul_pow, ← pow_mul, mul_assoc]

/-- The fixed actual marker step has a source-bound-independent
intermediate-state size certificate for every input and every prefix. -/
theorem caiFuEQcBinaryMarkedStep_prefixBound
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    IntermediateStateSizeBound
      (caiFuEQcBinaryHostBitEncoding P table small) unitBitEncoding
      (caiFuEQcBinaryMarkedStepProgram
        P table actual scalar hscalar htable).run
      (monomialMajorant
        (caiFuEQcBinaryGuardedSizeCoefficient P actual) 12) := by
  intro initial entries consumed remaining hsplit
  let S := caiFuEQcBinaryHostBitEncoding P table small
  let E := listBitEncoding unitBitEncoding
  let N := (inputEncoding S unitBitEncoding).size (initial, entries)
  have hinput : N = 2 * S.size initial + 1 + E.size entries := by
    simp only [N, E, prodBitEncoding_size]
  have hstate : S.size initial = CodeBits.size initial.val := rfl
  have hconsumed : E.size consumed ≤ E.size entries := by
    change (listBitEncoding unitBitEncoding).size consumed ≤
      (listBitEncoding unitBitEncoding).size entries
    rw [hsplit]
    have htake : List.take consumed.length (consumed ++ remaining) =
        consumed := by simp
    simpa only [listBitEncoding_size, htake] using listBitEncoding_size_take_le
      unitBitEncoding (consumed ++ remaining) consumed.length
  have hlength := length_le_listBitEncodingSize unitBitEncoding consumed
  change consumed.length ≤ E.size consumed at hlength
  have hx : CodeBits.size initial.val + consumed.length + 1 ≤ N + 1 := by
    rw [hstate] at hinput
    omega
  have hrun :
      stateAfter
        (caiFuEQcBinaryMarkedStepProgram
          P table actual scalar hscalar htable).run initial consumed =
      caiFuEQcBinaryStateAfter
        P table actual scalar hscalar htable initial consumed := by
    rfl
  rw [hrun, monomialMajorant_eval]
  change CodeBits.size
      (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
        initial consumed).val ≤
    caiFuEQcBinaryGuardedSizeCoefficient P actual * (N + 1) ^ 12
  calc
    _ ≤ caiFuEQcBinaryGuardedSizeCoefficient P actual *
          (CodeBits.size initial.val + consumed.length + 1) ^ 12 :=
      caiFuEQcBinaryStateAfter_rawBitSize_le
        P table actual scalar hscalar htable initial consumed
    _ ≤ caiFuEQcBinaryGuardedSizeCoefficient P actual * (N + 1) ^ 12 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 12)

/-- A single TM2 folds the guarded fixed actual insertion over a
source-paid unit-marker list. -/
noncomputable def caiFuEQcBinaryGuardedFoldProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Complexity.Structured.Program
      (CaiFuEQcBinaryHost P table small × List Unit)
      (CaiFuEQcBinaryHost P table small)
      (inputEncoding (caiFuEQcBinaryHostBitEncoding P table small)
        unitBitEncoding)
      (caiFuEQcBinaryHostBitEncoding P table small) :=
  Complexity.Structured.threadedListFold
    (caiFuEQcBinaryHostBitEncoding P table small) unitBitEncoding
    (caiFuEQcBinaryMarkedStepProgram
      P table actual scalar hscalar htable)
    (caiFuEQcBinaryGuardedSizeCoefficient P actual) 12
    (caiFuEQcBinaryMarkedStep_prefixBound
      P table actual scalar hscalar htable)

/-- The binary guarded fold program computes the guarded fold. -/
@[simp] theorem caiFuEQcBinaryGuardedFoldProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (initial : CaiFuEQcBinaryHost P table small)
    (markers : List Unit) :
    (caiFuEQcBinaryGuardedFoldProgram
      P table actual scalar hscalar htable).run (initial, markers) =
      caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
        initial markers := by
  rw [caiFuEQcBinaryGuardedFoldProgram,
    Complexity.Structured.threadedListFold_run,
    foldWords_eq_stateAfter]
  rfl

/-- The initial physical circle count plus one fixed budget per
actual binary insertion pays for every final circle. -/
theorem caiFuEQcBinaryStateAfter_circles_le
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (initial : CaiFuEQcBinaryHost P table small)
    (markers : List Unit) :
    (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
      initial markers).val.shape.circles ≤
      initial.val.shape.circles +
        markers.length * (actual.cert.labelledCode.shape.circles + 3) :=
  (caiFuEQcBinaryStateAfter_counts_le P table actual scalar hscalar
    htable initial markers).2.2

end SymPlGH.Bridge
