module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductLabels
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSplitLengths

/-!
# Decoding fixed product-coordinate label rows

The annihilator equation for each fixed cyclic factor characterizes
the scaled residues of that factor. A fixed-table search therefore
decodes every canonical row satisfying those equations to its unique
physical palette label. The decoder splits a flat word using one
physically supplied marker per edge; no binary count controls a loop.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkAffineProductLabelDecode := natBitEncoding
abbrev FiniteNetworkAffineProductLabelDecode.LN := listBitEncoding N_finiteNetworkAffineProductLabelDecode
open FiniteNetworkAffineProductLabelDecode
abbrev FiniteNetworkAffineProductLabelDecode.LLN := listBitEncoding LN
abbrev U_finiteNetworkAffineProductLabelDecode := unitBitEncoding
abbrev FiniteNetworkAffineProductLabelDecode.LU := listBitEncoding U_finiteNetworkAffineProductLabelDecode

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- The numeric conditions imposed on one factor row by the fixed
common-modulus system. -/
def StateRowValid (row : List ℕ) : Prop :=
  row.length = C.factorCount ∧
    ∀ factor : Fin C.factorCount,
      row[factor.val]?.getD 0 < C.commonModulus ∧
      (C.order factor * row[factor.val]?.getD 0) %
        C.commonModulus = 0

/-- The state row of a state is valid. -/
theorem stateRow_valid (state : G) :
    C.StateRowValid (C.stateRow state) := by
  refine ⟨C.stateRow_length state, ?_⟩
  intro factor
  constructor
  · simpa [stateRow] using C.encodedCoordinate_lt state factor
  · exact C.stateRow_kernel state factor

/-- The factor annihilator equations and canonical bounds describe
exactly the encoded rows of the fixed product group. -/
theorem stateRow_valid_iff_exists (row : List ℕ) :
    C.StateRowValid row ↔ ∃ state : G, C.stateRow state = row := by
  constructor
  · rintro ⟨hlength, hfactor⟩
    have hwitness (factor : Fin C.factorCount) :
        ∃ value < C.order factor,
          row[factor.val]?.getD 0 =
            C.sourceScale factor * value := by
      exact (commonModulus_kernel_iff_scaledResidue
        (C.order factor) C.commonModulus
        (C.sourceScale factor)
        (C.orderPositive factor) C.commonPositive
        (C.sourceFactor factor)
        (row[factor.val]?.getD 0)
        (hfactor factor).1).mp (hfactor factor).2
    let selected (factor : Fin C.factorCount) : ℕ :=
      Classical.choose (hwitness factor)
    have hselected (factor : Fin C.factorCount) :
        selected factor < C.order factor ∧
        row[factor.val]?.getD 0 =
          C.sourceScale factor * selected factor :=
      Classical.choose_spec (hwitness factor)
    let coordinates : ∀ factor : Fin C.factorCount,
        ZMod (C.order factor) :=
      fun factor => (selected factor : ZMod (C.order factor))
    let state : G := C.coordinates.symm coordinates
    refine ⟨state, ?_⟩
    apply List.ext_get
    · exact (C.stateRow_length state).trans hlength.symm
    · intro index hleft hright
      let factor : Fin C.factorCount := ⟨index, by
        simpa [C.stateRow_length] using hleft⟩
      have hrow : row[index]? = some row[index] :=
        List.getElem?_eq_getElem hright
      have hcoord : C.encodedCoordinate state factor =
          (row[index]?).getD 0 := by
        letI : NeZero (C.order factor) :=
          ⟨Nat.ne_of_gt (C.orderPositive factor)⟩
        simp only [FixedAffineProductPresentation.encodedCoordinate,
          state, C.coordinates.apply_symm_apply,
          coordinates, ZMod.val_natCast,
          Nat.mod_eq_of_lt (hselected factor).1]
        exact (hselected factor).2.symm
      simpa [stateRow, hrow] using hcoord
  · rintro ⟨state, rfl⟩
    exact C.stateRow_valid state

/-- Every physical label has a distinct row in the fixed table. -/
theorem labelTable_nodup {d : ℕ} (basis : Fin d ≃ G) :
    (C.labelTable basis).Nodup := by
  rw [labelTable, List.nodup_ofFn]
  exact C.stateRow_injective.comp basis.injective

/-- The exact inverse label index for a fixed table row. A missing
row returns the out-of-range sentinel `d`. -/
def decodeStateRow {d : ℕ} (basis : Fin d ≃ G)
    (row : List ℕ) : ℕ :=
  (C.labelTable basis).idxOf row

/-- Decoding the state row of a basis element recovers its label. -/
theorem decodeStateRow_typed {d : ℕ}
    (basis : Fin d ≃ G) (label : Fin d) :
    C.decodeStateRow basis (C.stateRow (basis label)) =
      label.val := by
  have hindex : label.val < (C.labelTable basis).length := by
    simp [labelTable]
  have hget : (C.labelTable basis).get
      ⟨label.val, hindex⟩ = C.stateRow (basis label) := by
    simp [labelTable]
  rw [decodeStateRow, ← hget]
  exact List.get_idxOf (C.labelTable_nodup basis)
    ⟨label.val, hindex⟩

/-- Every valid state row is the state row of a basis element whose label it decodes to. -/
theorem decodeStateRow_valid {d : ℕ}
    (basis : Fin d ≃ G) (row : List ℕ)
    (hvalid : C.StateRowValid row) :
    ∃ label : Fin d,
      C.decodeStateRow basis row = label.val ∧
        C.stateRow (basis label) = row := by
  obtain ⟨state, hstate⟩ :=
    (C.stateRow_valid_iff_exists row).mp hvalid
  let label : Fin d := basis.symm state
  have hlabel : basis label = state := by simp [label]
  have hdecode : C.decodeStateRow basis row = label.val := by
    rw [← hstate, ← hlabel]
    exact C.decodeStateRow_typed basis label
  exact ⟨label, hdecode, by simpa [hlabel] using hstate⟩

/-- Costed fixed-table search for one canonical factor row. -/
noncomputable def decodeStateRowProgram {d : ℕ}
    (basis : Fin d ≃ G) : Program (List ℕ) ℕ LN N_finiteNetworkAffineProductLabelDecode :=
  (firstIndexFramedList LN).comp
    ((Program.identity LN).fanout
      (constant LN LLN (C.labelTable basis)))

/-- The decode program computes the decoded state row. -/
@[simp] theorem decodeStateRowProgram_run {d : ℕ}
    (basis : Fin d ≃ G) (row : List ℕ) :
    (C.decodeStateRowProgram basis).run row =
      C.decodeStateRow basis row := by
  rfl

/-- One physical marker per edge determines the fixed-width split of
the flat numeric solution word. -/
def decodeLabelWord {d : ℕ} (basis : Fin d ≃ G)
    (markers : List Unit) (flat : List ℕ) : List ℕ :=
  ((List.replicate markers.length C.factorCount).splitLengths
    flat).map (C.decodeStateRow basis)

/-- The polynomial-time program sending `(markers, flat)` to `C.decodeLabelWord basis markers
    flat`. -/
noncomputable def decodeLabelWordProgram {d : ℕ}
    (basis : Fin d ≃ G) :
    Program (List Unit × List ℕ) (List ℕ)
      (prodBitEncoding LU LN) LN := by
  let markers : Program _ (List Unit)
      (prodBitEncoding LU LN) LU := projectFirst LU LN
  let flat : Program _ (List ℕ)
      (prodBitEncoding LU LN) LN := projectSecond LU LN
  let widths : Program _ (List ℕ)
      (prodBitEncoding LU LN) LN :=
    (mapFramedList
      (constant U_finiteNetworkAffineProductLabelDecode N_finiteNetworkAffineProductLabelDecode C.factorCount)).comp markers
  let blocks : Program _ (List (List ℕ))
      (prodBitEncoding LU LN) LLN :=
    (splitLengthsFramedList N_finiteNetworkAffineProductLabelDecode).comp (widths.fanout flat)
  exact (mapFramedList (C.decodeStateRowProgram basis)).comp
    blocks

/-- The label decode program decodes the label word. -/
@[simp] theorem decodeLabelWordProgram_run {d : ℕ}
    (basis : Fin d ≃ G)
    (markers : List Unit) (flat : List ℕ) :
    (C.decodeLabelWordProgram basis).run (markers, flat) =
      C.decodeLabelWord basis markers flat := by
  simp only [decodeLabelWordProgram, Program.comp_run,
    mapFramedList_run, splitLengthsFramedList_run,
    Program.fanout_run, projectFirst_run,
    projectSecond_run]
  have hwidths :
      List.map (constant U_finiteNetworkAffineProductLabelDecode N_finiteNetworkAffineProductLabelDecode C.factorCount).run markers =
        List.replicate markers.length C.factorCount := by
    induction markers with
    | nil => rfl
    | cons marker markers ih =>
        simp only [List.map_cons, List.length_cons,
          List.replicate_succ, constant_run, ih]
  rw [hwidths]
  unfold decodeLabelWord
  apply List.map_congr_left
  intro row _
  exact C.decodeStateRowProgram_run basis row

/-- Decoding the complete flattened encoding recovers each original
edge label, including empty edge lists and zero-factor products. -/
theorem decodeLabelWord_encode_typed {d edgeCount : ℕ}
    (basis : Fin d ≃ G)
    (assignment : Fin edgeCount → Fin d)
    (markers : List Unit) (hlength : markers.length = edgeCount) :
    C.decodeLabelWord basis markers
      (C.encodeLabelWord basis
        (List.ofFn fun edge => (assignment edge).val)) =
      List.ofFn fun edge => (assignment edge).val := by
  rw [C.encodeLabelWord_typed]
  let rows := List.ofFn fun edge : Fin edgeCount =>
    C.stateRow (basis (assignment edge))
  have hrows : ∀ row ∈ rows, row.length = C.factorCount := by
    rw [List.forall_mem_ofFn_iff]
    intro edge
    exact C.stateRow_length _
  simp only [decodeLabelWord, hlength]
  have hrowslen : rows.length = edgeCount := by simp [rows]
  change List.map (C.decodeStateRow basis)
      ((List.replicate edgeCount C.factorCount).splitLengths
        rows.flatten) = _
  have hsplit :
      (List.replicate edgeCount C.factorCount).splitLengths
        rows.flatten = rows := by
    simpa only [hrowslen] using
      fixedWidth_splitLengths_flatten rows C.factorCount hrows
  rw [hsplit]
  simp only [rows, List.map_ofFn]
  congr 1
  funext edge
  dsimp only [Function.comp_apply]
  exact C.decodeStateRow_typed basis (assignment edge)

/-- A flat numeric word belongs to the fixed product presentation
exactly when every fixed-width block is canonical and satisfies its
factor annihilator equations. -/
def LabelWordValid (edgeCount : ℕ) (flat : List ℕ) : Prop :=
  flat.length = edgeCount * C.factorCount ∧
    ∀ row ∈
      (List.replicate edgeCount C.factorCount).splitLengths flat,
      C.StateRowValid row

/-- The label word encoding a typed assignment is valid. -/
theorem labelWord_valid_of_typed {d edgeCount : ℕ}
    (basis : Fin d ≃ G)
    (assignment : Fin edgeCount → Fin d) :
    C.LabelWordValid edgeCount
      (C.encodeLabelWord basis
        (List.ofFn fun edge => (assignment edge).val)) := by
  let rows := List.ofFn fun edge : Fin edgeCount =>
    C.stateRow (basis (assignment edge))
  have hrows : ∀ row ∈ rows, row.length = C.factorCount := by
    rw [List.forall_mem_ofFn_iff]
    intro edge
    exact C.stateRow_length _
  have hsplit :
      (List.replicate edgeCount C.factorCount).splitLengths
        rows.flatten = rows := by
    have hlen : rows.length = edgeCount := by simp [rows]
    simpa only [hlen] using
      fixedWidth_splitLengths_flatten rows C.factorCount hrows
  rw [C.encodeLabelWord_typed]
  refine ⟨?_, ?_⟩
  · have hlen := C.encodeLabelWord_typed_length basis assignment
    rw [C.encodeLabelWord_typed] at hlen
    exact hlen
  · rw [hsplit]
    intro row hmem
    obtain ⟨edge, _, rfl⟩ := List.mem_ofFn.mp hmem
    exact C.stateRow_valid _

/-- The source-paid table decoder is a two-sided inverse on every
canonical numeric word satisfying all factor annihilator rows. Its
output has exactly one in-range physical label per edge. -/
theorem decodeLabelWord_of_valid {d edgeCount : ℕ}
    (basis : Fin d ≃ G)
    (markers : List Unit) (hmarkers : markers.length = edgeCount)
    (flat : List ℕ) (hvalid : C.LabelWordValid edgeCount flat) :
    let labels := C.decodeLabelWord basis markers flat
    labels.length = edgeCount ∧
      (∀ label ∈ labels, label < d) ∧
      C.encodeLabelWord basis labels = flat := by
  let rows :=
    (List.replicate edgeCount C.factorCount).splitLengths flat
  have hrowslen : rows.length = edgeCount := by
    simp [rows]
  have hrows : ∀ row ∈ rows, C.StateRowValid row := hvalid.2
  have hflat : rows.flatten = flat := by
    have hsum :
        (List.replicate edgeCount C.factorCount).sum =
          edgeCount * C.factorCount := by simp
    exact List.flatten_splitLengths flat
      (List.replicate edgeCount C.factorCount)
      (by rw [hvalid.1, hsum])
  have hrowDecode (row : List ℕ) (hrow : row ∈ rows) :
      C.labelRowAt basis (C.decodeStateRow basis row) = row := by
    obtain ⟨label, hlabel, heq⟩ :=
      C.decodeStateRow_valid basis row (hrows row hrow)
    rw [hlabel, C.labelRowAt_typed, heq]
  have hlabelBounds :
      ∀ label ∈ rows.map (C.decodeStateRow basis), label < d := by
    intro label hmem
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨physical, heq, _⟩ :=
      C.decodeStateRow_valid basis row (hrows row hrow)
    rw [heq]
    exact physical.isLt
  have hencode :
      C.encodeLabelWord basis
        (rows.map (C.decodeStateRow basis)) = flat := by
    simp only [encodeLabelWord, List.map_map]
    have hmap :
        rows.map (fun row =>
          C.labelRowAt basis (C.decodeStateRow basis row)) =
          rows := by
      calc
        _ = rows.map id := by
          apply List.map_congr_left
          intro row hrow
          exact hrowDecode row hrow
        _ = rows := by simp
    change (rows.map (fun row =>
      C.labelRowAt basis (C.decodeStateRow basis row))).flatten =
        flat
    rw [hmap, hflat]
  dsimp only
  rw [decodeLabelWord, hmarkers]
  change (rows.map (C.decodeStateRow basis)).length = edgeCount ∧
    (∀ label ∈ rows.map (C.decodeStateRow basis), label < d) ∧
    C.encodeLabelWord basis
      (rows.map (C.decodeStateRow basis)) = flat
  exact ⟨by simp [hrowslen], hlabelBounds, hencode⟩

private def typedAssignmentOfNumericLabels
    {d edgeCount : ℕ}
    (labels : List ℕ)
    (hlength : labels.length = edgeCount)
    (hbound : ∀ label ∈ labels, label < d) :
    Fin edgeCount → Fin d :=
  fun edge => ⟨labels[edge.val]'(by omega),
    hbound _ (List.getElem_mem (by omega))⟩

private theorem typedAssignmentOfNumericLabels_word
    {d edgeCount : ℕ}
    (labels : List ℕ)
    (hlength : labels.length = edgeCount)
    (hbound : ∀ label ∈ labels, label < d) :
    (List.ofFn fun edge : Fin edgeCount =>
      (typedAssignmentOfNumericLabels labels hlength hbound edge).val) =
      labels := by
  apply List.ext_get
  · simp [hlength]
  · intro index hleft hright
    simp [typedAssignmentOfNumericLabels]

/-- Exact numeric membership: a flat word satisfies the fixed factor
annihilator rows and canonical residue bounds precisely when it is the
encoding of an in-range physical edge-label word. -/
theorem labelWord_valid_iff_numeric_labels
    {d edgeCount : ℕ}
    (basis : Fin d ≃ G) (flat : List ℕ) :
    C.LabelWordValid edgeCount flat ↔
      ∃ labels : List ℕ,
        labels.length = edgeCount ∧
        (∀ label ∈ labels, label < d) ∧
        C.encodeLabelWord basis labels = flat := by
  constructor
  · intro hvalid
    let markers : List Unit := List.replicate edgeCount ()
    have hmarkers : markers.length = edgeCount := by simp [markers]
    obtain ⟨hlen, hbound, hencode⟩ :=
      C.decodeLabelWord_of_valid basis markers hmarkers flat hvalid
    exact ⟨C.decodeLabelWord basis markers flat,
      hlen, hbound, hencode⟩
  · rintro ⟨labels, hlength, hbound, rfl⟩
    let assignment := typedAssignmentOfNumericLabels
      labels hlength hbound
    have hword :
        (List.ofFn fun edge : Fin edgeCount =>
          (assignment edge).val) = labels :=
      typedAssignmentOfNumericLabels_word labels hlength hbound
    rw [← hword]
    exact C.labelWord_valid_of_typed basis assignment

end FixedAffineProductPresentation

end SymPlGH.Bridge
