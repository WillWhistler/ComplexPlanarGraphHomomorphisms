module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandLRRows
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Costed unary leaves in the signed-NAND LR incidence rows

The binary edge ports of the mixed source have public CSP IDs below
`2 * |edges|`; every unary leaf follows them.  The source-paid flat
incidence printer has every unary occurrence exactly once.  This module
filters those IDs from the physical rows and appends them after each
vertex's computed LR binary rotation.  Thus repeated unary occurrences
remain distinct leaves, even at an isolated vertex.

The resulting rows are a concrete cyclic-order candidate.  Their
planarity certificate is a separate geometric obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity
open SymPlGH.GHStatement

abbrev N_booleanCSPSignedNandUnaryLRRows := natBitEncoding
abbrev LN_booleanCSPSignedNandUnaryLRRows := listBitEncoding N_booleanCSPSignedNandUnaryLRRows
abbrev BooleanCSPSignedNandUnaryLRRows.LLN := listBitEncoding LN_booleanCSPSignedNandUnaryLRRows
open BooleanCSPSignedNandUnaryLRRows

/-- Retain the framed occurrence IDs in one variable row at or after
the first unary CSP scope port. -/
noncomputable def caiFuSignedNandUnaryRowFilterProgram :
    Program (ℕ × List ℕ) (List ℕ)
      (prodBitEncoding N_booleanCSPSignedNandUnaryLRRows LN_booleanCSPSignedNandUnaryLRRows) LN_booleanCSPSignedNandUnaryLRRows := by
  let input := prodBitEncoding N_booleanCSPSignedNandUnaryLRRows LN_booleanCSPSignedNandUnaryLRRows
  let source : Program (ℕ × List ℕ) (List ℕ) input LN_booleanCSPSignedNandUnaryLRRows :=
    projectSecond N_booleanCSPSignedNandUnaryLRRows LN_booleanCSPSignedNandUnaryLRRows
  let limit : Program ((ℕ × List ℕ) × ℕ) ℕ
      (prodBitEncoding input N_booleanCSPSignedNandUnaryLRRows) N_booleanCSPSignedNandUnaryLRRows :=
    (projectFirst N_booleanCSPSignedNandUnaryLRRows LN_booleanCSPSignedNandUnaryLRRows).comp (projectFirst input N_booleanCSPSignedNandUnaryLRRows)
  let id : Program ((ℕ × List ℕ) × ℕ) ℕ
      (prodBitEncoding input N_booleanCSPSignedNandUnaryLRRows) N_booleanCSPSignedNandUnaryLRRows :=
    projectSecond input N_booleanCSPSignedNandUnaryLRRows
  let before := lessThan.comp (id.fanout limit)
  let negate := ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not
  exact retainedFramedFilter input N_booleanCSPSignedNandUnaryLRRows source (negate.comp before)

/-- The row filter program keeps the identifiers at least `limit`. -/
@[simp] theorem caiFuSignedNandUnaryRowFilterProgram_run
    (limit : ℕ) (row : List ℕ) :
    caiFuSignedNandUnaryRowFilterProgram.run (limit, row) =
      row.filter (fun id => decide (limit ≤ id)) := by
  simp [caiFuSignedNandUnaryRowFilterProgram,
    retainedFramedFilter_run]
  apply List.filter_congr
  intro id _
  by_cases h : id < limit
  · simp [h, show ¬ limit ≤ id by omega]
  · simp [h, show limit ≤ id by omega]

/-- Extract the length of the actual mixed edge list from its framed
source word, then recode its binary numeral into the local program
algebra. -/
noncomputable def caiFuSignedNandEdgeCountProgram :
    Program MixedCode ℕ MixedCode.encoding.toFinEncoding N_booleanCSPSignedNandUnaryLRRows :=
  (MixedCode.fp_edges.comp
    (ListCodecMachines.fp_length
      (BitEncoding.nat.prod
        (BitEncoding.nat.prod BitEncoding.nat)))).toLocalProgram
          N_booleanCSPSignedNandUnaryLRRows (by intro _; rfl)

/-- The edge count program returns the number of edges. -/
@[simp] theorem caiFuSignedNandEdgeCountProgram_run
    (g : MixedCode) :
    caiFuSignedNandEdgeCountProgram.run g = g.edges.length := rfl

/-- The mixed graph's physical edge frames pay for the binary-natural
prefix length used by the unary filter. -/
noncomputable def caiFuSignedNandBinaryPortCountProgram :
    Program MixedCode ℕ MixedCode.encoding.toFinEncoding N_booleanCSPSignedNandUnaryLRRows :=
  add.comp (caiFuSignedNandEdgeCountProgram.fanout
    caiFuSignedNandEdgeCountProgram)

/-- The binary port count program returns twice the number of edges. -/
@[simp] theorem caiFuSignedNandBinaryPortCountProgram_run
    (g : MixedCode) :
    caiFuSignedNandBinaryPortCountProgram.run g =
      2 * g.edges.length := by
  simp [caiFuSignedNandBinaryPortCountProgram]
  omega

/-- The complete grouped physical rows are filtered at the literal
binary/unary boundary and hence retain each original unary occurrence
in increasing CSP scope ID. -/
noncomputable def caiFuSignedNandUnaryRowsProgram :
    Program MixedCode (List (List ℕ))
      MixedCode.encoding.toFinEncoding LLN := by
  let grouped := caiFuSignedNandAllOccurrenceRowsProgram.comp
    mixedRawBinaryUnaryProgram
  let filterRows :=
    retainedWordRow caiFuSignedNandUnaryRowFilterProgram
  exact filterRows.comp
    (caiFuSignedNandBinaryPortCountProgram.fanout grouped)

/-- The unary rows program computes the unary rows of a mixed code. -/
@[simp] theorem caiFuSignedNandUnaryRowsProgram_run
    (g : MixedCode) :
    caiFuSignedNandUnaryRowsProgram.run g =
      (caiFuSignedNandAllOccurrenceRowsProgram.run
        (mixedToBinaryUnaryRaw g)).map
          (fun row => row.filter
            (fun id => decide (2 * g.edges.length ≤ id))) := by
  simp [caiFuSignedNandUnaryRowsProgram]

/-- The unary rows program prints one row per vertex. -/
@[simp] theorem caiFuSignedNandUnaryRowsProgram_length
    (g : MixedCode) :
    (caiFuSignedNandUnaryRowsProgram.run g).length =
      g.vertices := by
  simp [mixedToBinaryUnaryRaw]

/-- A filtered unary row contains exactly the flattened scope
positions after the binary prefix whose source variable is this
declared vertex. No unary occurrence is invented or merged. -/
theorem caiFuSignedNandUnaryRowsProgram_mem
    (g : MixedCode) (vertex : Fin g.vertices) (id : ℕ) :
    id ∈ (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
      rw [caiFuSignedNandUnaryRowsProgram_length]
      exact vertex.isLt) ↔
      2 * g.edges.length ≤ id ∧
        ∃ h : id < (mixedToBinaryUnaryRaw g).scopeOccurrenceRow.length,
          (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[id] =
            vertex.val := by
  let code := mixedToBinaryUnaryRaw g
  have hvertex : vertex.val < code.variableCount := by
    simp [code, mixedToBinaryUnaryRaw, vertex.isLt]
  have hrow := caiFuSignedNandAllOccurrenceRowsProgram_get
    code ⟨vertex.val, hvertex⟩
  have hrowLength : vertex.val <
      (caiFuSignedNandAllOccurrenceRowsProgram.run code).length := by
    simp [hvertex]
  rw [List.getElem?_eq_getElem
    hrowLength] at hrow
  have hrow' :
      (caiFuSignedNandAllOccurrenceRowsProgram.run code)[vertex.val]'hrowLength =
        caiFuSignedNandVariableOccurrenceIdsProgram.run
          (vertex.val, code.scopeOccurrenceRow) :=
    Option.some.inj hrow
  simp only [caiFuSignedNandUnaryRowsProgram_run,
    List.getElem_map, List.mem_filter]
  rw [hrow', caiFuSignedNandVariableOccurrenceIdsProgram_mem]
  simp [code, and_comm]

/-- The candidate physical variable rotations: LR binary darts first,
then original unary leaves, with each leaf identified by its public
right-major CSP port ID. -/
noncomputable def caiFuSignedNandPlanarCandidateRows
    (g : MixedCode) : List (List ℕ) :=
  ((caiFuSignedNandLREdgeRows g).zip
    (caiFuSignedNandUnaryRowsProgram.run g)).map
      (fun pair => pair.1 ++ pair.2)

/-- There is one planar candidate row per vertex. -/
@[simp] theorem caiFuSignedNandPlanarCandidateRows_length
    (g : MixedCode) :
    (caiFuSignedNandPlanarCandidateRows g).length =
      g.vertices := by
  simp [caiFuSignedNandPlanarCandidateRows,
    List.length_zip, mixedToBinaryUnaryRaw]

/-- The candidate row at a variable is literally its LR binary order
followed by its source-paid unary leaves. -/
theorem caiFuSignedNandPlanarCandidateRows_get
    (g : MixedCode) (vertex : Fin g.vertices) :
    (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt) =
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt) ++
      (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
        rw [caiFuSignedNandUnaryRowsProgram_length]
        exact vertex.isLt) := by
  simp [caiFuSignedNandPlanarCandidateRows,
    List.getElem_zip]

/-- Every LR binary port ID lies before the unary scope segment. -/
theorem caiFuSignedNandLREdgeRows_id_lt
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (vertex : Fin g.vertices) (id : ℕ)
    (hmem : id ∈ (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
      rw [caiFuSignedNandLREdgeRows_length]
      exact vertex.isLt)) :
    id < 2 * g.edges.length := by
  simp only [caiFuSignedNandLREdgeRows,
    List.getElem_map, List.getElem_range] at hmem
  obtain ⟨dart, hdart, rfl⟩ := List.mem_map.mp hmem
  have hed := (PlanarHom.PlanarityLRDirect.mem_directRow g hg
    (PlanarHom.PlanarityLRConstraints.decideAligned g).2
    vertex.isLt dart).mp hdart
  simp only [caiFuSignedNandDartScopeID]
  cases dart.2 <;> simp <;> omega

/-- Unary filtering preserves the source's unique occurrence IDs at
each declared variable. -/
theorem caiFuSignedNandUnaryRowsProgram_nodup
    (g : MixedCode) (vertex : Fin g.vertices) :
    ((caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
      rw [caiFuSignedNandUnaryRowsProgram_length]
      exact vertex.isLt)).Nodup := by
  let code := mixedToBinaryUnaryRaw g
  have hvertex : vertex.val < code.variableCount := by
    simp [code, mixedToBinaryUnaryRaw]
  have hrow := caiFuSignedNandAllOccurrenceRowsProgram_get
    code ⟨vertex.val, hvertex⟩
  have hrowLength : vertex.val <
      (caiFuSignedNandAllOccurrenceRowsProgram.run code).length := by
    simpa using hvertex
  rw [List.getElem?_eq_getElem hrowLength] at hrow
  have hrow' :
      (caiFuSignedNandAllOccurrenceRowsProgram.run code)[vertex.val]'hrowLength =
        caiFuSignedNandVariableOccurrenceIdsProgram.run
          (vertex.val, code.scopeOccurrenceRow) :=
    Option.some.inj hrow
  simp only [caiFuSignedNandUnaryRowsProgram_run,
    List.getElem_map]
  rw [hrow']
  exact (caiFuSignedNandVariableOccurrenceIdsProgram_nodup
    vertex.val code.scopeOccurrenceRow).filter _

/-- The candidate cyclic row never repeats a physical CSP scope ID.
In particular, a loop contributes its two distinct binary ports and
repeated unary constraints contribute separate leaves. -/
theorem caiFuSignedNandPlanarCandidateRows_nodup
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (vertex : Fin g.vertices) :
    ((caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt)).Nodup := by
  rw [caiFuSignedNandPlanarCandidateRows_get]
  apply List.nodup_append.mpr
  refine ⟨caiFuSignedNandLREdgeRows_nodup g hg vertex,
    caiFuSignedNandUnaryRowsProgram_nodup g vertex, ?_⟩
  intro first hfirst second hsecond heq
  subst second
  have hsmall := caiFuSignedNandLREdgeRows_id_lt
    g hg vertex first hfirst
  have hlarge := (caiFuSignedNandUnaryRowsProgram_mem
    g vertex first).mp hsecond
  omega

/-- Every candidate incidence ID still points to the exact variable
at that flattened source scope position. -/
theorem caiFuSignedNandPlanarCandidateRows_scopeAt
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (vertex : Fin g.vertices) (id : ℕ)
    (hmem : id ∈ (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt)) :
    (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[id]? =
      some vertex.val := by
  rw [caiFuSignedNandPlanarCandidateRows_get] at hmem
  rcases List.mem_append.mp hmem with hbinary | hunary
  · exact caiFuSignedNandLREdgeRows_scopeAt
      g hg vertex id hbinary
  · obtain ⟨_, hid, hvalue⟩ :=
      (caiFuSignedNandUnaryRowsProgram_mem g vertex id).mp hunary
    rw [List.getElem?_eq_getElem hid, hvalue]

/-- A single standard TM2 pays for both LR rotations and the filtered
unary leaves, then prints the joined rows in variable order. -/
noncomputable def caiFuSignedNandPlanarCandidateRowsProgram :
    Program MixedCode (List (List ℕ))
      MixedCode.encoding.toFinEncoding LLN := by
  let paired :=
    (zipFramedListsWithDefault LN_booleanCSPSignedNandUnaryLRRows LN_booleanCSPSignedNandUnaryLRRows []).comp
      (caiFuSignedNandLREdgeRowsProgram.fanout
        caiFuSignedNandUnaryRowsProgram)
  exact (mapFramedList (appendFramedList N_booleanCSPSignedNandUnaryLRRows)).comp paired

/-- The candidate rows program computes the planar candidate rows. -/
@[simp] theorem caiFuSignedNandPlanarCandidateRowsProgram_run
    (g : MixedCode) :
    caiFuSignedNandPlanarCandidateRowsProgram.run g =
      caiFuSignedNandPlanarCandidateRows g := by
  simp only [caiFuSignedNandPlanarCandidateRowsProgram,
    Program.comp_run, Program.fanout_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    LN_booleanCSPSignedNandUnaryLRRows LN_booleanCSPSignedNandUnaryLRRows [] _ _ (by simp [mixedToBinaryUnaryRaw])]
  simp [caiFuSignedNandPlanarCandidateRows]

end SymPlGH.Bridge
