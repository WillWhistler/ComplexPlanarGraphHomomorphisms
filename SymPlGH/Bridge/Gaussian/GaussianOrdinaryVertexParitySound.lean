module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryVertexParitySolver
public import SymPlGH.Bridge.PlaneVertexParity

/-!
# Meaning of the costed ordinary vertex-parity equations

The Boolean elimination machine sees row numbers and edge numbers.
These lemmas identify its rows with the actual ordered public vertex
ports and the fixed parity of the supplied bordered chart. This is
the proof bridge from a successful numeric solve to an affine base
occupation for ordinary matchgate assembly.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching
open scoped Classical

variable {P : Presentation 2}

/-- The printed Boolean table bit is exactly the auxiliary count in
the binary field. -/
theorem boolFlipBit_auxParity (count : ℕ) :
    boolFlipBit (decide (count % 2 = 1)) =
      (count : ZMod 2) := by
  calc
    boolFlipBit (decide (count % 2 = 1)) =
        ((count % 2 : ℕ) : ZMod 2) := by
          have h : count % 2 = 0 ∨ count % 2 = 1 := by omega
          rcases h with h | h <;> simp [h, boolFlipBit]
    _ = (count : ZMod 2) :=
      ZMod.natCast_mod count 2

/-- A valid row label selects its own chart parity from the fixed
numeric table. -/
theorem numericOrdinaryRowParityTarget_chart
    {side : List (Statement.Signature P.K 2)}
    (charts : ∀ i : Fin side.length,
      OrdinaryBorderedMatchgateChart P (side.get i))
    {e : ℕ} (row : Row e)
    (hlabel : row.label < side.length) :
    numericOrdinaryRowParityTarget
        (ordinaryChartParityTable charts) row.toNumeric =
      decide ((charts ⟨row.label, hlabel⟩).auxiliaryCount % 2 = 1) := by
  simp [numericOrdinaryRowParityTarget,
    ordinaryChartParityTable, Row.toNumeric, hlabel]

/-- A row's literal port sum can be indexed instead by its unique
physical edge numbers. -/
theorem rowParitySum_eq_edgeIndexSum {e : ℕ}
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e,
      (sidePorts rows).count edge = 1)
    (row : Fin rows.length)
    (bits : Fin e → ZMod 2) :
    rowParitySum (rows.get row) bits =
      ∑ edge : Fin e,
        if ((sidePortEquiv rows hcount).symm edge).1 = row
        then bits edge else 0 := by
  rw [← sum_rowPort_at_row]
  apply Finset.sum_equiv (sidePortEquiv rows hcount)
    (by simp)
  intro position _
  rw [Equiv.symm_apply_apply]
  rfl

/-- At a left vertex, the right endpoint's offset excludes it, so
the numeric incidence coefficient simply tests its left row index. -/
private theorem ordinaryVertexIncidence_left
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (row : Fin code.left.length)
    (edge : Fin code.edgeCount) :
    numericIncidenceBit row.val
      (((sidePortEquiv code.left hleft).symm edge).1.val,
        code.left.length +
          ((sidePortEquiv code.right hright).symm edge).1.val) =
      decide (((sidePortEquiv code.left hleft).symm edge).1 = row) := by
  have hrightNe :
      code.left.length +
          ((sidePortEquiv code.right hright).symm edge).1.val ≠
        row.val := by omega
  by_cases hrow :
      ((sidePortEquiv code.left hleft).symm edge).1 = row
  · simp [numericIncidenceBit, hrow,
      hrightNe]
  · have hrowVal :
        ((sidePortEquiv code.left hleft).symm edge).1.val ≠
          row.val := by
      intro heq
      exact hrow (Fin.ext heq)
    simp [numericIncidenceBit, hrow, hrowVal, hrightNe]

/-- A returned solution's Boolean dot product is the actual left
row port parity, with no dependence on the numeric port-table order. -/
theorem ordinaryVertexSolution_leftRow
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (targets : List Bool) (bits : List Bool)
    (hsolution : NumericIncidenceSolution targets
      (numericOrdinaryVertexEndpointPairs code.toNumeric) bits)
    (row : Fin code.left.length)
    (hrow : row.val < targets.length) :
    rowParitySum (code.left.get row)
        (fun edge : Fin code.edgeCount =>
          boolFlipBit (bits[edge.val]?.getD false)) =
      boolFlipBit targets[row.val] := by
  have hrecords := rawCodeOrdinaryVertexEndpointPairs_official
    code hleft hright
  rw [rawCodeOrdinaryVertexEndpointPairsProgram_run]
    at hrecords
  have hbitsLength : bits.length = code.edgeCount := by
    rw [hsolution.1, hrecords]
    simp
  have hbits : bits = List.ofFn
      (fun edge : Fin code.edgeCount =>
        bits[edge.val]?.getD false) := by
    apply List.ext_getElem
    · simp [hbitsLength]
    · intro index hfirst hsecond
      simp [List.getElem_ofFn,
        List.getElem?_eq_getElem hfirst]
  have hcoeff :
      (numericOrdinaryVertexEndpointPairs code.toNumeric).map
          (numericIncidenceBit row.val) =
        List.ofFn (fun edge : Fin code.edgeCount =>
          numericIncidenceBit row.val
            (((sidePortEquiv code.left hleft).symm edge).1.val,
              code.left.length +
                ((sidePortEquiv code.right hright).symm edge).1.val)) := by
    rw [hrecords, List.map_ofFn]
    rfl
  have hdot := boolFlipBit_boolDot_ofFn code.edgeCount
    (fun edge : Fin code.edgeCount =>
      numericIncidenceBit row.val
        (((sidePortEquiv code.left hleft).symm edge).1.val,
          code.left.length +
            ((sidePortEquiv code.right hright).symm edge).1.val))
    (fun edge : Fin code.edgeCount =>
      bits[edge.val]?.getD false)
  have hnumeric := hsolution.2 ⟨row.val, hrow⟩
  rw [hcoeff, hbits] at hnumeric
  rw [hnumeric] at hdot
  rw [rowParitySum_eq_edgeIndexSum code.left hleft row]
  rw [hdot]
  apply Finset.sum_congr rfl
  intro edge _
  rw [ordinaryVertexIncidence_left code hleft hright row edge]
  by_cases h :
      ((sidePortEquiv code.left hleft).symm edge).1 = row <;>
    simp [h, boolFlipBit]

/-- The left endpoint never has a right-shore row number. -/
private theorem ordinaryVertexIncidence_right
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (row : Fin code.right.length)
    (edge : Fin code.edgeCount) :
    numericIncidenceBit (code.left.length + row.val)
      (((sidePortEquiv code.left hleft).symm edge).1.val,
        code.left.length +
          ((sidePortEquiv code.right hright).symm edge).1.val) =
      decide (((sidePortEquiv code.right hright).symm edge).1 = row) := by
  have hleftNe :
      ((sidePortEquiv code.left hleft).symm edge).1.val ≠
        code.left.length + row.val := by omega
  by_cases hrow :
      ((sidePortEquiv code.right hright).symm edge).1 = row
  · simp [numericIncidenceBit, hrow, hleftNe]
  · have hrowIndex :
        ((sidePortEquiv code.right hright).symm edge).1.val ≠
          row.val := by
      intro heq
      exact hrow (Fin.ext heq)
    simp [numericIncidenceBit, hrowIndex, hleftNe, hrow]

/-- A returned solution's Boolean dot product is the actual right
row port parity after the public left-shore offset. -/
theorem ordinaryVertexSolution_rightRow
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (targets : List Bool) (bits : List Bool)
    (hsolution : NumericIncidenceSolution targets
      (numericOrdinaryVertexEndpointPairs code.toNumeric) bits)
    (row : Fin code.right.length)
    (hrow : code.left.length + row.val < targets.length) :
    rowParitySum (code.right.get row)
        (fun edge : Fin code.edgeCount =>
          boolFlipBit (bits[edge.val]?.getD false)) =
      boolFlipBit targets[code.left.length + row.val] := by
  have hrecords := rawCodeOrdinaryVertexEndpointPairs_official
    code hleft hright
  rw [rawCodeOrdinaryVertexEndpointPairsProgram_run]
    at hrecords
  have hbitsLength : bits.length = code.edgeCount := by
    rw [hsolution.1, hrecords]
    simp
  have hbits : bits = List.ofFn
      (fun edge : Fin code.edgeCount =>
        bits[edge.val]?.getD false) := by
    apply List.ext_getElem
    · simp [hbitsLength]
    · intro index hfirst hsecond
      simp [List.getElem_ofFn,
        List.getElem?_eq_getElem hfirst]
  have hcoeff :
      (numericOrdinaryVertexEndpointPairs code.toNumeric).map
          (numericIncidenceBit
            (code.left.length + row.val)) =
        List.ofFn (fun edge : Fin code.edgeCount =>
          numericIncidenceBit
            (code.left.length + row.val)
            (((sidePortEquiv code.left hleft).symm edge).1.val,
              code.left.length +
                ((sidePortEquiv code.right hright).symm edge).1.val)) := by
    rw [hrecords, List.map_ofFn]
    rfl
  have hdot := boolFlipBit_boolDot_ofFn code.edgeCount
    (fun edge : Fin code.edgeCount =>
      numericIncidenceBit (code.left.length + row.val)
        (((sidePortEquiv code.left hleft).symm edge).1.val,
          code.left.length +
            ((sidePortEquiv code.right hright).symm edge).1.val))
    (fun edge : Fin code.edgeCount =>
      bits[edge.val]?.getD false)
  have hnumeric := hsolution.2
    ⟨code.left.length + row.val, hrow⟩
  rw [hcoeff, hbits] at hnumeric
  rw [hnumeric] at hdot
  rw [rowParitySum_eq_edgeIndexSum code.right hright row]
  rw [hdot]
  apply Finset.sum_congr rfl
  intro edge _
  rw [ordinaryVertexIncidence_right code hleft hright row edge]
  by_cases h :
      ((sidePortEquiv code.right hright).symm edge).1 = row <;>
    simp [h, boolFlipBit]

/-- The numeric target at a left row is its supplied chart parity. -/
theorem ordinaryVertexTargets_leftRow
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (row : Fin code.left.length)
    (hvalid : (code.left.get row).Valid P.palette.left) :
    ∃ i : Fin P.palette.left.length,
      i.val = (code.left.get row).label ∧
      boolFlipBit
        ((numericOrdinaryVertexTargets tables code.toNumeric)[row.val]?.getD false) =
        ((tables.left i).auxiliaryCount : ZMod 2) := by
  obtain ⟨hlabel, _⟩ := hvalid
  let i : Fin P.palette.left.length :=
    ⟨(code.left.get row).label, hlabel⟩
  refine ⟨i, rfl, ?_⟩
  have htarget :
      (numericOrdinaryVertexTargets tables code.toNumeric)[row.val]?.getD false =
        numericOrdinaryRowParityTarget
          (ordinaryChartParityTable tables.left)
          (code.left.get row).toNumeric := by
    simp only [numericOrdinaryVertexTargets,
      RawCode.toNumeric, List.map_map]
    rw [List.getElem?_append_left (by simp)]
    simp
  rw [htarget,
    numericOrdinaryRowParityTarget_chart
      tables.left (code.left.get row) hlabel]
  exact boolFlipBit_auxParity _

/-- The numeric target at a right row uses the public left-shore
offset and its own supplied chart parity. -/
theorem ordinaryVertexTargets_rightRow
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (row : Fin code.right.length)
    (hvalid : (code.right.get row).Valid P.palette.right) :
    ∃ i : Fin P.palette.right.length,
      i.val = (code.right.get row).label ∧
      boolFlipBit
        ((numericOrdinaryVertexTargets tables code.toNumeric)[code.left.length + row.val]?.getD false) =
        ((tables.right i).auxiliaryCount : ZMod 2) := by
  obtain ⟨hlabel, _⟩ := hvalid
  let i : Fin P.palette.right.length :=
    ⟨(code.right.get row).label, hlabel⟩
  refine ⟨i, rfl, ?_⟩
  have htarget :
      (numericOrdinaryVertexTargets tables code.toNumeric)[code.left.length + row.val]?.getD false =
        numericOrdinaryRowParityTarget
          (ordinaryChartParityTable tables.right)
          (code.right.get row).toNumeric := by
    simp only [numericOrdinaryVertexTargets,
      RawCode.toNumeric, List.map_map]
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [htarget,
    numericOrdinaryRowParityTarget_chart
      tables.right (code.right.get row) hlabel]
  exact boolFlipBit_auxParity _

/-- An edge bit vector satisfying the auxiliary parity at every
displayed public row. It need not be a nonzero term of the palette. -/
def OrdinaryChartParityBase
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2) : Prop :=
  (∀ row : Fin code.left.length,
    ∃ i : Fin P.palette.left.length,
      i.val = (code.left.get row).label ∧
      rowParitySum (code.left.get row) bits =
        ((tables.left i).auxiliaryCount : ZMod 2)) ∧
  (∀ row : Fin code.right.length,
    ∃ i : Fin P.palette.right.length,
      i.val = (code.right.get row).label ∧
      rowParitySum (code.right.get row) bits =
        ((tables.right i).auxiliaryCount : ZMod 2))

/-- A successful costed solve gives a real affine base vector for
the exact charts on both public shores. -/
theorem rawCodeOrdinaryVertexParitySolver_some_base
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (bits : List Bool)
    (hresult :
      (rawCodeOrdinaryVertexParitySolverProgram tables).run
        code = some bits) :
    OrdinaryChartParityBase tables code
      (fun edge => boolFlipBit (bits[edge.val]?.getD false)) := by
  let targets := numericOrdinaryVertexTargets tables code.toNumeric
  let endpoints := numericOrdinaryVertexEndpointPairs code.toNumeric
  have hsolution : NumericIncidenceSolution targets
      endpoints bits :=
    solveNumericIncidenceParity_sound
      targets endpoints bits
      (by simpa only
        [rawCodeOrdinaryVertexParitySolverProgram_run]
        using hresult)
  have htargetLength : targets.length =
      code.left.length + code.right.length := by
    simp [targets, numericOrdinaryVertexTargets,
      RawCode.toNumeric]
  constructor
  · intro row
    have hrow : row.val < targets.length := by
      rw [htargetLength]
      omega
    have hparity := ordinaryVertexSolution_leftRow
      code hcode.2.2.1 hcode.2.2.2
      targets bits hsolution row hrow
    obtain ⟨i, hi, htarget⟩ :=
      ordinaryVertexTargets_leftRow tables code row
        (hcode.1 _ (List.get_mem code.left row))
    refine ⟨i, hi, ?_⟩
    rw [hparity]
    simpa [targets, List.getElem?_eq_getElem hrow]
      using htarget
  · intro row
    have hrow : code.left.length + row.val <
        targets.length := by
      rw [htargetLength]
      omega
    have hparity := ordinaryVertexSolution_rightRow
      code hcode.2.2.1 hcode.2.2.2
      targets bits hsolution row hrow
    obtain ⟨i, hi, htarget⟩ :=
      ordinaryVertexTargets_rightRow tables code row
        (hcode.2.1 _ (List.get_mem code.right row))
    refine ⟨i, hi, ?_⟩
    rw [hparity]
    simpa [targets, List.getElem?_eq_getElem hrow]
      using htarget

end SymPlGH.Bridge.Gaussian
