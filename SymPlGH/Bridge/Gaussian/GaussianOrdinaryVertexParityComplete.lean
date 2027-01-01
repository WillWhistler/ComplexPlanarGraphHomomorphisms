module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningSound

/-!
# Completeness of ordinary chart parity elimination

Every supported ordinary chart term satisfies the full numeric vertex
incidence system. Hence a `none` result excludes all supported terms.
This converse is needed because the total signing program takes an
arbitrary default base in the inconsistent branch.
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

private theorem boolFlipBit_injective : Function.Injective boolFlipBit := by
  intro a b h
  cases a <;> cases b <;> simp_all [boolFlipBit]

/-- The Boolean coefficient of an edge at a left row is its literal
left port incidence. -/
private theorem ordinaryIncidence_left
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
  · simp [numericIncidenceBit, hrow, hrightNe]
  · have hrowVal :
        ((sidePortEquiv code.left hleft).symm edge).1.val ≠
          row.val := by
      intro heq
      exact hrow (Fin.ext heq)
    simp [numericIncidenceBit, hrow, hrowVal, hrightNe]

private theorem ordinaryIncidence_right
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
  · have hrowVal :
        ((sidePortEquiv code.right hright).symm edge).1.val ≠
          row.val := by
      intro heq
      exact hrow (Fin.ext heq)
    simp [numericIncidenceBit, hrow, hrowVal, hleftNe]

/-- Numeric left incidence dot equals the public left row parity. -/
theorem ordinaryNumericDot_leftRow
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : List Bool)
    (hlength : bits.length = code.edgeCount)
    (row : Fin code.left.length) :
    boolFlipBit
      (boolDot
        ((numericOrdinaryVertexEndpointPairs code.toNumeric).map
          (numericIncidenceBit row.val)) bits) =
      rowParitySum (code.left.get row)
        (ordinaryListVector code bits) := by
  have hrecords := rawCodeOrdinaryVertexEndpointPairs_official
    code hleft hright
  rw [rawCodeOrdinaryVertexEndpointPairsProgram_run]
    at hrecords
  have hbits : bits = List.ofFn
      (fun edge : Fin code.edgeCount =>
        bits[edge.val]?.getD false) := by
    apply List.ext_getElem
    · simp [hlength]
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
  rw [hcoeff, hbits]
  rw [SymPlGH.Bridge.boolFlipBit_boolDot_ofFn]
  rw [rowParitySum_eq_edgeIndexSum code.left hleft row]
  apply Finset.sum_congr rfl
  intro edge _
  rw [ordinaryIncidence_left code hleft hright row edge]
  by_cases h :
      ((sidePortEquiv code.left hleft).symm edge).1 = row <;>
    simp [h, boolFlipBit, ordinaryListVector]

/-- Numeric right incidence dot equals the public right row parity. -/
theorem ordinaryNumericDot_rightRow
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : List Bool)
    (hlength : bits.length = code.edgeCount)
    (row : Fin code.right.length) :
    boolFlipBit
      (boolDot
        ((numericOrdinaryVertexEndpointPairs code.toNumeric).map
          (numericIncidenceBit (code.left.length + row.val))) bits) =
      rowParitySum (code.right.get row)
        (ordinaryListVector code bits) := by
  have hrecords := rawCodeOrdinaryVertexEndpointPairs_official
    code hleft hright
  rw [rawCodeOrdinaryVertexEndpointPairsProgram_run]
    at hrecords
  have hbits : bits = List.ofFn
      (fun edge : Fin code.edgeCount =>
        bits[edge.val]?.getD false) := by
    apply List.ext_getElem
    · simp [hlength]
    · intro index hfirst hsecond
      simp [List.getElem_ofFn,
        List.getElem?_eq_getElem hfirst]
  have hcoeff :
      (numericOrdinaryVertexEndpointPairs code.toNumeric).map
          (numericIncidenceBit (code.left.length + row.val)) =
        List.ofFn (fun edge : Fin code.edgeCount =>
          numericIncidenceBit (code.left.length + row.val)
            (((sidePortEquiv code.left hleft).symm edge).1.val,
              code.left.length +
                ((sidePortEquiv code.right hright).symm edge).1.val)) := by
    rw [hrecords, List.map_ofFn]
    rfl
  rw [hcoeff, hbits]
  rw [SymPlGH.Bridge.boolFlipBit_boolDot_ofFn]
  rw [rowParitySum_eq_edgeIndexSum code.right hright row]
  apply Finset.sum_congr rfl
  intro edge _
  rw [ordinaryIncidence_right code hleft hright row edge]
  by_cases h :
      ((sidePortEquiv code.right hright).symm edge).1 = row <;>
    simp [h, boolFlipBit, ordinaryListVector]

/-- Every binary vertex-parity base is a solution of the concrete
numeric incidence system, even when it has zero chart coefficient. -/
theorem ordinaryParityBase_numericSolution
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (bits : List Bool)
    (hlength : bits.length = code.edgeCount)
    (hbase : OrdinaryChartParityBase tables code
      (ordinaryListVector code bits)) :
    NumericIncidenceSolution
      (numericOrdinaryVertexTargets tables code.toNumeric)
      (numericOrdinaryVertexEndpointPairs code.toNumeric)
      bits := by
  let targets := numericOrdinaryVertexTargets tables code.toNumeric
  have htargets : targets.length =
      code.left.length + code.right.length := by
    simp [targets, numericOrdinaryVertexTargets,
      RawCode.toNumeric]
  have hrecords := rawCodeOrdinaryVertexEndpointPairs_official
    code hcode.2.2.1 hcode.2.2.2
  rw [rawCodeOrdinaryVertexEndpointPairsProgram_run]
    at hrecords
  constructor
  · rw [hrecords]
    simpa using hlength
  · intro vertex
    by_cases hleft : vertex.val < code.left.length
    · let row : Fin code.left.length := ⟨vertex.val, hleft⟩
      have hdot := ordinaryNumericDot_leftRow code
        hcode.2.2.1 hcode.2.2.2 bits hlength row
      obtain ⟨i, hi, hpar⟩ := hbase.1 row
      obtain ⟨j, hj, htarget⟩ :=
        ordinaryVertexTargets_leftRow tables code row
          (hcode.1 _ (List.get_mem code.left row))
      have hij : i = j := Fin.ext (hi.trans hj.symm)
      subst j
      have htargetValid : row.val < targets.length := by
        rw [htargets]
        omega
      have htarget' :
          boolFlipBit targets[row.val] =
            ((tables.left i).auxiliaryCount : ZMod 2) := by
        simpa [targets,
          List.getElem?_eq_getElem htargetValid]
          using htarget
      apply boolFlipBit_injective
      change boolFlipBit (boolDot
          ((numericOrdinaryVertexEndpointPairs code.toNumeric).map
            (numericIncidenceBit row.val)) bits) =
        boolFlipBit targets[row.val]
      rw [hdot, hpar, htarget']
    · have hright : vertex.val - code.left.length <
          code.right.length := by
        have hv := vertex.isLt
        change vertex.val < targets.length at hv
        omega
      let row : Fin code.right.length :=
        ⟨vertex.val - code.left.length, hright⟩
      have hrowIndex : code.left.length + row.val =
          vertex.val := by
        dsimp [row]
        omega
      have hdot := ordinaryNumericDot_rightRow code
        hcode.2.2.1 hcode.2.2.2 bits hlength row
      obtain ⟨i, hi, hpar⟩ := hbase.2 row
      obtain ⟨j, hj, htarget⟩ :=
        ordinaryVertexTargets_rightRow tables code row
          (hcode.2.1 _ (List.get_mem code.right row))
      have hij : i = j := Fin.ext (hi.trans hj.symm)
      subst j
      have htargetValid : code.left.length + row.val <
          targets.length := by
        rw [htargets]
        omega
      have htarget' :
          boolFlipBit targets[code.left.length + row.val] =
            ((tables.right i).auxiliaryCount : ZMod 2) := by
        simpa [targets,
          List.getElem?_eq_getElem htargetValid]
          using htarget
      apply boolFlipBit_injective
      change boolFlipBit (boolDot
          ((numericOrdinaryVertexEndpointPairs code.toNumeric).map
            (numericIncidenceBit vertex.val)) bits) =
        boolFlipBit targets[vertex.val]
      have hnumeric :
          boolFlipBit (boolDot
            ((numericOrdinaryVertexEndpointPairs code.toNumeric).map
              (numericIncidenceBit (code.left.length + row.val)))
              bits) =
            boolFlipBit targets[code.left.length + row.val] := by
        rw [hdot, hpar, htarget']
      simpa only [hrowIndex] using hnumeric

/-- Turn any binary edge vector into a complete physical Boolean row. -/
def ordinaryVectorList (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2) : List Bool :=
  List.ofFn fun edge => zmod2FlipBool (bits edge)

/-- The vector list has one entry per edge. -/
@[simp] theorem ordinaryVectorList_length
    (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2) :
    (ordinaryVectorList code bits).length =
      code.edgeCount := by
  simp [ordinaryVectorList]

/-- Converting a vector to a list and back recovers it. -/
@[simp] theorem ordinaryListVector_vectorList
    (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2) :
    ordinaryListVector code (ordinaryVectorList code bits) =
      bits := by
  funext edge
  simp [ordinaryListVector, ordinaryVectorList,
    List.getElem_ofFn]

end SymPlGH.Bridge.Gaussian
