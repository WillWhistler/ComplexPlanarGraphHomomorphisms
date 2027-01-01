module

public import SymPlGH.Bridge.PlaneFaceMaskCharacter
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParitySolverMachine
public import SymPlGH.Algorithm.Pfaffian.OrientationParityCharacter

/-!
# Binary face-incidence solver for Koszul masks

The standard polynomial-time TM2 solves arbitrary numeric
incidence systems. Here a supplied face numbering, endpoint table,
and phase target table identify its returned Boolean solution with the
edge mask required by the parity-shadow theorem. Building these two
numeric tables from the official RawCode remains a separate machine
obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

variable {Face : Type*} [Fintype Face] [DecidableEq Face]

private theorem boolFlipBit_xor (first second : Bool) :
    boolFlipBit (first ^^ second) =
      boolFlipBit first + boolFlipBit second := by
  cases first <;> cases second <;> decide

private theorem boolFlipBit_and (first second : Bool) :
    boolFlipBit (first && second) =
      boolFlipBit first * boolFlipBit second := by
  cases first <;> cases second <;> decide

/-- Boolean dot products are binary-field dot products on complete
physical rows. -/
theorem boolFlipBit_boolDot_ofFn
    (count : ℕ) (coeff values : Fin count → Bool) :
    boolFlipBit
        (boolDot (List.ofFn coeff) (List.ofFn values)) =
      ∑ index : Fin count,
        boolFlipBit (coeff index) *
          boolFlipBit (values index) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [List.ofFn_succ, List.ofFn_succ,
        boolDot_cons, boolFlipBit_xor,
        boolFlipBit_and, Fin.sum_univ_succ]
      congr 1
      exact ih (fun index => coeff index.succ)
        (fun index => values index.succ)

/-- Numeric face IDs and endpoint pairs correctly represent the
literal face equations of a fixed planar code. A machine producing
these tables may supply this record as its correctness certificate. -/
structure FaceMaskNumericData (Face : Type*)
    [Fintype Face] [DecidableEq Face] (code : RawCode) where
  faceCount : ℕ
  faceIndex : Face ≃ Fin faceCount
  source : Fin code.edgeCount → Face
  target : Fin code.edgeCount → Face
  targets : List Bool
  targets_length : targets.length = faceCount
  edges : List (ℕ × ℕ)
  edges_eq : edges = List.ofFn (fun edge : Fin code.edgeCount =>
    ((faceIndex (source edge)).val,
      (faceIndex (target edge)).val))
  target_phase : ∀ face : Face,
    boolFlipBit targets[(faceIndex face).val] =
      koszulBinaryPhase code
        (unitFaceCut source target face)

/-- Read one returned Boolean edge vector as a binary edge mask. -/
def FaceMaskNumericData.edgeMask
    {code : RawCode} (_data : FaceMaskNumericData Face code)
    (toggles : List Bool) :
    Fin code.edgeCount → ZMod 2 :=
  fun edge => boolFlipBit (toggles[edge.val]?.getD false)

/-- The numeric incidence coefficient at a numbered face is exactly
the corresponding elementary face-cut bit. -/
theorem FaceMaskNumericData.incidence_eq_unitCut
    {code : RawCode} (data : FaceMaskNumericData Face code)
    (face : Face) (edge : Fin code.edgeCount) :
    boolFlipBit
        (numericIncidenceBit (data.faceIndex face).val
          ((data.faceIndex (data.source edge)).val,
            (data.faceIndex (data.target edge)).val)) =
      unitFaceCut data.source data.target face edge := by
  have hs : (data.faceIndex (data.source edge)).val =
      (data.faceIndex face).val ↔
        data.source edge = face := by
    constructor
    · intro h
      exact data.faceIndex.injective (Fin.ext h)
    · intro h
      exact congrArg (fun value =>
        (data.faceIndex value).val) h
  have ht : (data.faceIndex (data.target edge)).val =
      (data.faceIndex face).val ↔
        data.target edge = face := by
    constructor
    · intro h
      exact data.faceIndex.injective (Fin.ext h)
    · intro h
      exact congrArg (fun value =>
        (data.faceIndex value).val) h
  by_cases hsource : data.source edge = face <;>
    by_cases htarget : data.target edge = face <;>
    simp [numericIncidenceBit, unitFaceCut_apply,
      hs, ht, hsource, htarget, boolFlipBit,
      show (1 : ZMod 2) + 1 = 0 by decide]

/-- A returned numeric incidence solution satisfies every elementary
face-mask equation exactly. -/
theorem FaceMaskNumericData.solution_face_equations
    {code : RawCode} (data : FaceMaskNumericData Face code)
    (toggles : List Bool)
    (hsolution : NumericIncidenceSolution
      data.targets data.edges toggles) :
    ∀ face : Face,
      koszulBinaryPhase code
          (unitFaceCut data.source data.target face) =
        edgeMaskPhase (data.edgeMask toggles)
          (unitFaceCut data.source data.target face) := by
  intro face
  have htoggleLength : toggles.length = code.edgeCount := by
    rw [hsolution.1, data.edges_eq]
    simp
  have hvertex : (data.faceIndex face).val <
      data.targets.length := by
    rw [data.targets_length]
    exact (data.faceIndex face).isLt
  have hrow := hsolution.2 ⟨(data.faceIndex face).val, hvertex⟩
  have htoggleList : toggles =
      List.ofFn (fun edge : Fin code.edgeCount =>
        toggles[edge.val]?.getD false) := by
    apply List.ext_getElem
    · simp [htoggleLength]
    · intro index hfirst hsecond
      simp [List.getElem_ofFn,
        List.getElem?_eq_getElem hfirst]
  have hcoeffList :
      (List.ofFn (fun edge : Fin code.edgeCount =>
        ((data.faceIndex (data.source edge)).val,
          (data.faceIndex (data.target edge)).val))).map
            (numericIncidenceBit (data.faceIndex face).val) =
      List.ofFn (fun edge : Fin code.edgeCount =>
        numericIncidenceBit (data.faceIndex face).val
          ((data.faceIndex (data.source edge)).val,
            (data.faceIndex (data.target edge)).val)) := by
    rw [List.map_ofFn]
    rfl
  have hdot :
      boolFlipBit
        (boolDot
          (data.edges.map
            (numericIncidenceBit (data.faceIndex face).val))
          toggles) =
        edgeMaskPhase (data.edgeMask toggles)
          (unitFaceCut data.source data.target face) := by
    rw [data.edges_eq, hcoeffList, htoggleList]
    rw [boolFlipBit_boolDot_ofFn]
    unfold edgeMaskPhase
    apply Finset.sum_congr rfl
    intro edge _
    rw [data.incidence_eq_unitCut face edge]
    simp [FaceMaskNumericData.edgeMask, mul_comm]
  calc
    koszulBinaryPhase code
        (unitFaceCut data.source data.target face) =
      boolFlipBit data.targets[(data.faceIndex face).val] :=
        (data.target_phase face).symm
    _ = boolFlipBit
          (boolDot
            (data.edges.map
              (numericIncidenceBit (data.faceIndex face).val))
            toggles) := by
          rw [hrow]
    _ = edgeMaskPhase (data.edgeMask toggles)
          (unitFaceCut data.source data.target face) := hdot

/-- A successful run of the polynomial-time numeric solver
returns an edge mask satisfying all supplied face equations. -/
theorem FaceMaskNumericData.solver_some_face_equations
    {code : RawCode} (data : FaceMaskNumericData Face code)
    (toggles : List Bool)
    (hresult : solveNumericIncidenceParityProgram.run
      (data.targets, data.edges) = some toggles) :
    ∀ face : Face,
      koszulBinaryPhase code
          (unitFaceCut data.source data.target face) =
        edgeMaskPhase (data.edgeMask toggles)
          (unitFaceCut data.source data.target face) :=
  data.solution_face_equations toggles
    (solveNumericIncidenceParityProgram_sound
      data.targets data.edges toggles hresult)

/-- If the supplied face table spans the code's even flows, the
solver's returned mask represents the Koszul phase on every allowed
parity assignment. -/
theorem FaceMaskNumericData.solver_some_phase_on_even
    {code : RawCode} (data : FaceMaskNumericData Face code)
    (hrange : LinearMap.range
      (endpointCutMap data.source data.target) =
        evenEdgeFlows code)
    (hadd : KoszulAdditiveOnEvenFlows code)
    (toggles : List Bool)
    (hresult : solveNumericIncidenceParityProgram.run
      (data.targets, data.edges) = some toggles) :
    ∀ bits ∈ evenEdgeFlows code,
      koszulBinaryPhase code bits =
        edgeMaskPhase (data.edgeMask toggles) bits :=
  edgeMaskPhase_of_unitFace_equations code
    data.source data.target hrange hadd
    (data.edgeMask toggles)
    (data.solver_some_face_equations toggles hresult)

private theorem boolFlipBit_injective :
    Function.Injective boolFlipBit := by
  intro first second h
  cases first <;> cases second <;>
    simp_all [boolFlipBit]

/-- A mathematically specified binary edge mask is also a Boolean
solution of the supplied numeric incidence equations. -/
theorem FaceMaskNumericData.mask_gives_numeric_solution
    {code : RawCode} (data : FaceMaskNumericData Face code)
    (mask : Fin code.edgeCount → ZMod 2)
    (hface : ∀ face : Face,
      koszulBinaryPhase code
          (unitFaceCut data.source data.target face) =
        edgeMaskPhase mask
          (unitFaceCut data.source data.target face)) :
    NumericIncidenceSolution data.targets data.edges
      (List.ofFn fun edge : Fin code.edgeCount =>
        zmod2FlipBool (mask edge)) := by
  refine ⟨?_, ?_⟩
  · rw [data.edges_eq]
    simp
  · intro vertex
    let face : Face :=
      data.faceIndex.symm
        (Fin.cast data.targets_length vertex)
    have hfaceId : data.faceIndex face =
        Fin.cast data.targets_length vertex := by
      simp [face]
    apply boolFlipBit_injective
    have hdot :
        boolFlipBit
          (boolDot
            (data.edges.map
              (numericIncidenceBit vertex.val))
            (List.ofFn fun edge : Fin code.edgeCount =>
              zmod2FlipBool (mask edge))) =
          edgeMaskPhase mask
            (unitFaceCut data.source data.target face) := by
      rw [data.edges_eq, List.map_ofFn]
      change boolFlipBit
          (boolDot
            (List.ofFn fun edge : Fin code.edgeCount =>
              numericIncidenceBit vertex.val
                ((data.faceIndex (data.source edge)).val,
                  (data.faceIndex (data.target edge)).val))
            (List.ofFn fun edge : Fin code.edgeCount =>
              zmod2FlipBool (mask edge))) = _
      rw [boolFlipBit_boolDot_ofFn]
      unfold edgeMaskPhase
      apply Finset.sum_congr rfl
      intro edge _
      have hvertexId : vertex.val =
          (data.faceIndex face).val := by
        rw [hfaceId]
        rfl
      rw [hvertexId,
        data.incidence_eq_unitCut face edge,
        boolFlipBit_zmod2FlipBool]
      ring
    calc
      boolFlipBit
          (boolDot
            (data.edges.map
              (numericIncidenceBit vertex.val))
            (List.ofFn fun edge : Fin code.edgeCount =>
              zmod2FlipBool (mask edge))) =
        edgeMaskPhase mask
          (unitFaceCut data.source data.target face) := hdot
      _ = koszulBinaryPhase code
          (unitFaceCut data.source data.target face) :=
        (hface face).symm
      _ = boolFlipBit data.targets[vertex.val] := by
        rw [← data.target_phase face]
        simp [hfaceId]

/-- Under the proved additivity and face-spanning hypotheses, the
supplied numeric system is consistent. The polynomial-time
solver therefore returns an actual edge-mask vector. -/
theorem FaceMaskNumericData.solver_returns_some
    {code : RawCode} (data : FaceMaskNumericData Face code)
    (hrange : LinearMap.range
      (endpointCutMap data.source data.target) =
        evenEdgeFlows code)
    (hadd : KoszulAdditiveOnEvenFlows code) :
    ∃ toggles : List Bool,
      solveNumericIncidenceParityProgram.run
        (data.targets, data.edges) = some toggles := by
  obtain ⟨mask, hmask⟩ :=
    exists_koszulEdgeMask_of_additive code hadd
  have hface (face : Face) :
      koszulBinaryPhase code
          (unitFaceCut data.source data.target face) =
        edgeMaskPhase mask
          (unitFaceCut data.source data.target face) := by
    have hunit :
        unitFaceCut data.source data.target face ∈
          evenEdgeFlows code := by
      rw [← hrange]
      exact ⟨Pi.single face 1, rfl⟩
    exact hmask _ hunit
  have hsolution := data.mask_gives_numeric_solution
    mask hface
  cases hresult : solveNumericIncidenceParityProgram.run
      (data.targets, data.edges) with
  | none =>
      have : ¬∃ values,
          NumericIncidenceSolution
            data.targets data.edges values :=
        solveNumericIncidenceParityProgram_none_no_solution
          data.targets data.edges hresult
      exact False.elim (this ⟨_, hsolution⟩)
  | some toggles =>
      exact ⟨toggles, rfl⟩

end SymPlGH.Bridge
