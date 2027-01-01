module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeParitySolverCorrect
public import SymPlGH.Problem.BooleanCSPProductTypeScalarParityValue

/-!
# Checked product-type source as a Boolean endpoint cut system

Every physical parity edge printed from a checked numeric CSP has
in-range variable endpoints. The physical edge list therefore defines
a finite labelled multigraph with an arbitrary edge-parity target.
Its cut-map fibre is exactly the binary parity-feasibility predicate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

noncomputable abbrev printedEdges :=
  (fixedProductTypeAllEdgesProgram P language data).run code

/-- Every printed endpoint is a declared source variable. -/
theorem printedEdge_bounds
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (edge : ℕ × (ℕ × Bool))
    (hedge : edge ∈ printedEdges P language data code) :
    edge.1 < code.variableCount ∧ edge.2.1 < code.variableCount := by
  change edge ∈ (fixedProductTypeAllEdgesProgram
    P language data).run code at hedge
  rw [fixedProductTypeAllEdgesProgram_checked
    P language data code hwell] at hedge
  obtain ⟨row, hrow, hedge⟩ := List.mem_flatten.mp hedge
  obtain ⟨constraint, rfl⟩ := List.mem_ofFn.mp hrow
  obtain ⟨relation, _, rfl⟩ := List.mem_map.mp hedge
  exact ⟨(code.variableAt hwell constraint relation.left).isLt,
    (code.variableAt hwell constraint relation.right).isLt⟩

/-- First endpoint of a physically printed parity edge, with its
range proof erased from the source bytes. -/
noncomputable def fixedProductTypeCutSource
    (index : Fin (printedEdges P language data code).length) :
    Fin code.variableCount :=
  ⟨((printedEdges P language data code).get index).1,
    (printedEdge_bounds P language data code hwell _
      (List.get_mem _ index)).1⟩

/-- Second endpoint of a physically printed parity edge. -/
noncomputable def fixedProductTypeCutTarget
    (index : Fin (printedEdges P language data code).length) :
    Fin code.variableCount :=
  ⟨((printedEdges P language data code).get index).2.1,
    (printedEdge_bounds P language data code hwell _
      (List.get_mem _ index)).2⟩

/-- Edge target `1` denotes disequality; target `0` denotes equality. -/
noncomputable def fixedProductTypeCutRhs
    (index : Fin (printedEdges P language data code).length) :
    ZMod 2 :=
  if ((printedEdges P language data code).get index).2.2
    then 1 else 0

private theorem finTwoParity_iff_cut
    (first second : Fin 2) (unequal : Bool) :
    (if unequal then first ≠ second else first = second) ↔
      (ZMod.finEquiv 2) first + (ZMod.finEquiv 2) second =
        if unequal then 1 else 0 := by
  fin_cases first <;> fin_cases second <;> cases unequal <;> decide

private theorem printedEdgeHolds_iff_cut
    (assignment : Fin code.variableCount → Fin 2)
    (index : Fin (printedEdges P language data code).length) :
    NumericProductTypeEdgeHolds assignment
      ((printedEdges P language data code).get index) ↔
      (ZMod.finEquiv 2)
          (assignment (fixedProductTypeCutSource
            P language data code hwell index)) +
        (ZMod.finEquiv 2)
          (assignment (fixedProductTypeCutTarget
            P language data code hwell index)) =
        fixedProductTypeCutRhs P language data code index := by
  have hbounds := printedEdge_bounds P language data code hwell
    _ (List.get_mem _ index)
  let edge := (printedEdges P language data code).get index
  have hleftBound : edge.1 < code.variableCount := hbounds.1
  have hrightBound : edge.2.1 < code.variableCount := hbounds.2
  have hleft : (List.ofFn assignment).getD edge.1 0 =
      assignment ⟨edge.1, hleftBound⟩ := by
    simp [hleftBound]
  have hright : (List.ofFn assignment).getD edge.2.1 0 =
      assignment ⟨edge.2.1, hrightBound⟩ := by
    simp [hrightBound]
  change (if edge.2.2 then
      (List.ofFn assignment).getD edge.1 0 ≠
        (List.ofFn assignment).getD edge.2.1 0
    else (List.ofFn assignment).getD edge.1 0 =
        (List.ofFn assignment).getD edge.2.1 0) ↔
      (ZMod.finEquiv 2) (assignment ⟨edge.1, hleftBound⟩) +
        (ZMod.finEquiv 2) (assignment ⟨edge.2.1, hrightBound⟩) =
          if edge.2.2 then 1 else 0
  rw [hleft, hright]
  exact finTwoParity_iff_cut _ _ _

/-- The binary parity constraints of the checked CSP are precisely the fibre
of the printed endpoint cut map at its physical parity-target bits. -/
theorem fixedProductTypeConsistent_iff_cut
    (assignment : Fin code.variableCount → Fin 2) :
    (data.instanceFactorization P language code hwell).Consistent
      (code.denoteWeighted language hwell) assignment ↔
      endpointCutMap
        (fixedProductTypeCutSource P language data code hwell)
        (fixedProductTypeCutTarget P language data code hwell)
        (fun vertex => (ZMod.finEquiv 2) (assignment vertex)) =
          fixedProductTypeCutRhs P language data code := by
  rw [fixedProductTypeConsistent_iff_printedEdges
    P language data code hwell assignment]
  constructor
  · intro h
    funext index
    rw [endpointCutMap_apply]
    exact (printedEdgeHolds_iff_cut
      P language data code hwell assignment index).mp
        (h _ (List.get_mem _ index))
  · intro h edge hedge
    obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hedge
    subst edge
    have hrow := congrFun h index
    rw [endpointCutMap_apply] at hrow
    exact (printedEdgeHolds_iff_cut
      P language data code hwell assignment index).mpr hrow

end SymPlGH.Bridge
