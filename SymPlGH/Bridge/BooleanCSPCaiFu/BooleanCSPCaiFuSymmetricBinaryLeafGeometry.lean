module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafRows
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedLeafPlanar
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceRightArity
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceEndpoint
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceGeometry

/-!
# Physical sites for one selected unary-leaf pass

The selected-site surgery applies to any certified planar
incidence source. Here its sites are paired with the generic numeric
rewrite, for either the first binary pass or the second unary pass.
Repeated source variables remain separate occurrence edges.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem caiFuBinarySelectedSites_length_aux {n : ℕ}
    (items : List RawConstraint) (right : List (Row n))
    (selectedLabel : ℕ)
    (harities : right.map (fun row => row.ports.length) =
      items.map (fun row => row.scope.length)) :
    ((items.zip right).flatMap fun pair =>
      if pair.1.label = selectedLabel then pair.2.ports else []).length =
    ((items.filter fun row => row.label = selectedLabel).flatMap
      RawConstraint.scope).length := by
  induction items generalizing right with
  | nil => simp
  | cons item tail ih =>
      cases right with
      | nil => simp at harities
      | cons row rest =>
          have hhead : row.ports.length = item.scope.length :=
            (List.cons.inj harities).1
          have htail : rest.map (fun row => row.ports.length) =
              tail.map (fun row => row.scope.length) :=
            (List.cons.inj harities).2
          simp only [List.zip_cons_cons, List.flatMap_cons,
            List.filter_cons]
          by_cases h : item.label = selectedLabel
          · simp [h, hhead, ih rest htail]
          · simpa [h] using ih rest htail

/-- A selected physical port is printed exactly once for each
selected numeric scope entry. -/
theorem caiFuBinarySelectedLeafSites_sourceLength
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel : ℕ) :
    (caiFuMixedSelectedLeafSites input.val.1 input.val.2
      selectedLabel).length =
    ((input.val.1.constraints.filter fun row =>
      row.label = selectedLabel).flatMap RawConstraint.scope).length := by
  exact caiFuBinarySelectedSites_length_aux
    input.val.1.constraints input.val.2.right selectedLabel
    (input.rightPortCounts_eq_scopeLengths P language)

/-- The physical code's new edge count equals the numeric rewrite's
scope-entry count, including empty and repeated-variable instances. -/
theorem caiFuBinarySelectedLeafCode_scopeEntryCount
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel newLabel : ℕ) :
    (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
      input.val.1).scopeEntryCount =
    (caiFuMixedSelectedLeafCode input.val.1 input.val.2
      selectedLabel).edgeCount := by
  rw [RawInstance.scopeEntryCount,
    caiFuBinarySelectedUnaryRawStep_scopeLengths,
    List.sum_append]
  simp only [List.sum_replicate, nsmul_eq_mul,
    mul_one]
  rw [show (input.val.1.constraints.map
      (fun row => row.scope.length)).sum =
      input.val.1.scopeEntryCount from rfl,
    input.scopeEntryCount_eq_edgeCount P language]
  exact congrArg (Nat.add input.val.2.edgeCount)
    (caiFuBinarySelectedLeafSites_sourceLength
      P language input selectedLabel).symm

/-- Numeric and physical right-row arities agree after one pass. -/
theorem caiFuBinarySelectedLeafCode_rightPortLengths
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel newLabel : ℕ) :
    (caiFuMixedSelectedLeafCode input.val.1 input.val.2
      selectedLabel).right.map (fun row => row.ports.length) =
    (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
      input.val.1).constraints.map
        (fun row => row.scope.length) := by
  rw [caiFuMixedSelectedLeafCode_rightPortLengths,
    input.rightPortCounts_eq_scopeLengths P language,
    caiFuBinarySelectedUnaryRawStep_scopeLengths]
  rw [caiFuBinarySelectedLeafSites_sourceLength
    P language input selectedLabel]

/-- The actual selected-site code has complete incidence and is
planar for every planar source, independently of source arities. -/
theorem caiFuBinarySelectedLeafCode_sourcePlane
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel : ℕ) :
    (caiFuMixedSelectedLeafCode input.val.1 input.val.2
      selectedLabel).IsPlane := by
  let code := input.val.1
  let base := input.val.2
  have hinc := input.incidence_counts P language
  have hnewLeft := caiFuMixedSelectedLeafCode_leftIncidence
    code base selectedLabel hinc.1
  have hnewRight := caiFuMixedSelectedLeafCode_rightIncidence
    code base selectedLabel
      (by
        calc
          (sidePorts base.right).map Fin.val =
              (base.right.map
                (fun row => row.ports.map Fin.val)).flatten := by
              simp [sidePorts, List.flatMap_def,
                List.map_flatten, List.map_map, Function.comp_def]
          _ = List.range base.edgeCount :=
            input.source_right_port_word P language)
  exact caiFuMixedSelectedLeafCode_isPlane
    code base selectedLabel hinc.1 hinc.2
      (input.code_is_plane P language)
      hnewLeft hnewRight

end SymPlGH.Bridge
