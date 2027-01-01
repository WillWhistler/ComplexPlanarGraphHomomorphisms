module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafCode
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceRightArity

/-!
# Source arity accounting for fourth-root unary leaves

Each legal source unary row has one original incidence edge. Its
requested leaf sites therefore match exactly the number of additional
original-unary rows printed by the numeric TM2 rewrite.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]

private theorem caiFuCor76PowerSitesAt_length
    (table : (Fin 3 → Fin 2) → K) (ω : K)
    (variableCount edgeCount : ℕ)
    (row : RawConstraint) (right : Row edgeCount)
    (hrow : row.WellFormed
      (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
      variableCount)
    (harity : right.ports.length = row.scope.length) :
    ((right.ports.take 1).flatMap fun edge =>
      List.replicate
        (caiFuCor76PowerCountOfLabel row.label - 1) edge).length =
      caiFuCor76PowerCountOfLabel row.label - 1 := by
  by_cases hzero : row.label = 0
  · simp [hzero, caiFuCor76PowerCountOfLabel]
  · have hscope := caiFuCor76PowerUnaryRow_scopeLength
      table ω variableCount row hrow hzero
    have hright : right.ports.length = 1 := harity.trans hscope
    obtain ⟨edge, heq⟩ := List.length_eq_one_iff.mp hright
    cases right with
    | mk label ports =>
      dsimp at heq
      subst ports
      simp

private theorem caiFuCor76PowerSites_length_aux
    (table : (Fin 3 → Fin 2) → K) (ω : K)
    (variableCount edgeCount : ℕ)
    (items : List RawConstraint) (right : List (Row edgeCount))
    (hwell : ∀ row ∈ items,
      row.WellFormed
        (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
        variableCount)
    (harities : right.map (fun row => row.ports.length) =
      items.map (fun row => row.scope.length)) :
    ((items.zip right).flatMap fun pair =>
      (pair.2.ports.take 1).flatMap fun edge =>
        List.replicate
          (caiFuCor76PowerCountOfLabel pair.1.label - 1) edge).length =
      (items.map fun row =>
        caiFuCor76PowerCountOfLabel row.label - 1).sum := by
  induction items generalizing right with
  | nil =>
      simp
  | cons item rest ih =>
      cases right with
      | nil =>
          simp at harities
      | cons head tail =>
          have hhead : head.ports.length = item.scope.length :=
            (List.cons.inj harities).1
          have htail : tail.map (fun row => row.ports.length) =
              rest.map (fun row => row.scope.length) :=
            (List.cons.inj harities).2
          have hitem := hwell item (by simp)
          have hrest : ∀ row ∈ rest,
              row.WellFormed
                (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
                variableCount := by
            intro row hmem
            exact hwell row (by simp [hmem])
          simp only [List.zip_cons_cons, List.flatMap_cons,
            List.length_append, List.map_cons, List.sum_cons]
          rw [caiFuCor76PowerSitesAt_length
            table ω variableCount edgeCount item head hitem hhead,
            ih tail hrest htail]

/-- Exact count of physical new leaf edges on a certified source.
This also identifies the extra right-row count of the numeric rewrite. -/
theorem caiFuCor76OneUnaryLeafSites_length_source
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    (caiFuCor76OneUnaryLeafSites input.val.1 input.val.2).length =
      (input.val.1.constraints.flatMap
        caiFuCor76PowerExtraRows).length := by
  let code := input.val.1
  let base := input.val.2
  have hlength := caiFuCor76PowerSites_length_aux
    table ω code.variableCount base.edgeCount code.constraints
    base.right input.property.wellFormed.constraintWellFormed
    (input.rightPortCounts_eq_scopeLengths P
      (caiFuCor76TargetLanguage table ω))
  calc
    _ = (code.constraints.map fun row =>
        caiFuCor76PowerCountOfLabel row.label - 1).sum := hlength
    _ = (code.constraints.flatMap
        caiFuCor76PowerExtraRows).length := by
      simp [List.length_flatMap, caiFuCor76PowerExtraRows]

/-- The encoded right arities exactly match the raw numeric printer's
old rows followed by one singleton row per scheduled leaf. -/
theorem caiFuCor76OneUnaryLeafCode_sourceRightPortLengths
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).right.map
        (fun row => row.ports.length) =
      (caiFuCor76OneUnaryRawRewrite input.val.1).constraints.map
        (fun row => row.scope.length) := by
  rw [caiFuCor76OneUnaryLeafCode_rightPortLengths,
    input.rightPortCounts_eq_scopeLengths P
      (caiFuCor76TargetLanguage table ω)]
  simp only [caiFuCor76OneUnaryRawRewrite, List.map_append,
    List.map_map]
  have hextra :
      ∀ extra ∈ input.val.1.constraints.flatMap
        caiFuCor76PowerExtraRows,
        extra.scope.length = 1 := by
    intro extra hmem
    obtain ⟨row, hrow, hmemExtra⟩ := List.mem_flatMap.mp hmem
    have hrowWell := input.property.wellFormed.constraintWellFormed
      row hrow
    have hlabel : row.label ≠ 0 := by
      intro hzero
      simp [caiFuCor76PowerExtraRows, hzero,
        caiFuCor76PowerCountOfLabel] at hmemExtra
    have hscope := caiFuCor76PowerUnaryRow_scopeLength
      table ω input.val.1.variableCount row hrowWell hlabel
    have heq : extra = { label := 1, scope := row.scope } :=
      (List.mem_replicate.mp hmemExtra).2
    simpa [heq] using hscope
  have hmap :
      (input.val.1.constraints.flatMap caiFuCor76PowerExtraRows).map
        (fun row => row.scope.length) =
      List.replicate
        (input.val.1.constraints.flatMap caiFuCor76PowerExtraRows).length
        1 := by
    have hcongr := List.map_congr_left
      (l := input.val.1.constraints.flatMap caiFuCor76PowerExtraRows)
      (f := fun row => row.scope.length)
      (g := fun _ => 1) hextra
    simpa using hcongr
  rw [hmap, caiFuCor76OneUnaryLeafSites_length_source
    P table ω input]
  congr 1

private theorem caiFuCor76OneUnaryLeafCode_sidePortsRight
    (code : RawInstance) (base : RawCode) :
    let sites := caiFuCor76OneUnaryLeafSites code base
    sidePorts (caiFuCor76OneUnaryLeafCode code base).right =
      (sidePorts base.right).map
        (caiFuCor76PowerOldEdge base sites.length) ++
      List.ofFn (caiFuCor76PowerNewEdge base sites.length) := by
  dsimp only
  let sites := caiFuCor76OneUnaryLeafSites code base
  have hsingle (ports : List (Fin sites.length)) :
      (ports.flatMap fun index =>
        [caiFuCor76PowerNewEdge base sites.length index]) =
      ports.map (caiFuCor76PowerNewEdge base sites.length) := by
    induction ports with
    | nil => rfl
    | cons index tail ih => simp [ih]
  simp only [sidePorts, caiFuCor76OneUnaryLeafCode,
    List.flatMap_append, caiFuCor76PowerLeafOldRightRow,
    List.flatMap_map, List.map_flatMap]
  congr 1
  rw [List.ofFn_eq_map]
  rw [List.flatMap_map]
  simpa [List.ofFn_eq_map] using hsingle (List.finRange sites.length)

/-- The new physical incidence code numbers old edges first and then
the appended source-paid unary leaf edges, with no gaps. -/
theorem caiFuCor76OneUnaryLeafCode_rightMajor
    (code : RawInstance) (base : RawCode)
    (hmajor : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount) :
    (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).map
        Fin.val =
      List.range (caiFuCor76OneUnaryLeafCode code base).edgeCount := by
  let sites := caiFuCor76OneUnaryLeafSites code base
  change (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).map
      (fun edge : Fin (base.edgeCount + sites.length) => edge.val) =
    List.range (base.edgeCount + sites.length)
  rw [caiFuCor76OneUnaryLeafCode_sidePortsRight]
  rw [List.map_append]
  have hold : ((sidePorts base.right).map
        (caiFuCor76PowerOldEdge base sites.length)).map Fin.val =
      List.range base.edgeCount := by
    simpa [List.map_map, caiFuCor76PowerOldEdge,
      Function.comp_def] using hmajor
  have hnew :
      (List.ofFn (caiFuCor76PowerNewEdge base sites.length)).map
          Fin.val =
        (List.range sites.length).map
          (fun edge => base.edgeCount + edge) := by
    calc
      _ = (List.finRange sites.length).map
          (fun index => base.edgeCount + index.val) := by
            simp only [List.ofFn_eq_map, List.map_map]
            congr 1
      _ = _ := by
        rw [← List.map_coe_finRange_eq_range]
        simp only [List.map_map, Function.comp_def]
  rw [hold, hnew]
  exact (List.range_add).symm

/-- The source's certified old right-major order extends to the
physical unary-power code. -/
theorem caiFuCor76OneUnaryLeafCode_sourceRightMajor
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    (sidePorts
      (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).right).map
        Fin.val =
      List.range
        (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).edgeCount := by
  apply caiFuCor76OneUnaryLeafCode_rightMajor
  simpa [sidePorts, List.flatMap_def, List.map_flatten,
    List.map_map, Function.comp_def] using
      input.source_right_port_word P
        (caiFuCor76TargetLanguage table ω)

/-- The right-major word also gives exact complete right incidence:
every old and new edge occurs once on the constraint shore. -/
theorem caiFuCor76OneUnaryLeafCode_rightIncidence
    (code : RawInstance) (base : RawCode)
    (hmajor : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount)
    (edge : Fin (caiFuCor76OneUnaryLeafCode code base).edgeCount) :
    (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
      edge = 1 := by
  have hmajorNew := caiFuCor76OneUnaryLeafCode_rightMajor
    code base hmajor
  have hcount :
      ((sidePorts (caiFuCor76OneUnaryLeafCode code base).right).map
        Fin.val).count edge.val = 1 := by
    rw [hmajorNew, List.count_range]
    have hlt : edge.val <
        base.edgeCount + (caiFuCor76OneUnaryLeafSites code base).length :=
      edge.isLt
    simp [hlt]
  exact (List.count_map_of_injective
    (sidePorts (caiFuCor76OneUnaryLeafCode code base).right)
    Fin.val Fin.val_injective edge).symm.trans hcount

/-- The one-unary leaf code of a source uses each edge once on the right. -/
theorem caiFuCor76OneUnaryLeafCode_sourceRightIncidence
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω))
    (edge : Fin
      (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).edgeCount) :
    (sidePorts
      (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).right).count
        edge = 1 := by
  have hmajor := caiFuCor76OneUnaryLeafCode_sourceRightMajor
    P table ω input
  have hcount :
      ((sidePorts
        (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).right).map
          Fin.val).count edge.val = 1 := by
    rw [hmajor, List.count_range]
    have hlt : edge.val < input.val.2.edgeCount +
        (caiFuCor76OneUnaryLeafSites input.val.1 input.val.2).length :=
      edge.isLt
    simp [hlt]
  exact (List.count_map_of_injective
    (sidePorts
      (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).right)
    Fin.val Fin.val_injective edge).symm.trans hcount

end SymPlGH.Bridge
