module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafRowsProgram

/-!
# Exact source-paid variable rows for repeated unary leaves

The source-paid TM2 row printer follows the same reverse attachment
order as the explicit encoded incidence code, including repeated sites.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

private theorem caiFuCor76PowerPrintedPort_exact
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (old : Fin base.edgeCount) :
    (old.val :: (((((sites.map Fin.val).mapIdx fun index site =>
        (index, site)).filter fun pair => decide (old.val = pair.2)).map
        Prod.fst).reverse.map fun index => base.edgeCount + index)) =
      ((caiFuCor76PowerOldEdge base sites.length old ::
        caiFuCor76PowerLeavesAt base sites old).map Fin.val) := by
  have hmap :
      (sites.map Fin.val).mapIdx (fun index site => (index, site)) =
        sites.mapIdx (fun index site => (index, site.val)) := by
    simp [List.mapIdx_eq_zipIdx_map, List.zipIdx_map,
      List.map_map, Function.comp_def]
  rw [hmap, List.mapIdx_eq_ofFn, List.ofFn_eq_map]
  simp [caiFuCor76PowerLeavesAt, caiFuCor76PowerOldEdge,
    caiFuCor76PowerNewEdge, List.map_reverse, List.filter_reverse,
    List.filter_map, List.map_map, Function.comp_def,
    Bool.beq_eq_decide_eq, Fin.ext_iff, eq_comm]

/-- Every paid variable row is the numeric view of the explicit typed
leaf row, including all repeated attachments to the same old dart. -/
theorem caiFuCor76PowerPrintedRows_exact
    (code : RawInstance) (base : RawCode) :
    caiFuCor76PowerPrintedRows base.edgeCount
        ((caiFuCor76OneUnaryLeafSites code base).map Fin.val)
        (base.left.map fun row => row.ports.map Fin.val) =
      (caiFuCor76OneUnaryLeafCode code base).left.map
        (fun row => row.ports.map Fin.val) := by
  simp only [caiFuCor76PowerPrintedRows,
    caiFuCor76OneUnaryLeafCode, List.map_map]
  apply List.map_congr_left
  intro row hrow
  simp only [Function.comp_def, caiFuCor76PowerLeafLeftRow,
    List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro edge hedge
  exact caiFuCor76PowerPrintedPort_exact base
    (caiFuCor76OneUnaryLeafSites code base) edge

/-- The source-paid physical pair printer agrees exactly with the
explicit enlarged incidence code on certified planar inputs. -/
theorem caiFuCor76PowerPhysicalPairProgram_sourceExact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    caiFuCor76PowerPhysicalPairProgram.run input.val =
      (caiFuCor76OneUnaryRawRewrite input.val.1,
        (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).left.map
          (fun row => row.ports.map Fin.val)) := by
  rw [caiFuCor76PowerPhysicalPairProgram_run,
    caiFuCor76PowerLeafSitesProgram_sourceExact P table ω input,
    caiFuCor76PowerPrintedRows_exact]

/-- The certified source's zero geometry labels stay zero in the
explicit repeated-leaf code. -/
theorem caiFuCor76OneUnaryLeafCode_sourceZeroLabels
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    (∀ row ∈ (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).left,
      row.label = 0) ∧
    (∀ row ∈ (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).right,
      row.label = 0) := by
  apply caiFuCor76OneUnaryLeafCode_zeroLabels
  · rw [input.code_eq_embedding P
      (caiFuCor76TargetLanguage table ω)]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl
  · rw [input.code_eq_embedding P
      (caiFuCor76TargetLanguage table ω)]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl

end SymPlGH.Bridge
