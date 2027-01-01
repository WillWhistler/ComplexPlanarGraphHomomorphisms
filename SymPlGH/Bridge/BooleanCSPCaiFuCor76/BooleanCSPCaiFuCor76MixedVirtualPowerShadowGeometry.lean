module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerPhysicalRows
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeftRotation
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafSource

/-!
# Shadow-label reuse of the planar repeated-leaf theorem

The geometric leaf constructor depends on numeric source labels only
through the leaf-site list. Subtracting the fixed original-language
offset gives the old one-table site list exactly. This transports the
full physical planarity proof to arbitrary original F
constraints without assuming those constraints are ternary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Relabel numeric rows only for selecting leaf sites; the physical
RawCode and original source value are never replaced by this shadow. -/
def caiFuCor76MixedPowerShadowCode
    (baseCount : ℕ) (code : RawInstance) : RawInstance where
  variableCount := code.variableCount
  constraints := code.constraints.map fun row =>
    { row with label := row.label - baseCount }

/-- Site selection by a shifted shadow label is exactly the direct
mixed virtual-menu site selection, including original F rows. -/
theorem caiFuCor76MixedPowerShadow_sites
    (baseCount : ℕ) (code : RawInstance) (base : RawCode) :
    caiFuCor76OneUnaryLeafSites
        (caiFuCor76MixedPowerShadowCode baseCount code) base =
      caiFuCor76MixedPowerLeafSites baseCount code base := by
  simp only [caiFuCor76OneUnaryLeafSites,
    caiFuCor76MixedPowerLeafSites,
    caiFuCor76MixedPowerShadowCode, List.zip_map_left,
    List.flatMap_map]
  apply List.flatMap_congr
  intro pair hpair
  cases pair with
  | mk row right =>
      simp only
      rw [caiFuCor76MixedPowerCount_eq_sub]
      rfl

/-- The typed mixed leaf code is literally the old generic leaf code
applied to shadow labels. No source table is changed. -/
theorem caiFuCor76MixedPowerLeafCode_eq_shadow
    (baseCount : ℕ) (code : RawInstance) (base : RawCode) :
    caiFuCor76MixedPowerLeafCode baseCount code base =
      caiFuCor76OneUnaryLeafCode
        (caiFuCor76MixedPowerShadowCode baseCount code) base := by
  unfold caiFuCor76MixedPowerLeafCode caiFuCor76OneUnaryLeafCode
  dsimp only
  rw [caiFuCor76MixedPowerShadow_sites]

/-- The new right rows remain in right-major edge order, regardless
of the original fixed-language signature arities. -/
theorem caiFuCor76MixedPowerLeafCode_sourceRightMajor
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    (sidePorts
      (caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2).right).map Fin.val =
      List.range
        (caiFuCor76MixedPowerLeafCode P.palette.right.length
          input.val.1 input.val.2).edgeCount := by
  rw [caiFuCor76MixedPowerLeafCode_eq_shadow]
  apply caiFuCor76OneUnaryLeafCode_rightMajor
  simpa [sidePorts, List.flatMap_def, List.map_flatten,
    List.map_map, Function.comp_def] using
      input.source_right_port_word P
        (languageOfList
          (caiFuCor76MixedVirtualPresentation P table ω).palette.right)

/-- The typed mixed repeated-leaf code has exact one-to-one incidence
on both shores. -/
theorem caiFuCor76MixedPowerLeafCode_sourceIncidence
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    (∀ edge : Fin
      (caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2).edgeCount,
      (sidePorts
        (caiFuCor76MixedPowerLeafCode P.palette.right.length
          input.val.1 input.val.2).left).count edge = 1) ∧
    (∀ edge : Fin
      (caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2).edgeCount,
      (sidePorts
        (caiFuCor76MixedPowerLeafCode P.palette.right.length
          input.val.1 input.val.2).right).count edge = 1) := by
  rw [caiFuCor76MixedPowerLeafCode_eq_shadow]
  constructor
  · exact caiFuCor76OneUnaryLeafCode_leftIncidence
      _ _ (input.incidence_counts P
        (languageOfList
          (caiFuCor76MixedVirtualPresentation P table ω
            ).palette.right)).1
  · intro edge
    exact caiFuCor76OneUnaryLeafCode_rightIncidence _ _
      (by
        simpa [sidePorts, List.flatMap_def, List.map_flatten,
          List.map_map, Function.comp_def] using
          input.source_right_port_word P
            (languageOfList
              (caiFuCor76MixedVirtualPresentation P table ω
                ).palette.right)) edge

/-- The full literal mixed RawCode is planar, including arbitrary
original F rows and repeated virtual unary occurrences. -/
theorem caiFuCor76MixedPowerLeafCode_sourceIsPlane
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    (caiFuCor76MixedPowerLeafCode P.palette.right.length
      input.val.1 input.val.2).IsPlane := by
  rw [caiFuCor76MixedPowerLeafCode_eq_shadow]
  let shadow := caiFuCor76MixedPowerShadowCode
    P.palette.right.length input.val.1
  let base := input.val.2
  have hinc := input.incidence_counts P
    (languageOfList
      (caiFuCor76MixedVirtualPresentation P table ω).palette.right)
  exact caiFuCor76OneUnaryLeafCode_isPlane shadow base
    hinc.1 hinc.2
    (input.code_is_plane P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right))
    (caiFuCor76OneUnaryLeafCode_leftIncidence shadow base hinc.1)
    (fun edge =>
      caiFuCor76OneUnaryLeafCode_rightIncidence shadow base
        (by
          simpa [sidePorts, List.flatMap_def, List.map_flatten,
            List.map_map, Function.comp_def] using
            input.source_right_port_word P
              (languageOfList
                (caiFuCor76MixedVirtualPresentation P table ω
                  ).palette.right)) edge)

/-- The numeric CSP label word alone carries signature labels;
the entire enlarged physical RawCode keeps its zero geometry labels. -/
theorem caiFuCor76MixedPowerLeafCode_sourceZeroLabels
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    (∀ row ∈ (caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2).left, row.label = 0) ∧
    (∀ row ∈ (caiFuCor76MixedPowerLeafCode P.palette.right.length
        input.val.1 input.val.2).right, row.label = 0) := by
  rw [caiFuCor76MixedPowerLeafCode_eq_shadow]
  apply caiFuCor76OneUnaryLeafCode_zeroLabels
  · rw [input.code_eq_embedding P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl
  · rw [input.code_eq_embedding P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl

end SymPlGH.Bridge
