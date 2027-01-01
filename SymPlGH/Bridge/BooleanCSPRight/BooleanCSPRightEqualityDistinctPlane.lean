module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDartContourRotation
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDistinctPrintedMatches
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityTerminalRightRows
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityEulerBridge
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDistinctLeftCoverage
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySourceRightCoverage

/-!
# Euler planarity of the literal distinct-variable equality splice

Two certified nonloop contractions keep the disconnected Euler
measure. The exact printed edge renumbering preserves the vertex
rotation from the splice and the paired dart flip.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Problem SymPlGH.Problem.CSP

private noncomputable def rightEqualityTwoNonloopPrintedRotationIso
    (base : RawCode) (blockStart : ℕ) (hbinary : blockStart + 1 < base.edgeCount)
    (rotation : Equiv.Perm (Dart base))
    (left right : List (Row (base.edgeCount - 2))) :
    let target : RawCode := ⟨base.edgeCount - 2, left, right⟩
    let source := rawEqualityContractionState base rotation
    let edge := rightEqualityFirstEdge base.edgeCount blockStart hbinary
    let middle := rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
    let far := rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
    let different : (edge, false) ≠ (edge, true) := by simp
    let first := source.contractNonloopEdgeState (edge, false) (edge, true) different
    let terminal := first.contractNonloopEdgeState middle far (by
      intro same
      have := congrArg (fun dart : PairSurvivor (edge, false) (edge, true) => dart.val.2) same
      cases this)
    (rawPermutationSystem target (rightEqualityTwoNonloopPrintedRotation base blockStart hbinary
      (rawPermutationSystem base rotation))).Isomorphism terminal.system := by
  dsimp only
  let E := rightEqualityTerminalDartEquivTrueFirst base.edgeCount blockStart hbinary
  refine ⟨E, ?_, ?_⟩
  · intro dart
    simp only [rawPermutationSystem, rightEqualityTwoNonloopPrintedRotation,
      FiniteContractionState.contractNonloopEdgeState, rawEqualityContractionState]
    apply rightEqualityTransportPerm_apply
  · intro dart
    simp only [rawPermutationSystem, FiniteContractionState.contractNonloopEdgeState,
      rawEqualityContractionState, PermutationSystem.contractNonloopEdge,
      PermutationSystem.swapLeft, PermutationSystem.erasePairedEdge]
    exact rightEqualityTerminalDartEquiv_trueFirst_flip base blockStart hbinary dart

private theorem eulerMeasure_eq_of_state_isomorphism {first second : FiniteContractionState}
    (physical : first.system.Isomorphism second.system) (count : first.edgeCount = second.edgeCount) :
    first.eulerMeasure = second.eulerMeasure := by
  let := first.finite
  let := first.decEq
  let := second.finite
  let := second.decEq
  unfold FiniteContractionState.eulerMeasure
  rw [physical.eulerPotential_eq, count]

private theorem spliceEqualityCode_isPlane_of_matches
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (distinct : first ≠ second)
    (scope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val])
    (hrot : RotationMatches (input.spliceEqualityCode P language selected first second scope)
      (rightEqualityTwoNonloopPrintedRotation input.val.2 (input.val.1.scopePrefixCount selected)
        (input.selectedEquality_secondEdgeBound P language selected first second scope)
        (rawPermutationSystem input.val.2
          (contourRowsRotation (rightEqualityRawDartRows input.val.2))))) :
    (input.spliceEqualityCode P language selected first second scope).IsPlane := by
  let base := input.val.2
  let blockStart := input.val.1.scopePrefixCount selected
  let hbinary := input.selectedEquality_secondEdgeBound P language selected first second scope
  let sourceRotation := contourRowsRotation (rightEqualityRawDartRows base)
  let source := rawEqualityContractionState base sourceRotation
  let target := input.spliceEqualityCode P language selected first second scope
  let printed := rightEqualityTwoNonloopPrintedRotation base blockStart hbinary
    (rawPermutationSystem base sourceRotation)
  have counts := input.incidence_counts P language
  have sourceMatches : RotationMatches base sourceRotation :=
    rightEqualityRawDartRows_rotationMatches base counts.1 counts.2
  have sourceZero : source.eulerMeasure = 0 := by
    change (rawEqualityContractionState base sourceRotation).eulerMeasure = 0
    rw [rotationMatches_unique base counts.1 counts.2 sourceRotation sourceMatches]
    exact rawEqualityContractionState_eulerMeasure_zero_of_isPlane base
      counts.1 counts.2 (input.code_is_plane P language)
  obtain ⟨edge₀, edge₁, pair₀, middle, far, pair₁,
    read₀, read₁, readMiddle, readFar, step₀, step₁⟩ :=
    input.selectedEquality_twoContractions P language selected first second
      distinct scope sourceRotation sourceMatches
  have firstEdge : edge₀ = rightEqualityFirstEdge base.edgeCount blockStart hbinary := Fin.ext read₀
  have secondEdge : edge₁ = rightEqualitySecondEdge base.edgeCount blockStart hbinary := Fin.ext read₁
  subst edge₀
  subst edge₁
  have actualMiddle : middle = rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary :=
    Subtype.ext readMiddle
  have actualFar : far = rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary :=
    Subtype.ext readFar
  subst middle
  subst far
  let firstDart := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let middle := rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary
  let far := rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary
  let terminal :=
    (source.contractNonloopEdgeState (firstDart, false) (firstDart, true) pair₀).contractNonloopEdgeState
      middle far pair₁
  have terminalZero : terminal.eulerMeasure = 0 := by
    have conserved := (FiniteContractionState.eulerMeasure_eq_of_contractsTo step₀).trans
      (FiniteContractionState.eulerMeasure_eq_of_contractsTo step₁)
    exact conserved.symm.trans sourceZero
  have physical : (rawPermutationSystem target printed).Isomorphism terminal.system :=
    rightEqualityTwoNonloopPrintedRotationIso base blockStart hbinary sourceRotation target.left target.right
  have sameEdgeCount : target.edgeCount = terminal.edgeCount := by
    change base.edgeCount - 2 = base.edgeCount - 1 - 1
    omega
  have targetZero : (rawEqualityContractionState target printed).eulerMeasure = 0 :=
    (eulerMeasure_eq_of_state_isomorphism (first := rawEqualityContractionState target printed)
      (second := terminal) physical sameEdgeCount).trans terminalZero
  have planar : (toMapCode target printed).IsPlanar :=
    (rawEqualityContractionState_eulerMeasure_zero_iff_mapPlanar target printed).mp targetZero
  exact (isPlane_iff_exists_mapIsPlanar_of_incidence target
    (input.spliceEqualityCode_leftIncidence P language selected first second distinct scope)
    (input.spliceEqualityCode_rightIncidence P language selected first second scope)).mpr
    ⟨printed, hrot, planar⟩

/-- Splicing the literal two distinct-variable incidence rows preserves
the plane certificate of the complete raw code. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode_isPlane
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (distinct : first ≠ second)
    (scope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    (input.spliceEqualityCode P language selected first second scope).IsPlane := by
  let base := input.val.2
  let blockStart := input.val.1.scopePrefixCount selected
  let hbinary := input.selectedEquality_secondEdgeBound P language selected first second scope
  let chosen : Fin base.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  let firstRow : Fin base.left.length :=
    ⟨first.val, by rw [(input.rowCounts P language).1]; exact first.isLt⟩
  let secondRow : Fin base.left.length :=
    ⟨second.val, by rw [(input.rowCounts P language).1]; exact second.isLt⟩
  have rowsDistinct : firstRow ≠ secondRow := by
    intro same
    exact distinct (Fin.ext (congrArg (fun row : Fin base.left.length => row.val) same))
  have rightWord : (sidePorts base.right).map Fin.val = List.range base.edgeCount := by
    simpa [sidePorts, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def] using
      input.source_right_port_word P language
  have chosenWord : (base.right.get chosen).ports.map Fin.val = [blockStart, blockStart + 1] :=
    input.selected_equality_right_ports P language selected first second scope
  have firstPort : rightEqualityFirstEdge base.edgeCount blockStart hbinary ∈
      (base.left.get firstRow).ports := by
    obtain ⟨edge, index, member⟩ := input.selected_equality_first_left_edge P language selected first second scope
    have edgeEq : edge = rightEqualityFirstEdge base.edgeCount blockStart hbinary := Fin.ext index
    exact edgeEq ▸ member
  have secondPort : rightEqualitySecondEdge base.edgeCount blockStart hbinary ∈
      (base.left.get secondRow).ports := by
    obtain ⟨edge, index, member⟩ := input.selected_equality_second_left_edge P language selected first second scope
    have edgeEq : edge = rightEqualitySecondEdge base.edgeCount blockStart hbinary := Fin.ext index
    exact edgeEq ▸ member
  exact spliceEqualityCode_isPlane_of_matches P language input selected first second distinct scope
    (rightEqualityTwoNonloopPrintedRotation_matches base blockStart hbinary chosen firstRow secondRow
      rowsDistinct (input.incidence_counts P language).1 (input.incidence_counts P language).2
      rightWord chosenWord firstPort secondPort)

end SymPlGH.Bridge
