module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfPrintedPlane
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfLoopTrace

/-!
# Literal self-variable EQ₂ erasure preserves the plane certificate
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Problem
open SymPlGH.Problem.CSP


/-- The self-erase code of a planar source is plane. -/
theorem FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode_isPlane
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val]) :
    (input.selfEraseEqualityCode P language selected vertex hscope).IsPlane := by
  let raw := input.val.2
  let blockStart := input.val.1.scopePrefixCount selected
  let hbinary := input.selectedEquality_secondEdgeBound
    P language selected vertex vertex hscope
  let chosen : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  let variableRow : Fin raw.left.length :=
    ⟨vertex.val, by rw [(input.rowCounts P language).1]; exact vertex.isLt⟩
  let rotation := canonicalRotation raw
    (input.incidence_counts P language).1
    (input.incidence_counts P language).2
  have hrotation : RotationMatches raw rotation :=
    canonicalRotation_matches raw
      (input.incidence_counts P language).1
      (input.incidence_counts P language).2
  have hword : (sidePorts raw.right).map Fin.val =
      List.range raw.edgeCount := by
    simpa [sidePorts, List.flatMap_def, List.map_flatten,
      List.map_map, Function.comp_def] using
      input.source_right_port_word P language
  have hselected : (raw.right.get chosen).ports.map Fin.val =
      [blockStart, blockStart + 1] :=
    input.selected_equality_right_ports P language
      selected vertex vertex hscope
  have hfirst :
      rightEqualityFirstEdge raw.edgeCount blockStart hbinary ∈
        (raw.left.get variableRow).ports := by
    obtain ⟨edge, he, hmem⟩ :=
      input.selected_equality_first_left_edge P language
        selected vertex vertex hscope
    have heq : edge =
        rightEqualityFirstEdge raw.edgeCount blockStart hbinary :=
      Fin.ext he
    simpa only [← heq] using hmem
  have hsecond :
      rightEqualitySecondEdge raw.edgeCount blockStart hbinary ∈
        (raw.left.get variableRow).ports := by
    obtain ⟨edge, he, hmem⟩ :=
      input.selected_equality_second_left_edge P language
        selected vertex vertex hscope
    have heq : edge =
        rightEqualitySecondEdge raw.edgeCount blockStart hbinary :=
      Fin.ext he
    simpa only [← heq] using hmem
  have hsourceZero : (rawPermutationSystem raw rotation).planarEulerMeasure =
      0 := by
    rw [← rawEqualityContractionState_eulerMeasure_eq_planarEulerMeasure]
    exact rawEqualityContractionState_eulerMeasure_zero_of_isPlane
      raw (input.incidence_counts P language).1
      (input.incidence_counts P language).2
      (input.code_is_plane P language)
  have hterminalZero :
      (((rawPermutationSystem raw rotation).contractNonloopEdge
        (rightEqualityFirstEdge raw.edgeCount blockStart hbinary, false)
        (rightEqualityFirstEdge raw.edgeCount blockStart hbinary, true)
        (by simp)).erasePairedEdge
        (rightEqualitySecondFalseSurvivor raw.edgeCount blockStart hbinary)
        (rightEqualitySecondTrueSurvivor raw.edgeCount blockStart hbinary)
        (by
          intro h
          have hv := congrArg (fun point : PairSurvivor
            (rightEqualityFirstEdge raw.edgeCount blockStart hbinary, false)
            (rightEqualityFirstEdge raw.edgeCount blockStart hbinary, true) =>
              point.val.2) h
          cases hv)).planarEulerMeasure = 0 := by
    obtain ⟨e₀, e₁, hd, far, middle, he₀, he₁,
      hfar, hmiddle, hsep, hloop⟩ :=
      input.selectedEquality_secondIsLoop P language selected vertex
        hscope rotation hrotation
    have heq₀ : e₀ = rightEqualityFirstEdge raw.edgeCount
        blockStart hbinary := Fin.ext he₀
    have heq₁ : e₁ = rightEqualitySecondEdge raw.edgeCount
        blockStart hbinary := Fin.ext he₁
    subst e₀
    subst e₁
    have hfarEq : far = rightEqualitySecondFalseSurvivor
        raw.edgeCount blockStart hbinary := by
      apply Subtype.ext
      exact hfar
    have hmiddleEq : middle = rightEqualitySecondTrueSurvivor
        raw.edgeCount blockStart hbinary := by
      apply Subtype.ext
      exact hmiddle
    subst far
    subst middle
    let system := rawPermutationSystem raw rotation
    let first := rightEqualityFirstEdge raw.edgeCount blockStart hbinary
    let far := rightEqualitySecondFalseSurvivor
      raw.edgeCount blockStart hbinary
    let middle := rightEqualitySecondTrueSurvivor
      raw.edgeCount blockStart hbinary
    have hinvolutive : Function.Involutive system.right := by
      intro ⟨edge, bit⟩
      cases bit <;> rfl
    have hfixed : ∀ point, system.right point ≠ point := by
      intro ⟨edge, bit⟩
      cases bit <;> simp [system, rawPermutationSystem,
        flipPerm, flipDart]
    have hpair : system.right (first, false) = (first, true) := rfl
    have hpair₁ : (system.contractNonloopEdge
        (first, false) (first, true) hd).right far = middle := by
      apply Subtype.ext
      change (erasePair system.right (first, false) (first, true)
        hd far).val = middle.val
      rw [erasePair_paired_apply_val system.right
        (first, false) (first, true) hd hpair hinvolutive far]
      rfl
    have hfm : far ≠ middle := by
      intro h
      have hv := congrArg (fun point : PairSurvivor
        (first, false) (first, true) => point.val.2) h
      cases hv
    exact rightEquality_contractThenEraseLoop_planarEuler system
      (first, false) (first, true) hd hpair hinvolutive hfixed
        hsep far middle hfm hpair₁ hloop hsourceZero
  change (rightEqualityPhysicalSelfEraseCode raw blockStart hbinary
      chosen).IsPlane
  exact rightEqualityPhysicalSelfEraseCode_isPlane_of_terminalZero
    raw blockStart hbinary chosen variableRow
    (input.incidence_counts P language).1
    (input.incidence_counts P language).2
    hword hselected hfirst hsecond rotation hrotation hterminalZero

end SymPlGH.Bridge
