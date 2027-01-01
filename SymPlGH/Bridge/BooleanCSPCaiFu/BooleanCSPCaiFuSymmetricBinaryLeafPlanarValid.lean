module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafRotationAccepted
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceCriterion
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRawRoundtrip

/-!
# Certified planar target after one selected leaf pass

The source right-major edge order and dummy geometry labels survive
selected leaf surgery. A target language need only validate the new
numeric rows; the complete encoded planar incidence certificate is
then constructed from the literal output pair.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Source dummy geometry labels stay zero on both shores. -/
theorem caiFuBinarySelectedLeafCode_sourceZeroLabels
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel : ℕ) :
    (∀ row ∈ (caiFuMixedSelectedLeafCode input.val.1 input.val.2
      selectedLabel).left, row.label = 0) ∧
    (∀ row ∈ (caiFuMixedSelectedLeafCode input.val.1 input.val.2
      selectedLabel).right, row.label = 0) := by
  constructor
  · intro row hmem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hmem
    exact input.leftLabels_zero P language old hold
  · intro row hmem
    rcases List.mem_append.mp hmem with hold | hleaf
    · obtain ⟨old, holdOld, rfl⟩ := List.mem_map.mp hold
      exact input.rightLabels_zero P language old holdOld
    · obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hleaf
      rfl

/-- The selected physical output has complete incidence and the
right-major numbering required by the generic encoded criterion. -/
theorem caiFuBinarySelectedLeafCode_sourceIncidence
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selectedLabel : ℕ) :
    let target := caiFuMixedSelectedLeafCode input.val.1 input.val.2
      selectedLabel
    (∀ edge : Fin target.edgeCount,
      (sidePorts target.left).count edge = 1) ∧
    (∀ edge : Fin target.edgeCount,
      (sidePorts target.right).count edge = 1) ∧
    (sidePorts target.right).map Fin.val =
      List.range target.edgeCount := by
  dsimp only
  have hmajor : (sidePorts input.val.2.right).map Fin.val =
      List.range input.val.2.edgeCount := by
    calc
      (sidePorts input.val.2.right).map Fin.val =
          (input.val.2.right.map
            (fun row => row.ports.map Fin.val)).flatten := by
          simp [sidePorts, List.flatMap_def,
            List.map_flatten, List.map_map, Function.comp_def]
      _ = List.range input.val.2.edgeCount :=
        input.source_right_port_word P language
  exact ⟨caiFuMixedSelectedLeafCode_leftIncidence
      input.val.1 input.val.2 selectedLabel
        (input.incidence_counts P language).1,
    caiFuMixedSelectedLeafCode_rightIncidence
      input.val.1 input.val.2 selectedLabel hmajor,
    caiFuMixedSelectedLeafCode_rightMajor
      input.val.1 input.val.2 selectedLabel hmajor⟩

/-- One selected unary-leaf step returns a valid, rotation-encoded
planar source at every target language validating its numeric rows. -/
theorem caiFuBinarySelectedLeafCode_valid_of_wellFormed
    (P : Presentation 2)
    (sourceLanguage targetLanguage : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P sourceLanguage)
    (selectedLabel newLabel : ℕ)
    (hwell : (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
      input.val.1).WellFormed targetLanguage.toIndexedArityFamily) :
    RawPlanarIncidenceValid P targetLanguage
      (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
          input.val.1,
        caiFuMixedSelectedLeafCode input.val.1 input.val.2
          selectedLabel) := by
  let target := caiFuMixedSelectedLeafCode input.val.1 input.val.2
    selectedLabel
  have hinc := caiFuBinarySelectedLeafCode_sourceIncidence
    P sourceLanguage input selectedLabel
  have hzero := caiFuBinarySelectedLeafCode_sourceZeroLabels
    P sourceLanguage input selectedLabel
  exact rawPlanarIncidenceValid_of_rightMajor P targetLanguage
    (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
      input.val.1)
    hwell target hinc.1 hinc.2.1 hzero.1 hzero.2
    hinc.2.2
    (caiFuBinarySelectedLeafCode_rightPortLengths
      P sourceLanguage input selectedLabel newLabel)
    (caiFuBinarySelectedLeafCode_rotationAccepted
      P sourceLanguage input selectedLabel newLabel)
    (caiFuBinarySelectedLeafCode_sourcePlane
      P sourceLanguage input selectedLabel)

end SymPlGH.Bridge
