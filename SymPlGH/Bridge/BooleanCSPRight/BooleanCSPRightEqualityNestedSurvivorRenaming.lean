module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityTaggedCutTransport

/-!
# Nested survivor and printed dart renumbering

The two physical contractions delete both flags of each selected
edge. Their nested survivor subtype and the printed two-position
edge shift are the same carrier. This file identifies the corresponding
partial renamings at every old dart.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source.Permutation

/-- The true-first physical terminal carrier still reads the old
edge ID and shore flag literally. -/
@[simp] theorem rightEqualityTerminalDartEquiv_trueFirst_oldVal
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (dart : Fin (edgeCount - 2) × Bool) :
    ((rightEqualityTerminalDartEquivTrueFirst
      edgeCount blockStart hbinary dart).val).val =
      (rightEqualityOldEdge edgeCount blockStart hbinary dart.1,
        dart.2) := rfl

/-- Deleting the two selected edges through the nested physical
carrier equals the literal printed survivor port map, for either
shore and both selected positions. -/
theorem rightEquality_nestedSurvivorOption_eq_printed
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (old : Fin edgeCount × Bool) :
    let first := rightEqualityFirstEdge edgeCount blockStart hbinary
    let middle :=
      rightEqualitySecondTrueSurvivor edgeCount blockStart hbinary
    let far :=
      rightEqualitySecondFalseSurvivor edgeCount blockStart hbinary
    (rightEqualityContourSurvivorOption
      (first, false) (first, true) old).bind
        (rightEqualityContourSurvivorOption middle far) =
      (rightEqualitySurvivingPort edgeCount blockStart hbinary old.1).map
        (fun edge =>
          rightEqualityTerminalDartEquivTrueFirst
            edgeCount blockStart hbinary (edge, old.2)) := by
  dsimp only
  rcases old with ⟨edge, side⟩
  by_cases hfirst : edge.val = blockStart
  · have he : edge =
        rightEqualityFirstEdge edgeCount blockStart hbinary :=
      Fin.ext hfirst
    subst edge
    cases side <;>
      simp [rightEqualityContourSurvivorOption,
        rightEqualitySurvivingPort,
        rightEqualityFirstEdge]
  by_cases hsecond : edge.val = blockStart + 1
  · have he : edge =
        rightEqualitySecondEdge edgeCount blockStart hbinary :=
      Fin.ext hsecond
    subst edge
    cases side <;>
      simp [rightEqualityContourSurvivorOption,
        rightEqualitySurvivingPort,
        rightEqualitySecondFalseSurvivor,
        rightEqualitySecondTrueSurvivor,
        rightEqualityFirstEdge, rightEqualitySecondEdge]
  have hkeep : edge.val ≠ blockStart ∧
      edge.val ≠ blockStart + 1 := ⟨hfirst, hsecond⟩
  have hnew :
      rightEqualitySurvivingPort edgeCount blockStart hbinary edge =
        some (rightEqualityNewEdge edgeCount blockStart hbinary
          ⟨edge, hkeep⟩) :=
    rightEqualitySurvivingPort_of_survivor
      edgeCount blockStart hbinary ⟨edge, hkeep⟩
  have hsurvFirst :
      (edge, side) ≠
        (rightEqualityFirstEdge edgeCount blockStart hbinary, false) ∧
      (edge, side) ≠
        (rightEqualityFirstEdge edgeCount blockStart hbinary, true) := by
    constructor <;> intro h <;> exact hfirst
      (congrArg (fun pair : Fin edgeCount × Bool => pair.1.val) h)
  let x : PairSurvivor
      (rightEqualityFirstEdge edgeCount blockStart hbinary, false)
      (rightEqualityFirstEdge edgeCount blockStart hbinary, true) :=
    ⟨(edge, side), hsurvFirst⟩
  have hsurvSecond :
      x ≠ rightEqualitySecondTrueSurvivor
        edgeCount blockStart hbinary ∧
      x ≠ rightEqualitySecondFalseSurvivor
        edgeCount blockStart hbinary := by
    constructor <;> intro h <;> exact hsecond
      (congrArg (fun point :
        PairSurvivor
          (rightEqualityFirstEdge edgeCount blockStart hbinary, false)
          (rightEqualityFirstEdge edgeCount blockStart hbinary, true) =>
          point.val.1.val) h)
  change (rightEqualityContourSurvivorOption
    (rightEqualityFirstEdge edgeCount blockStart hbinary, false)
    (rightEqualityFirstEdge edgeCount blockStart hbinary, true)
    (edge, side)).bind
      (rightEqualityContourSurvivorOption
        (rightEqualitySecondTrueSurvivor edgeCount blockStart hbinary)
        (rightEqualitySecondFalseSurvivor edgeCount blockStart hbinary)) =
    (rightEqualitySurvivingPort edgeCount blockStart hbinary edge).map
      (fun name =>
        rightEqualityTerminalDartEquivTrueFirst
          edgeCount blockStart hbinary (name, side))
  rw [hnew]
  simp only [Option.map_some]
  unfold rightEqualityContourSurvivorOption
  simp only [dite_eq_left hsurvFirst]
  change (if h : x ≠
      rightEqualitySecondTrueSurvivor edgeCount blockStart hbinary ∧
      x ≠ rightEqualitySecondFalseSurvivor edgeCount blockStart hbinary
    then some (⟨x, h⟩ :
      PairSurvivor
        (rightEqualitySecondTrueSurvivor edgeCount blockStart hbinary)
        (rightEqualitySecondFalseSurvivor edgeCount blockStart hbinary))
    else none) = some _
  rw [dite_eq_left hsurvSecond]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  have hval := rightEqualityTerminalDartEquiv_trueFirst_oldVal
    edgeCount blockStart hbinary
      (rightEqualityNewEdge edgeCount blockStart hbinary
        ⟨edge, hkeep⟩, side)
  change (edge, side) =
    (rightEqualityOldEdge edgeCount blockStart hbinary
      (rightEqualityNewEdge edgeCount blockStart hbinary
        ⟨edge, hkeep⟩), side)
  apply Prod.ext
  · exact (congrArg Subtype.val
      ((rightEqualitySurvivorEdgeEquiv edgeCount blockStart
        hbinary).apply_symm_apply ⟨edge, hkeep⟩)).symm
  · rfl

private theorem rightEquality_filterMap_filterMap
    {X Y Z : Type} (word : List X)
    (first : X → Option Y) (second : Y → Option Z) :
    (word.filterMap first).filterMap second =
      word.filterMap (fun item => (first item).bind second) := by
  induction word with
  | nil => rfl
  | cons item rest ih =>
      cases h : first item with
      | none => simpa [List.filterMap_cons, h] using ih
      | some value => simp [List.filterMap_cons, h, ih]

private theorem rightEquality_filterMap_optionMap
    {X Y Z : Type} (word : List X)
    (rename : X → Option Y) (map : Y → Z) :
    word.filterMap (fun item => (rename item).map map) =
      (word.filterMap rename).map map := by
  induction word with
  | nil => rfl
  | cons item rest ih =>
      cases h : rename item with
      | none => simpa [List.filterMap_cons, h] using ih
      | some value => simp [h, ih]

/-- The two nested physical survivor filters on an entire ordered
word are the printed two-edge-deletion filter, followed by the exact
terminal carrier equivalence. The equality preserves list order. -/
theorem rightEquality_nestedSurvivorWord_eq_printed
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (word : List (Fin edgeCount × Bool)) :
    let first := rightEqualityFirstEdge edgeCount blockStart hbinary
    let middle := rightEqualitySecondTrueSurvivor
      edgeCount blockStart hbinary
    let far := rightEqualitySecondFalseSurvivor
      edgeCount blockStart hbinary
    (word.filterMap
      (rightEqualityContourSurvivorOption
        (first, false) (first, true))).filterMap
          (rightEqualityContourSurvivorOption middle far) =
      ((word.filterMap fun old =>
        (rightEqualitySurvivingPort edgeCount blockStart
          hbinary old.1).map (fun edge => (edge, old.2))).map
          (rightEqualityTerminalDartEquivTrueFirst
            edgeCount blockStart hbinary)) := by
  dsimp only
  rw [rightEquality_filterMap_filterMap,
    ← rightEquality_filterMap_optionMap]
  apply List.filterMap_congr rfl
  intro old _
  simpa only [Option.map_map, Function.comp_def] using
    rightEquality_nestedSurvivorOption_eq_printed
      edgeCount blockStart hbinary old

end SymPlGH.Bridge
