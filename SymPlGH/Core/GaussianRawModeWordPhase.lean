module

public import SymPlGH.Core.GaussianModeWireBlockPhase
public import SymPlGH.Core.KoszulMaskSign
public import SymPlGH.Core.GaussianRegularChartLaws
public import SymPlGH.Core.GaussianLocalModeInterleaving
public import SymPlGH.Bridge.Challenge.ChallengeVertex
public import SymPlGH.Core.PortOrder

/-!
The odd-inversion phase of raw mode words: edge mode letters map to darts, and the wire-mode words
of the shores map letterwise to the dart words, so their odd phases agree with the paired-rank
phase.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement
open SymPlGH.Statement.OddInversions
open scoped Classical

/-- The dart of an edge mode letter: its edge and its shore. -/
def edgeModeLetterDart {e : ℕ} (letter : EdgeModeLetter e) :
    Fin e × Bool :=
  (letter.1, letter.2.2)

/-- The odd phase of a mode word is the same for the public and the paired rank. -/
theorem listOddPhase_edgeModePublicRank_eq_pairedRank_map
    (code : RawCode)
    (letters : List (EdgeModeLetter code.edgeCount)) :
    listOddPhase (fun _ : EdgeModeLetter code.edgeCount => true)
        edgeModePublicRank letters =
      listOddPhase (fun _ : Dart code => true)
        (Statement.pairedRank (code := code))
        (letters.map edgeModeLetterDart) := by
  unfold listOddPhase
  let E : Fin (letters.map edgeModeLetterDart).length ≃
      Fin letters.length :=
    finCongr (List.length_map edgeModeLetterDart)
  symm
  apply Fintype.sum_equiv E
  intro i
  apply Fintype.sum_equiv E
  intro j
  simp [E, edgeModePublicRank, publicPairedEdgeRank,
    Statement.pairedRank, edgeModeLetterDart,
    Fin.cast]

/-- The darts of a wire mode block are `width edge` copies of `(edge, right)`. -/
theorem wireModeBlock_map_dart
    {e : ℕ} (width : Fin e → ℕ)
    (edge : Fin e) (right : Bool) :
    (wireModeBlock width edge right).map edgeModeLetterDart =
      List.replicate (width edge) (edge, right) := by
  rw [wireModeBlock, List.map_ofFn]
  change List.ofFn (fun _ : Fin (width edge) =>
      (edge, right)) = _
  exact List.ofFn_const _ _

/-- The darts of the shore wire mode word are the darts `(edge, right)` of the listed edges, each
    repeated `width edge` times. -/
theorem shoreWireModeWord_map_dart
    {e : ℕ} (width : Fin e → ℕ)
    (right : Bool) (edges : List (Fin e)) :
    (shoreWireModeWord width right edges).map
        edgeModeLetterDart =
      expandModeLetters (fun dart : Fin e × Bool => width dart.1)
        (edges.map fun edge => (edge, right)) := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
      change (wireModeBlock width edge right ++
          shoreWireModeWord width right rest).map
          edgeModeLetterDart =
        List.replicate (width edge) (edge, right) ++
          expandModeLetters
            (fun dart : Fin e × Bool => width dart.1)
            (rest.map fun other => (other, right))
      rw [List.map_append, wireModeBlock_map_dart, ih]

/-- Expanding a concatenation is concatenating the expansions. -/
theorem expandModeLetters_append_local
    {α : Type} (count : α → ℕ) (first second : List α) :
    expandModeLetters count (first ++ second) =
      expandModeLetters count first ++
        expandModeLetters count second := by
  induction first with
  | nil => rfl
  | cons head tail ih =>
      simp [expandModeLetters, ih, List.append_assoc]

/-- The darts of the left wire mode word followed by the right wire mode word are the ordered darts
    of `code`, each dart repeated `width` of its edge times. -/
theorem wireModeWords_map_dart
    (code : RawCode) (width : Fin code.edgeCount → ℕ) :
    (leftWireModeWord width (sidePorts code.left) ++
      rightWireModeWord width (sidePorts code.right)).map
        edgeModeLetterDart =
      expandModeLetters (fun dart : Dart code => width dart.1)
        (orderedDarts code) := by
  rw [List.map_append]
  change (shoreWireModeWord width false (sidePorts code.left)).map
      edgeModeLetterDart ++
    (shoreWireModeWord width true (sidePorts code.right)).map
      edgeModeLetterDart = _
  rw [shoreWireModeWord_map_dart,
    shoreWireModeWord_map_dart]
  rw [Statement.orderedDarts, expandModeLetters_append_local]

end SymPlGH.Core.Gaussian
