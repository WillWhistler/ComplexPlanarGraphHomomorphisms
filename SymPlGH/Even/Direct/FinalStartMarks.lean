module

public import SymPlGH.Even.Direct.CarriedCover
public import SymPlGH.Even.Direct.Replay.ReplayReadingAt

/-!
# The starts of the compiled state read by the reading of the starts

Lemma 14.34 (every strand of the expansion of Lemma 14.23 has a chosen start, at an end or at a cut of a circle, with a
variable x_τ; of several starts of a strand one is chosen), Lemma 14.37.

When no start of a state lies at a turn slot, the premise that a reading reads the starts asks only about the
variables, so it holds at every expression, word program and turn tuple once it holds at one
(`startPrem_of_turnsNil`). When the starts carry distinct labels, the reading of the starts reads every start at its
slot, at every tuple of variables (`startPrem_startsReading_nodup`). The compiled state carries the labels of the starts
of its nodes (`nodup_marksLabels_finalM`), and its starts lie in its expression when those of its nodes are reader
variables of theirs and none is at a turn slot (`marksOK_finalM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Prem

variable (X : CompressedExpansion R.signature)

/-- **Starts at the variables only are read alike at every expression and turn tuple**: with no start at a turn slot,
the premise asks only that the reading read every variable start at its slot. -/
theorem startPrem_of_turnsNil {ws ws' : WordProgram}
    {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
    {letterCup' : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
    {d : ℕ} {D : DecoReading R} {mk : StartMarks} (h2 : mk.2 = []) {c c' : CExpr R.signature}
    {y t t' : List (Fin d)} (h : StartPrem X ws' letterCup' D mk c' y t') : StartPrem X ws letterCup D mk c y t :=
  ⟨h.1, fun _ hs => absurd (h2 ▸ hs) List.not_mem_nil⟩

/-- **The reading of starts of distinct labels reads every start** (Lemma 14.34: one chosen start per strand), at every
tuple of variables, when no start lies at a turn slot. -/
theorem startPrem_startsReading_nodup (ws ws' : WordProgram)
    (letterCup letterCup' : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R.readerCount a) {mk : StartMarks} (h2 : mk.2 = []) (hnd : (marksLabels mk).Nodup)
    (c c' : CExpr R.signature) {d : ℕ} (y t t' : List (Fin d)) (decoVal : ℕ → R.Perms) :
    StartPrem X ws letterCup (startsReading X ws' letterCup' hpos mk c' y t' decoVal) mk c y t :=
  startPrem_of_turnsNil X h2 (startPrem_startsReading X ws' letterCup' hpos mk c' y t' decoVal
    (marksCoherent_of_nodup X ws' letterCup' mk c' y t' hnd))

end Prem

section Final

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks)

/-- The labels of the starts of the instrumented nodes are those of the starts of their vertices, in order. -/
theorem allLabels_nodesFromM (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex),
    allLabels (nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p base vs) =
      vs.flatMap fun v => marksLabels (nodeMarks p v)
  | _, [] => by simp [nodesFromM, nodesFrom, allLabels]
  | base, v :: vs => by
      have ih := allLabels_nodesFromM p (base + ((nodePorts p v).map List.length).sum) vs
      simp only [nodesFromM, allLabels] at ih ⊢
      simp only [nodesFrom, List.zipWith_cons_cons, List.flatMap_cons, ih]

/-- **The compiled state carries distinct labels at its starts** when the starts of the vertices do, all together
(Lemma 14.34: the elimination keeps the labels of the starts). -/
theorem nodup_marksLabels_finalM (p : MacroState)
    (hnd : (p.1.2.2.flatMap fun v => marksLabels (nodeMarks p v)).Nodup) :
    (marksLabels
      (finalM X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).2).Nodup := by
  refine ((labels_closeNodesM _ _).trans (labels_eliminateM (segsOf p) (entOf p) _ (addrOf p) _ _)).nodup_iff.mpr ?_
  rw [stateNodesM, allLabels_nodesFromM]
  exact hnd

end Final

end SymPlGH.Record.Direct
