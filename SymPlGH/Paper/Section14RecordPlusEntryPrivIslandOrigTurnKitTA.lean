module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTreeTA
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnNodes
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKitPieces

/-!
# The agreement of the turn tuples of an island tree (Section 14.10; proof of Lemma 14.23)

The **agreement of the turn tuples of a tree of a detached tree and of its enlarged tree** (`islandTA`) is built by the
recursion on the tree (`treeTAG`): at every crossing node the turn slots at the crossing agree with those of the strip
table (`StripTurnsAgree`) and the agreement of the subtree holds on its slices (`islandStripTA`); at an equality tensor
the agreements of the further legs are accumulated (`accTA`) on the slices of the forest; a listed readout imposes
nothing. The accumulated agreement depends on the equality tensor of three legs only through its number of turn slots
(`accTA_dup_congr`). Pieces of the crossing node at the kit: the crossing of the colour letter from the left of one port
has the slot `tb + k` of its cup as origin at the letter `k` (`outFlowL_crossRight_turn`), and a local tensor whose legs
are identities has no turn slot (`nTurns_wrapOcc_idLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Agreement

variable {Q : PlusData} (Cat : PlusCatalogue Q) (X X' : CompressedExpansion Q.R.signature) (wsC ws ws₂ : WordProgram)
  (letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (s : Bool) (I : IslandPorts Q.R.signature) (word : ℕ → Word) {d : ℕ}

/-- **The agreement at a crossing node** (the catalogue read at the program `wsC`, the turn slots at the word
program `ws`) on the string of the node `p` (the port `(p, b)` of the flattened node) at
the written words from `kk` on, around the subtree `cj` and the enlarged subtree `e` with the agreement `TA`: the turn
slots at the crossing agree with those of the strip table, and `TA` holds on the slices of the subtrees. -/
def islandStripTA (p : ℕ) (b : Bool) (kk : ℕ) (cj e : CExpr Q.R.signature)
    (TA : List (Fin d) → List (Fin d) → Prop) (t t' : List (Fin d)) : Prop :=
  StripTurnsAgree X ws letterCup ws₂ (Cat.colourPort wsC s false) (Cat.flatAddr wsC p, b) (Cat.flatAddr wsC p, !b)
      (Cat.crossRight wsC s false [(Cat.flatAddr wsC p, b)])
      (I.labSl (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b))) I.leg (I.wp (kk + 2)) (I.wp kk) e
      (portWordAt ws₂ I.leg).length t t' ∧
    TA ((t.drop (nTurns X ws letterCup (.tensor (.identity (Cat.colourPort wsC s false)) (.cup (Cat.flatAddr wsC p, b))) +
          nTurns X ws letterCup (Cat.crossRight wsC s false [(Cat.flatAddr wsC p, b)]))).take (nTurns X ws letterCup cj))
      ((t'.drop (nTurns X' ws₂ letterCup'
          (.table (I.labSl (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b))) I.leg (I.wp (kk + 2))))).take
        (nTurns X' ws₂ letterCup' e))

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature) (i : ℕ) (lab : ℕ → ℕ) (Zw : ℕ → Word)

/-- **The agreement of the turn tuples of a tree of a detached tree and of its enlarged tree**, at the counter `j` and
the written words from `kk` on: the agreement at every crossing node (`islandStripTA`), accumulated over the forests of
the equality tensors (`accTA`, the equality tensor of three legs having no turn slot), around the listed readouts. -/
def islandTA (t : RTree) (j kk : ℕ) : List (Fin d) → List (Fin d) → Prop :=
  treeTAG Cat wsC leg i s I word lab Zw (islandStripTA Cat X X' wsC ws ws₂ letterCup letterCup' s I word)
    (fun F₁ e₁ TA₁ L => accTA X ws letterCup X' ws₂ letterCup' (.identity (0, false))
      (.table I.labDp I.leg I.leg2) L F₁ e₁ TA₁) t j kk

end Agreement

section Congr

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {d : ℕ}
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (X' : CompressedExpansion R₀.signature) (ws' : WordProgram)
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])

/-- **The accumulated agreement depends on the equality tensor of three legs only through its turn slots.** -/
theorem accTA_dup_congr (dupC dupC₀ dp : CExpr R₀.signature)
    (hD : nTurns X ws letterCup dupC = nTurns X ws letterCup dupC₀) :
    ∀ (Ls : List (CExpr R₀.signature × CExpr R₀.signature × (List (Fin d) → List (Fin d) → Prop)))
      (F F₀ e : CExpr R₀.signature) (A : List (Fin d) → List (Fin d) → Prop),
      nTurns X ws letterCup F = nTurns X ws letterCup F₀ →
      accTA X ws letterCup X' ws' letterCup' dupC dp Ls F e A = accTA X ws letterCup X' ws' letterCup' dupC₀ dp Ls F₀ e A
  | [], _, _, _, _, _ => rfl
  | p :: rest, F, F₀, e, A, hF => by
      simp only [accTA]
      rw [hF, hD]
      exact accTA_dup_congr dupC dupC₀ dp hD rest _ _ _ _ (by
        simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor, hD, hF])

end Congr

section Pieces

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {ws₁ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}

/-- **The crossing of a colour letter from the left of one port has the slot `tb + k` of its cup as origin at the
letter `k` of the port**, unframed. -/
theorem outFlowL_crossRight_turn (hactOne : ∀ t, act t 1 = 1) (s c : Bool) (p : ℕ × Bool) (ρ : H) (vb tb : ℕ)
    (y : List (Fin d)) (k : ℕ) (hk : k < (portWordAt ws₁ p).length) :
    (outFlowL T code act inProgram outP X ws₁ letterCup tabOrig ρ (Cat.crossRight ws s c [p]) vb tb y).getD k
      FOrig.dflt = (.turn (tb + k), 1) := by
  simp only [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts]
  simp only [outFlowL, FOrig.getD_map_throughF]
  rw [FOrig.getD_appendO_left _ _ (by simpa using hk), FOrig.getD_map_move, FOrig.getD_map_plain_inp _ _ hk]
  simp only [FOrig.move]
  have lc : k < (outFlowL T code act inProgram outP X ws₁ letterCup tabOrig
      (permLift (outP (.identity (Cat.emptyAddr ws, false))) ρ) (Cat.crossPinv ws s c p) vb tb y).length := by
    by_contra hc
    have := outFlowL_crossPinv Cat ws (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP)
      (letterCup := letterCup) (tabOrig := tabOrig) hactOne s c p
      (permLift (outP (.identity (Cat.emptyAddr ws, false))) ρ) vb tb y k hk
    rw [List.getD_eq_default _ _ (by omega)] at this
    cases this
  rw [FOrig.through_inpF _ _ _ (.turn (tb + k), 1) (by
      rw [FOrig.getD_appendO_left _ _ (by rw [List.length_map]; exact lc), FOrig.getD_map_move,
        outFlowL_crossPinv Cat ws hactOne s c p _ vb tb y k hk]
      rfl)]
  rw [armMove_occFree T code act inProgram outP X ws₁ hactOne _ _ rfl]
  simp

theorem nTurns_readsAt_idLegs : ∀ (o : ℕ) (w : Word),
    nTurns X ws₁ letterCup (Cat.readsAt ws (Cat.idLegs ws) o w) = 0
  | _, [] => rfl
  | o, a :: rest => by
      simp only [PlusCatalogue.readsAt, SymPlGH.Evaluation.Odd.Record.nTurns_tensor, PlusCatalogue.idLegs,
        SymPlGH.Evaluation.Odd.Record.nTurns_identity, nTurns_readsAt_idLegs (o + 1) rest]

/-- **A local tensor whose legs are identities has no turn slot.** -/
theorem nTurns_wrapOcc_idLegs (k : Fin P.R.signature.coupons) (u v : Word) :
    nTurns X ws₁ letterCup (Cat.wrapOcc ws (Cat.idLegs ws) k u v) = 0 := by
  simp only [PlusCatalogue.wrapOcc, SymPlGH.Evaluation.Odd.Record.nTurns_comp, nTurns_readsAt_idLegs]
  simp [nTurns, wordCoords]

end Pieces

end SymPlGH.Paper.Section14Record
