module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLetterFit
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTurns
public import SymPlGH.Even.Direct.TD.TDPiecesRun
public import SymPlGH.Even.Direct.TD.TDRouteLifts
public import SymPlGH.Even.Direct.Cut.CutWordNodes

/-!
# The values of the elimination at the lifts of the turn coordinates

Lemma 14.37, with Lemmas 13.25 and 14.37.

The letters of a value and its references do not depend on its members. So when the oracle values of an instrumented
state carry the letters read by its word nodes, the values with their members read in any group carry them at the
expression with its ports moved to a second program carrying the same words (`lettersAt_valueW_moved`). When moreover
the values at the table nodes have references of at most one letter (`TabOK`), every value follows the lifts of the turn
coordinates of its word node (`selLiftsFollow_valueW`): a table by its references of one letter, a read cup or cap by
the one run of its read word, an identity reading nothing; and so at the expression with its ports moved
(`selLiftsFollow_valueW_moved`). At the route the values of the instrumented elimination of the decorated replay carry
the letters read by the word nodes of the expression of an entry (`routeLettersAt_valueW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The letters and the lifts of the values -/

section Values

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {X : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {P : DecoProgram} {f : ℕ × Bool → ℕ × Bool}

/-- **A term follows the lifts of its letters exactly when it does with its members mapped.** -/
theorem selLiftsFollow_map {G G' : Type} (lo : Letter → Fin R₀.letters) (g : G → G') :
    ∀ (σ : DecoSel R₀ G) (ls : List H), SelLiftsFollow T lo P (σ.map g) ls ↔ SelLiftsFollow T lo P σ ls
  | .lit _, _ => Iff.rfl
  | .ref _ _ _, _ => Iff.rfl
  | .cat x y, ls => by
      simp only [DecoSel.map, SelLiftsFollow, decoSelLetters_map P g x]
      rw [selLiftsFollow_map lo g x ls, selLiftsFollow_map lo g y]
  | .dupRef _ _ _ _, _ => Iff.rfl

/-- **The references of a value with at most one letter have at most one letter as a term**, its members mapped. -/
theorem refsOneLetter_map_of_oneLetterRefs {G G' : Type} (g : G → G') :
    ∀ σ : DecoSel R₀ G, OneLetterRefs P σ → RefsOneLetter P (σ.map g)
  | .lit _, _ => trivial
  | .ref _ _ _, h => h
  | .cat x y, h => ⟨refsOneLetter_map_of_oneLetterRefs g x h.1, refsOneLetter_map_of_oneLetterRefs g y h.2⟩
  | .dupRef _ _ _ _, _ => trivial

/-- **No word node is a strip entry when no label is a strip label.** -/
theorem not_stripAt_false : ∀ (c : CExpr R₀.signature) (off l : ℕ) (s t : ℕ × Bool),
    ¬ StripAt (fun _ => false) c off l s t
  | .table _ _ _, _, _, _, _, h => absurd h.2.2.2.2 (by simp)
  | .comp g h, off, l, s, t, hc => hc.elim (not_stripAt_false g off l s t) fun h' =>
      not_stripAt_false h _ l s t h'.2
  | .tensor g h, off, l, s, t, hc => hc.elim (not_stripAt_false g off l s t) fun h' =>
      not_stripAt_false h _ l s t h'.2
  | .identity _, _, _, _, _, h => h
  | .cup _, _, _, _, _, h => h
  | .cap _, _, _, _, _, h => h
  | .occ _, _, _, _, _, h => h
  | .read _, _, _, _, _, h => h
  | .select _, _, _, _, _, h => h

/-- **A word node of an expression at a key is the word node in the order of the word nodes at that key.** -/
theorem getD_wordNodesC_of_wordNodeAt : ∀ (c : CExpr R₀.signature) (off : ℕ) (J : CExpr R₀.signature),
    CutGraph.WordNodeAt c off J → off < nWord c ∧ (wordNodesC c).getD off (.identity (0, false)) = J
  | .table _ _ _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; simp [nWord, wordNodesC]
  | .identity _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; simp [nWord, wordNodesC]
  | .cup _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; simp [nWord, wordNodesC]
  | .cap _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; simp [nWord, wordNodesC]
  | .occ _, _, _, h => h.elim
  | .read _, _, _, h => h.elim
  | .select _, _, _, h => h.elim
  | .comp g h, off, J, hc => by
      rcases hc with hc | ⟨hle, hc⟩
      · obtain ⟨hlt, he⟩ := getD_wordNodesC_of_wordNodeAt g off J hc
        refine ⟨by simp only [nWord]; omega, ?_⟩
        rw [wordNodesC, List.getD_append _ _ _ _ (by rw [length_wordNodesC]; exact hlt), he]
      · obtain ⟨hlt, he⟩ := getD_wordNodesC_of_wordNodeAt h _ J hc
        rw [← nWord_eq_wordCount] at hle hlt he
        refine ⟨by simp only [nWord]; omega, ?_⟩
        rw [wordNodesC, List.getD_append_right _ _ _ _ (by rw [length_wordNodesC]; exact hle), length_wordNodesC, he]
  | .tensor g h, off, J, hc => by
      rcases hc with hc | ⟨hle, hc⟩
      · obtain ⟨hlt, he⟩ := getD_wordNodesC_of_wordNodeAt g off J hc
        refine ⟨by simp only [nWord]; omega, ?_⟩
        rw [wordNodesC, List.getD_append _ _ _ _ (by rw [length_wordNodesC]; exact hlt), he]
      · obtain ⟨hlt, he⟩ := getD_wordNodesC_of_wordNodeAt h _ J hc
        rw [← nWord_eq_wordCount] at hle hlt he
        refine ⟨by simp only [nWord]; omega, ?_⟩
        rw [wordNodesC, List.getD_append_right _ _ _ _ (by rw [length_wordNodesC]; exact hle), length_wordNodesC, he]

/-- **A condition at the word nodes of an expression in their order holds at every word node**, each word node at its
offset (`CutGraph.wordNodesFit_of_wordNodeAt`). -/
theorem wordNodesFit_of_wordNodesC (Q : CExpr R₀.signature → ℕ → Prop) (c : CExpr R₀.signature) (ρ : H) (off : ℕ)
    (h : ∀ k < nWord c, Q ((wordNodesC c).getD k (.identity (0, false))) (off + k)) :
    WordNodesFit T X ws (fun _ J o => Q J o) ρ c off :=
  CutGraph.wordNodesFit_of_wordNodeAt T X ws Q c ρ off fun k J hJ => by
    obtain ⟨hlt, he⟩ := getD_wordNodesC_of_wordNodeAt c k J hJ
    rw [← he]
    exact h k hlt

/-- **The values of a state at its table nodes have references of at most one letter at every word node** when they do
at its listed keys (`TabOK`), the members mapped. -/
theorem wordNodesFit_oneLetter_valueW {G : Type} (g : AccTerm → G) (W : NodeW R₀) (hW : TabOK P W) (ρ : H) :
    WordNodesFit T X ws (fun _ J o => ∀ l s t, J = .table l s t → false = false →
      RefsOneLetter P ((valueW W o).map g)) ρ W.1 0 := by
  refine wordNodesFit_of_wordNodesC T _ W.1 ρ 0 fun k _ l s t hJ _ => ?_
  rw [Nat.zero_add]
  unfold valueW
  rcases hk : W.2.2.1.lookup k with _ | σ
  · trivial
  · refine refsOneLetter_map_of_oneLetterRefs g σ (hW (k, σ) (lookup_mem hk) ?_)
    show IsTableC ((wordNodesC W.1).getD k (.identity (0, false)))
    rw [hJ]
    trivial

/-- **The values of a state carry the letters read by its word nodes at the expression with its ports moved** to ports
of a second program carrying the same words, their members mapped. -/
theorem lettersAt_valueW_moved {G : Type} (g : AccTerm → G) {W : NodeW R₀} (hW : LettersW X ws P W)
    (hc : W.1.PortsMoved ws ws' f) :
    LettersReadAt X ws' P (fun k => (valueW W k).map g) (W.1.mapAddr f) 0 :=
  lettersAt_mapAddr P _ W.1 0 hc (lettersAt_of_letters (fun k => decoSelLetters_map P g (valueW W k)) W.1 0 hW)

variable {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []} {rail : Letter → Bool}

/-- **Every value of a state follows the lifts of the turn coordinates of its word node** Lemma 13.25, its members
mapped: when its values carry the letters read by its word nodes and have references of at most one letter at its
tables, at an expression with an expansion, the cups and caps of the expansion being read cups and caps of letter cups
and caps reading no slot. -/
theorem selLiftsFollow_valueW (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    {G : Type} (g : AccTerm → G) {W : NodeW R₀} (hW : LettersW X ws P W) (htab : TabOK P W)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws W.1 = some (E, ps)) (ρ : H) :
    ∀ k < nWord W.1, SelLiftsFollow T X.letterOf P ((valueW W k).map g)
      ((slotLiftsC T X ws (turnCoords X letterCup ws) (EvenProg.outPC T X ws) ρ W.1).getD k []) := by
  set Tm : List (ℕ × DecoSel R₀ ℕ) := W.2.2.1.map fun t => (t.1, t.2.map fun _ => (0 : ℕ)) with hTm
  have hval : ∀ k, (Tm.lookup k).getD (.lit []) = (valueW W k).map fun _ => (0 : ℕ) := by
    intro k
    rw [hTm, lookup_map_snd (fun σ : DecoSel R₀ AccTerm => σ.map fun _ => (0 : ℕ)) k]
    unfold valueW
    cases W.2.2.1.lookup k <;> rfl
  have hlet : WordNodesFit T X ws (fun _ J off => NodeLetterFit X ws (turnCoords X letterCup ws) Tm P J off) ρ W.1 0 :=
    wordNodesFit_of_lettersAt T hcupX hcup_r Tm W.1 ρ 0
      (lettersAt_of_letters (fun k => by rw [hval k, decoSelLetters_map]) W.1 0 hW)
  have hone := wordNodesFit_oneLetter_valueW T (X := X) (ws := ws) (fun _ => (0 : ℕ)) W htab ρ
  have hshape : WordNodesFit T X ws (fun _ J off => TableRefShape Tm P (fun _ => false) J off) ρ W.1 0 :=
    wordNodesFit_tableRefShape T X ws Tm P (fun _ => false) W.1 ρ
      (fun off l s t hs => absurd hs (not_stripAt_false W.1 off l s t))
      (WordNodesFit.mono (fun _ J o h l s t hJ hst => by rw [hval]; exact h l s t hJ hst) ρ W.1 0 hone)
  have hfol := routeLiftsFollow T X ws Tm P (fun _ => false) letterCup letterCap rail hcupX hcapX hcup_r hcapR
    (fun _ _ _ _ h => absurd h (by simp)) W.1 ρ 0 hE hlet hshape
  intro k hk
  have h := slotLifts_of_wordNodesFit (T := T) (X := X) (ws := ws) (wp := turnCoords X letterCup ws)
    (fun o ls => SelLiftsFollow T X.letterOf P ((Tm.lookup o).getD (.lit [])) ls) W.1 ρ 0 hfol k hk
  rw [Nat.zero_add, hval, selLiftsFollow_map] at h
  exact (selLiftsFollow_map T X.letterOf g _ _).mpr h

/-- **Every value of a state follows the lifts of the turn coordinates of its word node at the expression with its
ports moved** to ports of a second program carrying the same words Lemma 13.25, its members mapped. -/
theorem selLiftsFollow_valueW_moved (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    {G : Type} (g : AccTerm → G) {W : NodeW R₀} (hW : LettersW X ws P W) (htab : TabOK P W)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws W.1 = some (E, ps))
    (hc : W.1.PortsMoved ws ws' f) (ρ : H) :
    ∀ k < nWord (W.1.mapAddr f), SelLiftsFollow T X.letterOf P ((valueW W k).map g)
      ((slotLiftsC T X ws' (turnCoords X letterCup ws') (EvenProg.outPC T X ws') ρ (W.1.mapAddr f)).getD k []) := by
  intro k hk
  rw [nWord_mapAddr] at hk
  rw [slotLiftsC_mapAddr T X (turnCoords X letterCup ws) (turnCoords X letterCup ws')
    (fun e he => turnCoords_mapAddr X letterCup e he) ρ W.1 hc]
  exact selLiftsFollow_valueW T hcupX hcapX hcup_r hcapR g hW htab hE ρ k hk

end Values

end SymPlGH.Record.Direct
