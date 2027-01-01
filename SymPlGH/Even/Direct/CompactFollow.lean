module

public import SymPlGH.Even.Direct.Elim.ElimValueFollow
public import SymPlGH.Even.Direct.MidSegKeys
public import SymPlGH.Even.Direct.Route.RouteEnvParts

/-!
# The compact values following the lifts of the turn coordinates

Lemmas 14.22, 14.23 and 14.37, with Lemma 13.25.

The compact values of positions with sharing placed after a program read their standalone nodes, whatever the program:
their letters and the lengths of the words of their references do not depend on it
(`refsOneLetter_append_shiftRefs`), and so neither do the shapes of their references at the tables
(`tableRefShape_rebase`). At the keys of a set where the compact values carry the letters of the values of an
instrumented state carrying the letters read by its word nodes (`wordNodesFit_letterFit_on`), with the references of
the compact values in their table shapes and the strip entries read in two runs, every compact value follows the lifts
of the turn coordinates of its word node (`selLiftsFollow_compact_on`), and so at the expression with its ports moved
(`selLiftsFollow_compact_on_moved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The compact values after any program -/

section Rebase

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A term placed after a program has references of at most one letter exactly when the term has.** -/
theorem refsOneLetter_append_shiftRefs {G : Type} (P Q : DecoProgram) :
    ∀ σ : DecoSel R G, RefsOneLetter (P ++ Q.shiftRefs P.length) (σ.shiftRefs P.length) ↔ RefsOneLetter Q σ
  | .lit _ => Iff.rfl
  | .ref j _ b => by
      show (decoWordAt (P ++ Q.shiftRefs P.length) (j + P.length) b).length ≤ 1 ↔ _
      rw [decoWordAt_append_shiftRefs]
      rfl
  | .cat x y => by
      show RefsOneLetter _ (x.shiftRefs P.length) ∧ RefsOneLetter _ (y.shiftRefs P.length) ↔ _
      rw [refsOneLetter_append_shiftRefs P Q x, refsOneLetter_append_shiftRefs P Q y]
      rfl
  | .dupRef _ _ _ _ => Iff.rfl

/-- **The shapes of the references of the compact values at the tables do not depend on the program they are placed
after.** -/
theorem tableRefShape_rebase (S : SharedPositions R) (P P' : DecoProgram) (isStrip : ℕ → Bool)
    (J : CExpr R.signature) (off : ℕ)
    (h : TableRefShape (compactTurns S P.length) (compactProg S P) isStrip J off) :
    TableRefShape (compactTurns S P'.length) (compactProg S P') isStrip J off := by
  cases J with
  | table l s t =>
      simp only [TableRefShape, lookup_compactTurns] at h ⊢
      obtain ⟨hs, ho⟩ := h
      rcases hk : S.turns.lookup off with _ | σ
      · rw [hk] at hs
        refine ⟨fun hst => ?_, fun _ => trivial⟩
        obtain ⟨x, y, -, -, -, -, he, -⟩ := hs hst
        cases he
      · rw [hk] at hs ho
        simp only [Option.map_some, Option.getD_some] at hs ho ⊢
        refine ⟨fun hst => ?_, fun hst =>
          (refsOneLetter_append_shiftRefs P' S.extra σ).mpr
            ((refsOneLetter_append_shiftRefs P S.extra σ).mp (ho hst))⟩
        obtain ⟨x, y, j, g, g', b, he, hx, hy, hl⟩ := hs hst
        cases σ with
        | cat x0 y0 =>
            simp only [DecoSel.shiftRefs, DecoSel.cat.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            rw [refs_shiftRefs_nodes, List.map_eq_singleton_iff] at hx hy
            obtain ⟨r, hr, hrj⟩ := hx
            obtain ⟨r', hr', hrj'⟩ := hy
            simp only [Prod.mk.injEq] at hrj hrj'
            refine ⟨x0.shiftRefs P'.length, y0.shiftRefs P'.length, r.1 + P'.length, g, g', b, rfl, ?_, ?_,
              fun lo => ?_⟩
            · rw [refs_shiftRefs_nodes, hr]
              simp [hrj.2]
            · rw [refs_shiftRefs_nodes, hr']
              have : r'.1 = r.1 := by omega
              simp [hrj'.2, this]
            · have h1 := hl lo
              unfold compactProg at h1 ⊢
              rw [decoSelLetters_append_shiftRefs, decoSelLetters_append_shiftRefs] at h1 ⊢
              exact h1
        | lit _ => cases he
        | ref _ _ _ => cases he
        | dupRef _ _ _ _ => cases he
  | _ => trivial

end Rebase

/-! ## The letter fit and the lifts at the keys of a set -/

section On

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {X : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}

/-- **The letters of the values of a second table at the keys of a set give the letter fit there**: at the keys of the
set where the second table over a second program carries the letters of an oracle reading the letters of its word
nodes. -/
theorem wordNodesFit_letterFit_on (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) {G : Type} {P P' : DecoProgram} (O : ℕ → DecoSel R₀ G)
    (Tm : List (ℕ × DecoSel R₀ ℕ)) (good : ℕ → Prop)
    (hl : ∀ k, good k → decoSelLetters X.letterOf P ((Tm.lookup k).getD (.lit [])) =
      decoSelLetters X.letterOf P' (O k)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (off : ℕ), LettersReadAt X ws P' O c off →
      WordNodesFit T X ws (fun _ J o => good o → NodeLetterFit X ws (turnCoords X letterCup ws) Tm P J o) ρ c off
  | .comp g h, ρ, off, hc => ⟨wordNodesFit_letterFit_on hcupX hcup_r O Tm good hl g ρ off hc.1,
      wordNodesFit_letterFit_on hcupX hcup_r O Tm good hl h ρ _ hc.2⟩
  | .tensor g h, ρ, off, hc => ⟨wordNodesFit_letterFit_on hcupX hcup_r O Tm good hl g _ off hc.1,
      wordNodesFit_letterFit_on hcupX hcup_r O Tm good hl h ρ _ hc.2⟩
  | .table l s t, _, off, hc => fun hg => nodeLetterFit_of_lettersRead Tm (.table l s t) off
      (turnCoords_eq_readSlots hcupX hcup_r (.table l s t) trivial) (fun E ps hE => (hl off hg).trans (hc E ps hE))
  | .identity q, _, off, hc => fun hg => nodeLetterFit_of_lettersRead Tm (.identity q) off
      (turnCoords_eq_readSlots hcupX hcup_r (.identity q) trivial) (fun E ps hE => (hl off hg).trans (hc E ps hE))
  | .cup q, _, off, hc => fun hg => nodeLetterFit_of_lettersRead Tm (.cup q) off
      (turnCoords_eq_readSlots hcupX hcup_r (.cup q) trivial) (fun E ps hE => (hl off hg).trans (hc E ps hE))
  | .cap q, _, off, hc => fun hg => nodeLetterFit_of_lettersRead Tm (.cap q) off
      (turnCoords_eq_readSlots hcupX hcup_r (.cap q) trivial) (fun E ps hE => (hl off hg).trans (hc E ps hE))
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

variable {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool}

/-- **At the keys of a set the values of a table follow the lifts of the turn coordinates of their word nodes**
(Lemma 13.25): where they carry the letters of the values of an instrumented state carrying the letters read by its
word nodes, their references in the table shapes, the strip entries reading two runs, at an expression with an
expansion. -/
theorem selLiftsFollow_on (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (isStrip : ℕ → Bool)
    (hstripE : ∀ l s t e, isStrip l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e →
      ReadsInTwoRuns T e)
    {P P₀ : DecoProgram} (Tm : List (ℕ × DecoSel R₀ ℕ)) (good : ℕ → Prop) {W : NodeW R₀}
    (hW : LettersW X ws P₀ W)
    (hl : ∀ k, good k → decoSelLetters X.letterOf P ((Tm.lookup k).getD (.lit [])) =
      decoSelLetters X.letterOf P₀ (valueW W k))
    (hshape : WordNodesFit T X ws (fun _ J o => good o → TableRefShape Tm P isStrip J o) 1 W.1 0)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws W.1 = some (E, ps)) :
    ∀ k < nWord W.1, good k → SelLiftsFollow T X.letterOf P ((Tm.lookup k).getD (.lit []))
      ((slotLiftsC T X ws (turnCoords X letterCup ws) (EvenProg.outPC T X ws) 1 W.1).getD k []) := by
  have hlet := wordNodesFit_letterFit_on T hcupX hcup_r (valueW W) Tm good hl W.1 1 0 hW
  have hfol : WordNodesFit T X ws (fun ρ J o => good o →
      NodeLiftsFollow T X ws (turnCoords X letterCup ws) Tm P ρ J o) 1 W.1 0 :=
    WordNodesFit.mono (fun ρ J o h (hg : good o) => nodeLiftsFollow_route T X ws Tm P isStrip letterCup letterCap rail
        hcupX hcapX hcup_r hcapR hstripE ρ J o h.1.1 (h.1.2 hg) (h.2 hg)) 1 W.1 0
      (WordNodesFit.and 1 W.1 0 (WordNodesFit.and 1 W.1 0 (wordNodesFit_expands T X ws W.1 1 0 hE) hlet) hshape)
  intro k hk hg
  have h := slotLifts_of_wordNodesFit (T := T) (X := X) (ws := ws) (wp := turnCoords X letterCup ws)
    (fun o ls => good o → SelLiftsFollow T X.letterOf P ((Tm.lookup o).getD (.lit [])) ls) W.1 1 0 hfol k hk
  rw [Nat.zero_add] at h
  exact h hg

/-- **At the keys of a set the values of a table follow the lifts of the turn coordinates of the expression with its
ports moved** to ports of a second program carrying the same words (Lemma 13.25), as `selLiftsFollow_on`. -/
theorem selLiftsFollow_on_moved (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (isStrip : ℕ → Bool)
    (hstripE : ∀ l s t e, isStrip l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e →
      ReadsInTwoRuns T e)
    {P P₀ : DecoProgram} (Tm : List (ℕ × DecoSel R₀ ℕ)) (good : ℕ → Prop) {W : NodeW R₀}
    (hW : LettersW X ws P₀ W)
    (hl : ∀ k, good k → decoSelLetters X.letterOf P ((Tm.lookup k).getD (.lit [])) =
      decoSelLetters X.letterOf P₀ (valueW W k))
    (hshape : WordNodesFit T X ws (fun _ J o => good o → TableRefShape Tm P isStrip J o) 1 W.1 0)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws W.1 = some (E, ps))
    (hc : W.1.PortsMoved ws ws' f) :
    ∀ k < nWord (W.1.mapAddr f), good k → SelLiftsFollow T X.letterOf P ((Tm.lookup k).getD (.lit []))
      ((slotLiftsC T X ws' (turnCoords X letterCup ws') (EvenProg.outPC T X ws') 1 (W.1.mapAddr f)).getD k []) := by
  intro k hk hg
  rw [nWord_mapAddr] at hk
  rw [slotLiftsC_mapAddr T X (turnCoords X letterCup ws) (turnCoords X letterCup ws')
    (fun e he => turnCoords_mapAddr X letterCup e he) 1 W.1 hc]
  exact selLiftsFollow_on T hcupX hcapX hcup_r hcapR isStrip hstripE Tm good hW hl hshape hE k hk hg

end On

end SymPlGH.Record.Direct
