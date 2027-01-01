module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables

/-!
# The live labellings read the flow of the turn slots along chains (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

For a closed compressed expression typed by letters, whose tables have their values, pass the letters they continue
and carry their turn slots, whose caps read their slots, and a family of chains of letters from the readers of the
text variables to the letters carrying the turn coordinates (`ChainsOK`), every turn tuple compatible at a right lift
with a text tuple in range is the turn tuple of the chains (`eq_flowTurnsC_of_compatible`). So at most one turn tuple
is compatible: the turn slots are anchored at the starts of their runs (`anchoredCL_of_chains`), and every labelling
consistent at the lift, reading the text tuple, with a nonzero lifted record, reads the turn tuple of the chains at
the turn coordinates (`hlive_of_chains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Anchored

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **Every compatible turn tuple is the turn tuple of the chains**: at a text tuple in range and a turn tuple of the
right length compatible with it at the right lift `ρ`, the turn tuple is `flowTurnsC Ch y`. -/
theorem eq_flowTurnsC_of_compatible (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadC X ws letterCup c)
    (hin : inLettersC X ws c = []) (ρ : H) (Ch : ℕ → ℕ × List (FlowStep × Bool))
    (hCh : ChainsOK X ws letterCup passes tabTurns c Ch) (y t : List (Fin d)) (hy : ReadsRange c y)
    (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t []) :
    flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y = t := by
  have ht' : t.length = nTurns X ws letterCup c := ht
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rcases t with _ | ⟨a, _⟩
    · simp [flowTurnsC]
    · exact a.elim0
  let occVal : ℕ → Fin d := fun i => y.getD i ⟨0, hd⟩
  have hyl : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hy.1, List.take_length]
  have htl : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, ← ht', List.take_length]
  have hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c 0 0 y t
      [] := by
    refine ⟨by rw [hin]; rfl, by rw [hy.1]; omega, fun i a hi => ?_, fun i hi => ?_, by
      rw [ht']; exact le_of_eq (Nat.zero_add _), ?_⟩
    · have := hy.2 i a hi
      simpa [slotVal] using this
    · have hil : i < y.length := by
        rw [hy.1]
        exact (List.getElem?_eq_some_iff.mp hi).1
      simp only [Nat.zero_add, occVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    · rw [hyl, htl]
      exact hc
  have hL := lettersOK_of_hyps (passes := passes) (tabTurns := tabTurns) couponLettersL y t c ρ 0 0 0 [] htyp hV hP hC hH
  have hS := selsOK_of_hyps couponLettersL y t c ρ 0 0 [] htyp hV hH
  exact eq_flowTurnsC_of_lettersOK ρ c Ch hCh y t ht' hL hS

/-- **The turn slots are anchored along chains** (Lemma 14.46): for a closed compressed
expression typed by letters, whose tables have their values, pass their letters and carry their turn slots, whose caps
read their slots, with a family of chains of letters from the readers of the text variables to the letters carrying
its turn coordinates, at most one tuple of turn slots is compatible at the lift with a text tuple in range. -/
theorem anchoredCL_of_chains (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadC X ws letterCup c)
    (hin : inLettersC X ws c = []) (ρ : H) (Ch : ℕ → ℕ × List (FlowStep × Bool))
    (hCh : ChainsOK X ws letterCup passes tabTurns c Ch) :
    T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF (fun _ _ _ => []) ρ c := by
  intro y t t' ht ht' hy hc hc' _
  rw [← eq_flowTurnsC_of_compatible couponLettersL c htyp hV hP hC hin ρ Ch hCh y t hy ht hc,
    ← eq_flowTurnsC_of_compatible couponLettersL c htyp hV hP hC hin ρ Ch hCh y t' hy ht' hc']

/-- The turn tuple of a family of chains has one slot per turn coordinate, when there is a label. -/
theorem length_flowTurnsC (hd : 0 < d) (ρ : H) (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (FlowStep × Bool))
    (y : List (Fin d)) :
    (flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y).length =
      (wordCoords ws X (turnCoords X letterCup ws) c).length := by
  simp only [flowTurnsC, hd, ↓reduceDIte, List.length_map, List.length_range]

end Anchored

section Live

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **Every live labelling at a lift reads the turn tuple of the chains** (Lemmas 14.46 and 14.47
in the labelled frame): for a closed compressed expression typed by letters, whose tables have their
values, pass their letters and carry their turn slots, whose caps read their slots, with a family of chains of letters
from the readers of the text variables to the letters carrying its turn coordinates, every labelling consistent at the
lift, reading the text tuple `y`, with a nonzero lifted record, reads the turn tuple `flowTurnsC Ch y` at the turn
coordinates. -/
theorem hlive_of_chains
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    {c : CExpr R₀.signature} (ho : CExpr.OccReadS carries c) (hbl : CExpr.SumBlindC X ws carries isStrip sm c)
    {e : OExpr R₀.signature [] []} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadC X ws letterCup c)
    (hin : inLettersC X ws c = []) (ρ : H) (Ch : ℕ → ℕ × List (FlowStep × Bool))
    (hCh : ChainsOK X ws letterCup passes tabTurns c Ch) (y : List (Fin d)) :
    ∀ ℓ : Expr.Labels RT.Perms R₀.readerCount e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ →
      Agrees code hr e ℓ ps y →
      Expr.readRoot RT.comul RT.root RT.reading
        (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
          (T.liftedReader R₀.readerCount hreaders) ρ e ℓ) ≠ 0 →
      Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c)
        (flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y) := by
  intro ℓ hc hy hne
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd => by
    subst hd
    exact (code 1).elim0
  have hyr := readsRange_of_agrees code hr X ws h ℓ y hy
  have hF := flowTurns_of_chains (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
    (outP := outP) (couponOutL := couponOutL) (carries := carries) I.couponLetters c htyp hV hP hC hin ρ Ch hCh
  obtain ⟨t', ht', rfl⟩ := LiftedLetters.liveAgrees_of_anchoredL I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP
    ho hbl h ρ (anchoredCL_of_chains I.couponLetters c htyp hV hP hC hin ρ Ch hCh)
    y (flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y) (length_flowTurnsC hd ρ c Ch y)
    (hF y hyr) (fun t' => t' = flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y) rfl ℓ hc hy hne
  exact ht'

end Live

end SymPlGH.Paper.Section14Record
