module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandAgree
public import SymPlGH.Evaluation.Odd.Record.LiftedLiveZ

/-!
# Turn slots anchored by their strands at a lift (Section 14.10, Lemmas 14.45 and 14.46)

The label at the start of a run is the name of its letter there, and it determines the name of the letter at every
place of the run (Lemma 14.46). In the labelled frame: two readings of a closed compressed
expression at one right lift, compatible at one text tuple, agree along the strands of the expression
(`LiftedLetters.agree_flowL`), and at a text variable they agree trivially. So when every turn slot is joined in the
strand graph to a text variable, at most one tuple of turn slots is compatible at the lift
(`anchoredCL_of_turnsLinked`): the turn slots are anchored at the starts of their runs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

theorem take_self_of_length {α : Type} {l : List α} {n : ℕ} (h : l.length = n) : (l.drop 0).take n = l := by
  rw [List.drop_zero, ← h, List.take_length]

/-- **Turn slots joined to text variables are anchored at a lift** (Lemmas 14.45 and 14.46):
for a closed compressed expression typed by letters whose tables satisfy their links at every lift, when every turn
slot is joined in the strand graph to a text variable, at most one tuple of turn slots is compatible at the lift with a
text tuple in range. -/
theorem anchoredCL_of_turnsLinked
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hT : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c) (hin : inLettersC X ws c = [])
    (hlink : ∀ k < nTurns X ws letterCup c, ∃ i,
      Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.turn k)) (.inl (.var i)))
    (intl : ℕ → Word → Word → List ℕ) (ρ : H) :
    T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF intl ρ c := by
  intro y t t' ht ht' hy hc hc' _
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rcases t with _ | ⟨a, _⟩
    · rcases t' with _ | ⟨b, _⟩
      · rfl
      · exact b.elim0
    · exact a.elim0
  let occVal : ℕ → Fin d := fun i => y.getD i ⟨0, hd⟩
  have hyl : (y.drop 0).take (nVars c) = y := take_self_of_length hy.1
  have hyps : ∀ tt : List (Fin d), tt.length = nTurns X ws letterCup c →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y tt [] →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c 0 0 y tt [] := by
    intro tt htt hcc
    refine ⟨by rw [hin]; rfl, by rw [hy.1]; omega, fun i a hi => ?_, fun i hi => ?_, by rw [htt]; omega, ?_⟩
    · have := hy.2 i a hi
      simpa [slotVal] using this
    · have hil : i < y.length := by
        rw [hy.1]
        exact (List.getElem?_eq_some_iff.mp hi).1
      simp only [Nat.zero_add, occVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    · rw [hyl, take_self_of_length htt]
      exact hcc
  have HA := LiftedLetters.agree_flowL (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
    (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL) (carries := carries)
    (tabC := tabC) (tabF := tabF) (tabOrig := tabOrig) (tabSteps := tabSteps) (occVal := occVal)
    couponLettersL y t y t' c ρ 0 0 [] [] htyp hT (hyps t ht hc) (hyps t' ht' hc')
  refine List.ext_get (ht.trans ht'.symm) fun k h₁ h₂ => Fin.ext ?_
  obtain ⟨i, hi⟩ := hlink k (by rw [nTurns, ← ht]; exact h₁)
  have hv : AgreeNode y t ([] : TSel R₀.readerCount)
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y.drop 0).take (nVars c))
        ((t.drop 0).take (nTurns X ws letterCup c)) []) y t' []
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y.drop 0).take (nVars c))
        ((t'.drop 0).take (nTurns X ws letterCup c)) []) (.inl (.var i)) :=
    ⟨by simp, rfl⟩
  have hk := ((LiftedLetters.agreeNodeL_eqvGen ρ c HA hi).mpr hv).2
  simpa [PosSrc.val, slotVal, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] using hk

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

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

/-- A node has no internal turn slot when no table entry has one. -/
theorem internalIdx_none : ∀ c : CExpr R₀.signature, internalIdx X ws letterCup (fun _ _ _ => []) c = []
  | .comp f g => by simp [internalIdx, internalIdx_none f, internalIdx_none g]
  | .tensor f g => by simp [internalIdx, internalIdx_none f, internalIdx_none g]
  | .table _ _ _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl

/-- **Every live labelling at a lift reads the turn tuple compatible on `Z_*`** (Lemma 14.46 in
the labelled frame): when every turn slot of a closed expression is joined in the strand graph to a text variable,
every labelling consistent at the lift, reading the text tuple, with a nonzero lifted record, reads at the turn
coordinates every turn tuple of the right length that is compatible with the text tuple whenever the text tuple lies in
`Z_*` (a live labelling puts it there). -/
theorem hlive_of_turnsLinked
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
    (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    {c : CExpr R₀.signature} (ho : CExpr.OccReadS carries c) (hbl : CExpr.SumBlindC X ws carries isStrip sm c)
    {e : OExpr R₀.signature [] []} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (htyp : LetTyped X ws c) (hTab : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hin : inLettersC X ws c = [])
    (hlink : ∀ k < nTurns X ws letterCup c, ∃ i,
      Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.turn k)) (.inl (.var i)))
    (ρ : H) (y : List (Fin d)) (t : List (Fin d))
    (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length)
    (hcompatZ : T.ZStarCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t []) :
    ∀ ℓ : Expr.Labels RT.Perms R₀.readerCount e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ →
      Agrees code hr e ℓ ps y →
      Expr.readRoot RT.comul RT.root RT.reading
        (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
          (T.liftedReader R₀.readerCount hreaders) ρ e ℓ) ≠ 0 →
      Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t := by
  intro ℓ hc hy hne
  obtain ⟨t', ht', rfl⟩ := LiftedLetters.liveAgrees_of_anchoredL I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP
    ho hbl h ρ (anchoredCL_of_turnsLinked T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      tabOrig tabSteps I.couponLetters c htyp hTab hin hlink (fun _ _ _ => []) ρ)
    y t ht hcompatZ (fun t' => t' = t) rfl ℓ hc hy hne
  exact ht'

end Live

end SymPlGH.Paper.Section14Record
