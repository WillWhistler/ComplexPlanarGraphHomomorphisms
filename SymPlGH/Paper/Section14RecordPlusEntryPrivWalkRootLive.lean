module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveChains
public import SymPlGH.Paper.Section14RecordPlusEntryLiveWitnessChains
public import SymPlGH.Paper.Section14RecordPlusEntryLiveWitnessNonzero

/-!
# The oracle names the forced turn slots when it reads the flow of the chains (Section 14.10; Lemma 14.37)

Every labelling consistent at a lift, reading the text tuple, with a nonzero lifted record, reads the turn tuple of a
family of chains of letters at the turn coordinates (`hlive_of_chains`). So when the turn tuple read from an oracle is
the turn tuple of the chains at the text tuple, every such labelling reads the turns of the oracle
(`turnsForced_of_chains`): the field `hlive` of the root data of an entry.

The same holds through the positions witnessed by a live labelling (`turnsForced_of_posWit`), which asks nothing of
the occurrences: a labelling consistent at the lift with a nonzero lifted record witnesses positions
(`posWit_of_liftRecord`), and along chains with unsummed starts these give the turn tuple of the chains
(`flowTurnsC_eq_of_posWit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The oracle names the forced turn slots when it reads the flow of the chains** (Lemmas 14.46 and
14.47; the field `hlive` of the root data): under the hypotheses of `hlive_of_chains`, when the turn tuple
read from the oracle `O` is the turn tuple of the chains at the text tuple `y`, every labelling consistent at the lift
`1`, reading `y`, with a nonzero lifted record, reads the turns of the oracle at the turn coordinates. -/
theorem turnsForced_of_chains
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
    (hin : inLettersC X ws c = []) (Ch : ℕ → ℕ × List (FlowStep × Bool))
    (hCh : ChainsOK X ws letterCup passes tabTurns c Ch) (y : List (Fin d))
    (hrT : ∀ a, RT.readerCount a ≤ d) (AO : SelAlg RT) (O : ℕ → AO.Sel)
    (hO : oracleTurns hrT AO O c 0 = flowTurnsC T code act inProgram outP X ws letterCup 1 c Ch y) :
    ∀ ℓ : Expr.Labels RT.Perms R₀.readerCount e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount 1 e ℓ →
      Agrees code hr e ℓ ps y →
      Expr.readRoot RT.comul RT.root RT.reading
        (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
          (T.liftedReader R₀.readerCount hreaders) 1 e ℓ) ≠ 0 →
      Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c) (oracleTurns hrT AO O c 0) := by
  intro ℓ hc hy hne
  rw [hO]
  exact hlive_of_chains I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP ho hbl h htyp hV hP hC hin 1 Ch hCh y ℓ hc
    hy hne

/-- A labelling reads some tuple at coordinates within its arity. -/
theorem exists_agrees_of_lt {n : ℕ} {S : CouponSignature n} {G : Type} {rd : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
    (hr : ∀ a, rd a ≤ d) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G rd e) :
    ∀ (wc : List ℕ), (∀ p ∈ wc, p < Expr.arity e) → ∃ t, Agrees code hr e ℓ wc t
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | p :: wc, h => by
      obtain ⟨t, ht⟩ := exists_agrees_of_lt code hr e ℓ wc fun q hq => h q (List.mem_cons_of_mem _ hq)
      have hp : p < (Expr.encode code hr e ℓ).length := by
        rw [Expr.length_encode]; exact h p List.mem_cons_self
      exact ⟨_ :: t, List.Forall₂.cons (List.getElem?_eq_getElem hp) ht⟩

/-- **The oracle names the forced turn slots when it reads the flow of the chains, through witnessed positions**
(Lemmas 14.46 and 14.47; the field `hlive` of the root data): under the node facts of the
strands at the lifts, the vanishing of the tables off their clauses, and chains of letters with unsummed starts at the
turn coordinates, when the turn tuple read from the oracle `O` is the turn tuple of the chains at the text tuple `y`,
every labelling consistent at the lift `1`, reading `y`, with a nonzero lifted record, reads the turns of the oracle at
the turn coordinates. -/
theorem turnsForced_of_posWit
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
    (htabV : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ tabC l s t ρ τ tu →
      T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0)
    (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (hwc : ∀ p ∈ wordCoords ws X (turnCoords X letterCup ws) c, p < Expr.arity e)
    (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadC X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = [])
    (Ch : ℕ → ℕ × List (FlowStep × Bool)) (hCh : ChainsOK X ws letterCup passes tabTurns c Ch)
    (hvar : ∀ x i, (x, i) ∈ varLetters c 0 0 → TgtUnsummed sm X ws c 0 x) (y : List (Fin d))
    (hrT : ∀ a, RT.readerCount a ≤ d) (AO : SelAlg RT) (O : ℕ → AO.Sel)
    (hO : oracleTurns hrT AO O c 0 = flowTurnsC T code act inProgram outP X ws letterCup 1 c Ch y) :
    ∀ ℓ : Expr.Labels RT.Perms R₀.readerCount e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount 1 e ℓ →
      Agrees code hr e ℓ ps y →
      Expr.readRoot RT.comul RT.root RT.reading
        (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
          (T.liftedReader R₀.readerCount hreaders) 1 e ℓ) ≠ 0 →
      Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c) (oracleTurns hrT AO O c 0) := by
  intro ℓ hc hy hne
  obtain ⟨t, hw⟩ := exists_agrees_of_lt code hr e ℓ _ hwc
  have ht : t.length = nTurns X ws letterCup c := (List.Forall₂.length_eq hw).symm
  have hpw := posWit_of_liftRecord I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV h 1 ℓ y t hc hy hw hne
  have hf := flowTurnsC_eq_of_posWit hsmD c htyp hP hC hX hin 1 Ch hCh hvar y t
    (readsRange_of_agrees code hr X ws h ℓ y hy) ht hpw
  rw [hO, hf]
  exact hw

end Live

end SymPlGH.Paper.Section14Record
