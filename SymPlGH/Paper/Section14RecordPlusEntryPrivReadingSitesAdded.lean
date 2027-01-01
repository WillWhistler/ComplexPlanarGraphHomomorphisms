module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksValues
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesPrivSteps
public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterHyps
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSitesBank
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKinds

/-!
# The added values are the positions carried at the legs read backwards (Section 14.10; proof of Lemma 14.37)

The value proposed at an added position of the private reading is printed at a leg of `D⁺` read backwards
(`PrintsLegs`): the slot of a text variable moved along a chain of letters of `D⁺` from its reader to the letter of the
leg. At a public reading whose leaves have their facts at the root lift (`LettersOK`, `SelsOK`, as at a reading
compatible at the root), the position carried by the letter of the leg is that value (`printsLegs_letterVal`): the
reader carries the slot of its variable, and the position moves along the chain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-- **A reader slot moved along a chain is carried at the end of the chain** at a reading whose leaves have their
facts. -/
theorem letterVal_of_varChain {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
    {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
    {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
    {X : CompressedExpansion R₀.signature} {ws : WordProgram}
    {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
    {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
    {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
    {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
    (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d))
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t [])
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t [])
    (s : List (FlowStep × Bool)) (x₀ x : ℕ × ℕ) (i : ℕ) (hv : (x₀, i) ∈ varLetters c 0 0)
    (hc : LetterChainOK ws passes c x₀ s x) :
    (x, chainTransport T code act inProgram outP X ws ρ c y s (slotVal y i)) ∈
      letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t [] :=
  chain_val ρ c y t h hS s x₀ x _ hc (var_mem ρ c 0 0 0 y t [] h x₀ i hv)

variable {Q : PlusData} (Cat : PlusCatalogue Q) (K : RecordKit) (r : Record)
  {RT : RecordDatum Q.L} {G : Type} [Group G] (TL : LiftedLetters RT Q.R.letters G) {act : G → RT.Perms → RT.Perms}
  (code : RT.Perms ↪ Fin Q.labels)
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = Q.R.readerCount a}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [Q.X.letterOf a, Q.X.letterOf (dualLetter a)]}
  {couponOutL : G → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → G → List (Fin Q.labels) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The value printed at a leg read backwards is the position carried by the letter of the leg** at a public
reading of `D⁺` whose leaves have their facts at the root lift, and the only one. -/
theorem printsLegs_letterVal (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels)
    (hpv : PrintsLegs Cat K r TL (act := act) code pvU) (z t : List (Fin Q.labels))
    (hR : ReadsRange (Record.plusD Cat K r) z)
    (h : LettersOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF (plusPasses (Record.tws Cat K r)) tabTurns 1
      (Record.plusD Cat K r) 0 0 0 z t [])
    (hS : SelsOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF 1 (Record.plusD Cat K r) 0 0 z t [])
    (k : ℕ) (hk : k < (Record.bwdLegs Cat K r).length) :
    (Record.bwdLegLetter Cat K r k, (pvU z k).val) ∈
        letterVals TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
          (Record.tws Cat K r) letterCup couponOutL tabF 1 (Record.plusD Cat K r) 0 0 0 z t [] ∧
      ∀ v, (Record.bwdLegLetter Cat K r k, v) ∈
        letterVals TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
          (Record.tws Cat K r) letterCup couponOutL tabF 1 (Record.plusD Cat K r) 0 0 0 z t [] → v = (pvU z k).val := by
  obtain ⟨s, x₀, i, hv, hc, hval⟩ := hpv z hR k hk
  have hm := letterVal_of_varChain 1 (Record.plusD Cat K r) z t h hS s x₀ _ i hv hc
  rw [← hval] at hm
  exact ⟨hm, fun v hv' => letterVal_unique 1 (Record.plusD Cat K r) 0 0 0 z t [] h _ v _ hv' hm⟩

/-! ## A subterm along the flow -/

section Sub

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool) (y t : List (Fin d))

/-- **A subterm `e` reached along the flow** of an expression: `e` itself, or reached in an arm of a composite or a
tensor product at the variables, turn slots, first leaf, right lift and input of that arm (a composite not an
occurrence read at its output). -/
inductive SubFlow (e : CExpr R₀.signature) (vbe tbe oe : ℕ) (ρe : H) (σe : TSel R₀.readerCount) :
    CExpr R₀.signature → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → Prop
  | here : SubFlow e vbe tbe oe ρe σe e vbe tbe oe ρe σe
  | compL {f g : CExpr R₀.signature} {vb tb o : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
      (h : SubFlow e vbe tbe oe ρe σe f vb tb o ρ σ) : SubFlow e vbe tbe oe ρe σe (.comp f g) vb tb o ρ σ
  | compR {f g : CExpr R₀.signature} {vb tb o : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
      (h : SubFlow e vbe tbe oe ρe σe g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f) ρ
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ)) :
      SubFlow e vbe tbe oe ρe σe (.comp f g) vb tb o ρ σ
  | tensorL {f g : CExpr R₀.signature} {vb tb o : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (h : SubFlow e vbe tbe oe ρe σe f vb tb o (permLift (outP g) ρ)
        (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)))) :
      SubFlow e vbe tbe oe ρe σe (.tensor f g) vb tb o ρ σ
  | tensorR {f g : CExpr R₀.signature} {vb tb o : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (h : SubFlow e vbe tbe oe ρe σe g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f) ρ
        (σ.drop (inLen ws f))) :
      SubFlow e vbe tbe oe ρe σe (.tensor f g) vb tb o ρ σ

/-- **The positions at the letters of a subterm reached along the flow are positions at the letters of the
expression.** -/
theorem letterVals_subFlow {e : CExpr R₀.signature} {vbe tbe oe : ℕ} {ρe : H} {σe : TSel R₀.readerCount}
    {c : CExpr R₀.signature} {vb tb o : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : SubFlow T hreaders code act inProgram outP X ws letterCup couponOutL tabF carries y t e vbe tbe oe ρe σe c vb tb o ρ σ) :
    ∀ p ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρe e vbe tbe oe y t σe,
      p ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ := by
  induction h with
  | here => exact fun p hp => hp
  | compL _ _ ih => exact fun p hp => List.mem_append_left _ (ih p hp)
  | compR _ _ ih => exact fun p hp => List.mem_append_right _ (ih p hp)
  | tensorL _ ih => exact fun p hp => List.mem_append_left _ (ih p hp)
  | tensorR _ ih => exact fun p hp => List.mem_append_right _ (ih p hp)

end Sub

/-! ## Chains at any input -/

section ChainsAt

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The positions along a reader or a free selection of one letter**, on any input. -/
theorem readStep_mem_at {ρ : H} {c : CExpr R₀.signature} {y t : List (Fin d)} {σ : TSel R₀.readerCount}
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t σ)
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t σ) {o : ℕ}
    (hm : ∃ a, (o, CExpr.read a) ∈ leavesFrom c 0 ∨ (o, CExpr.select [a]) ∈ freeSelects c 0) : ∃ v,
      ((o, 1), v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t σ ∧
      ((o, 0), v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t σ := by
  obtain ⟨a, hm | hm⟩ := hm
  · exact read_mem ρ c 0 0 0 y t σ h o a hm
  · exact sel_mem ρ c 0 0 0 y t σ h hS o a hm

/-- **The position moves along a step**, on any input. -/
theorem step_val_at (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t σ)
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t σ)
    (st : FlowStep) (x x' : ℕ × ℕ) (hs : StepJoins ws passes c st x x') (v : ℕ)
    (hv : (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t σ) :
    (x', movesPerm (stepMoves T code act inProgram outP X ws ρ c y st) v) ∈
      letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t σ ∧
    ∀ v', (x', v') ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t σ →
      v' = movesPerm (stepMoves T code act inProgram outP X ws ρ c y st) v := by
  have key : (x', movesPerm (stepMoves T code act inProgram outP X ws ρ c y st) v) ∈
      letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t σ := by
    cases st with
    | band i k =>
        obtain ⟨Tl, Sr, hi, hx, hx'⟩ := hs
        obtain ⟨w, h1, h2⟩ := band_mem ρ c 0 0 0 y t σ h i Tl Sr hi k x x' hx hx'
        rw [letterVal_unique ρ c 0 0 0 y t σ h x v w hv h1]
        exact h2
    | cross o j =>
        obtain ⟨l, s, t', hm, hj, hp, rfl, rfl⟩ := hs
        obtain ⟨w, h1, h2⟩ := cross_mem ρ c 0 0 0 y t σ h o l s t' hm j hj hp
        rw [letterVal_unique ρ c 0 0 0 y t σ h _ v w hv h1]
        exact h2
    | read o =>
        obtain ⟨hm, rfl, rfl⟩ := hs
        obtain ⟨w, h1, h2⟩ := readStep_mem_at h hS hm
        rw [letterVal_unique ρ c 0 0 0 y t σ h _ v w hv h1]
        exact h2
  exact ⟨key, fun v' hv' => letterVal_unique ρ c 0 0 0 y t σ h x' v' _ hv' key⟩

/-- **The position moves along a chain**, on any input. -/
theorem chain_val_at (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t σ)
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t σ) :
    ∀ (steps : List (FlowStep × Bool)) (x x' : ℕ × ℕ) (v : ℕ), LetterChainOK ws passes c x steps x' →
      (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t σ →
      (x', chainTransport T code act inProgram outP X ws ρ c y steps v) ∈
        letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t σ
  | [], x, x', v, hc, hv => by
      have e : x = x' := hc
      subst e
      exact hv
  | (st, true) :: rest, x, x', v, hc, hv => by
      obtain ⟨z, hs, hr⟩ := hc
      have := (step_val_at ρ c y t σ h hS st x z hs v hv).1
      exact chain_val_at ρ c y t σ h hS rest z x' _ hr this
  | (st, false) :: rest, x, x', v, hc, hv => by
      obtain ⟨z, hs, hr⟩ := hc
      obtain ⟨w, hw⟩ : ∃ w, (z, w) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0
          y t σ := by
        cases st with
        | band i k =>
            obtain ⟨Tl, Sr, hi, hx, hx'⟩ := hs
            obtain ⟨w, h1, -⟩ := band_mem ρ c 0 0 0 y t σ h i Tl Sr hi k z x hx hx'
            exact ⟨w, h1⟩
        | cross o j =>
            obtain ⟨l, s, t', hm, hj, hp, rfl, rfl⟩ := hs
            obtain ⟨w, h1, -⟩ := cross_mem ρ c 0 0 0 y t σ h o l s t' hm j hj hp
            exact ⟨w, h1⟩
        | read o =>
            obtain ⟨hm, rfl, rfl⟩ := hs
            obtain ⟨w, h1, -⟩ := readStep_mem_at h hS hm
            exact ⟨w, h1⟩
      have e := (step_val_at ρ c y t σ h hS st z x hs w hw).2 v hv
      have hw' : w = (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st))⁻¹ v := by
        rw [e]; exact (Equiv.symm_apply_apply _ _).symm
      rw [hw'] at hw
      exact chain_val_at ρ c y t σ h hS rest z x' _ hr hw

end ChainsAt


section SubHyps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {occVal : ℕ → Fin d} {y t : List (Fin d)}

/-- **A subterm reached along the flow of a reading is read there**: the hypotheses of a reading of the expression,
typed by letters with its tables valued, descend to the subterm at its variables, turn slots, lift and input, with
its typing and tables. -/
theorem flowHypsL_subFlow
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    {e : CExpr R₀.signature} {vbe tbe oe : ℕ} {ρe : H} {σe : TSel R₀.readerCount}
    {c : CExpr R₀.signature} {vb tb o : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : SubFlow T hreaders code act inProgram outP X ws letterCup couponOutL tabF carries y t e vbe tbe oe ρe σe c vb tb o ρ σ)
    (htyp : LetTyped X ws c) (hTV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρe e vbe tbe y t σe ∧
      LetTyped X ws e ∧ TablesValL X ws letterCup tabC tabF tabOrig tabSteps e := by
  induction h with
  | here => exact ⟨hH, htyp, hTV⟩
  | compL hor _ ih => exact ih htyp.1 hTV.1 (flowHypsL_comp_split _ _ _ hor _ _ _ _ _ hH).1
  | @compR f g vb tb o ρ σ hor _ ih =>
      have hV := flowValL_of_hyps (tabOrig := tabOrig) (tabSteps := tabSteps) couponLettersL y t f ρ vb tb σ htyp.1
        hTV.1 (flowHypsL_comp_split _ _ _ hor _ _ _ _ _ hH).1
      exact ih htyp.2.1 hTV.2 ((flowHypsL_comp_split _ _ _ hor _ _ _ _ _ hH).2 (hV.1.trans htyp.2.2))
  | tensorL _ ih => exact ih htyp.1 hTV.1 (flowHypsL_tensor_split _ _ _ _ _ _ _ _ hH).1
  | tensorR _ ih => exact ih htyp.2 hTV.2 (flowHypsL_tensor_split _ _ _ _ _ _ _ _ hH).2

end SubHyps

/-! ## The outputs at an occurrence output, from the letters -/

/-- **The outputs of two readings at a letter carried along chains from equal values agree** (the shape of (R1)): the
public output letter `k` of `d` is reached by a chain from a letter carrying `v₀` (the letter of a leg read
backwards), the private output letter `k` of `d'` by a chain from the reader of a private variable of value `v₀`,
and the two chains move positions alike. -/
theorem posOf_out_of_chains {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
    {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
    {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP inP' outP' : CExpr R₀.signature → H}
    {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
    {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
    {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
    {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
    {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
    {tabTurns tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
    (ρ : H) (e e' : CExpr R₀.signature) (ys ts ys' ts' : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ e 0 0 0 ys ts σ)
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ e 0 0 ys ts σ)
    (h' : LettersOK T hreaders code act inP' outP' X' ws' letterCup' couponOutL tabF' passes' tabTurns' ρ e' 0 0 0
      ys' ts' σ)
    (hS' : SelsOK T hreaders code act inP' outP' X' ws' letterCup' couponOutL tabF' ρ e' 0 0 ys' ts' σ)
    (k : ℕ) (hk : k < (runTgt ws e 0).length) (hk' : k < (runTgt ws' e' 0).length)
    (s s' : List (FlowStep × Bool)) (x₀ x₀' : ℕ × ℕ) (v₀ : ℕ) (iv : ℕ)
    (hx₀ : (x₀, v₀) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ e 0 0 0 ys ts σ)
    (hc : LetterChainOK ws passes e x₀ s ((runTgt ws e 0).getD k letDflt).1)
    (hv' : (x₀', iv) ∈ varLetters e' 0 0) (hval : slotVal ys' iv = v₀)
    (hc' : LetterChainOK ws' passes' e' x₀' s' ((runTgt ws' e' 0).getD k letDflt).1)
    (hF : chainTransport T code act inP' outP' X' ws' ρ e' ys' s' = chainTransport T code act inProgram outP X ws ρ e ys s) :
    R₀.posOf (flowAt T hreaders code act inP' outP' X' ws' letterCup' couponOutL tabF' ρ e' 0 0 ys' ts' σ) k =
      R₀.posOf (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ e 0 0 ys ts σ) k := by
  have h1 := chain_val_at ρ e ys ts σ h hS s x₀ _ v₀ hc hx₀
  have h2 := tgtVal_mem ρ e 0 0 0 ys ts σ h k hk
  have e1 := letterVal_unique ρ e 0 0 0 ys ts σ h _ _ _ h1 h2
  have hv0 := var_mem ρ e' 0 0 0 ys' ts' σ h' x₀' iv hv'
  rw [hval] at hv0
  have h1' := chain_val_at ρ e' ys' ts' σ h' hS' s' x₀' _ v₀ hc' hv0
  have h2' := tgtVal_mem ρ e' 0 0 0 ys' ts' σ h' k hk'
  have e2 := letterVal_unique ρ e' 0 0 0 ys' ts' σ h' _ _ _ h1' h2'
  rw [posOf_eq_pos, posOf_eq_pos, ← e1, ← e2, hF]

/-! ## The letters of a site among the letters of the expression -/

section SiteRoot

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}

omit [Group H] in
/-- An expression agrees with itself off the sites. -/
theorem sameOK_self : ∀ c : CExpr R₀.signature, SameOK X X ws ws letterCup letterCup tabF tabF c
  | .comp f g => ⟨sameOK_self f, sameOK_self g⟩
  | .tensor f g => ⟨sameOK_self f, sameOK_self g⟩
  | .table _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  | .identity _ => ⟨rfl, rfl⟩
  | .cup _ => ⟨rfl, rfl⟩
  | .cap _ => ⟨rfl, rfl⟩
  | .occ _ => trivial
  | .read _ => trivial
  | .select _ => trivial

/-- **A position at a letter of a site read at its own tuples is a position at the corresponding letter of the
expression**: the site `e` reached along the flow of `c` at the variables `vb`, the turn slots `tb` and the first leaf
`oe`, read at the slices of the tuples there with its leaves numbered from `0`. -/
theorem letterVals_site_root {c e : CExpr R₀.signature} {vb tb oe vbc tbc oc : ℕ} {ρe ρ : H}
    {σe σ : TSel R₀.readerCount} (y t : List (Fin d))
    (hsub : SubFlow T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF carries y t e vb tb oe ρe σe
      c vbc tbc oc ρ σ) :
    ∀ (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ letterVals T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL
        tabF ρe e 0 0 0 ((y.drop vb).take (nVars e)) ((t.drop tb).take (nTurns X ws letterCup e)) σe →
      ((x.1 + oe, x.2), v) ∈ letterVals T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF
        ρ c vbc tbc oc y t σ := by
  intro x v hx
  have h := letterVals_sameOK (T := T) (hreaders := hreaders) (code := code) (act := act) (couponOutL := couponOutL)
    (X := X) (X' := X) (ws := ws) (ws' := ws) (letterCup := letterCup) (letterCup' := letterCup) (tabF := tabF)
    (tabF' := tabF) (y := (y.drop vb).take (nVars e)) (y' := y) (t := (t.drop tb).take (nTurns X ws letterCup e))
    (t' := t) rfl e (sameOK_self e) ρe 0 vb 0 tb 0 oe σe (by simp) (by simp) (x, v) hx
  have h' : mvLet 0 oe (x, v) = ((x.1 + oe, x.2), v) := by simp [mvLet]
  rw [h'] at h
  exact letterVals_subFlow T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF carries y t
    hsub _ h

end SiteRoot

/-! ## The fact (R1) at an output letter -/


section OccOut

variable {Q : PlusData} (Cat : PlusCatalogue Q) (K : RecordKit) (r : Record)
  {RT : RecordDatum Q.L} {G : Type} [Group G] {TL : LiftedLetters RT Q.R.letters G} {act : G → RT.Perms → RT.Perms}
  {code : RT.Perms ↪ Fin Q.labels}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = Q.R.readerCount a}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [Q.X.letterOf a, Q.X.letterOf (dualLetter a)]}
  {couponOutL : G → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → G → List (Fin Q.labels) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {carries : Fin Q.R.signature.coupons → Bool}
  {X' : CompressedExpansion Q.R.signature} {ws' : WordProgram}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → G → List (Fin Q.labels) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The two outputs agree at an output letter carried from a leg read backwards** (the fact (R1) of
`IslandReadings` at one output letter): at a public reading of `D⁺` whose leaves have their facts at the root, the site
`d` reached along the flow, read at its slices, carries at the letter of the backward leg `kk` the value printed
there; the public output letter `k` of `d` is reached from that letter by a chain, the private output letter `k` of
`d'` from the reader of a private variable holding the printed value, and the two chains move positions alike. -/
theorem islandOccOut (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels)
    (hpv : PrintsLegs Cat K r TL (act := act) code pvU) (z t : List (Fin Q.labels))
    (hR : ReadsRange (Record.plusD Cat K r) z)
    (hroot : LettersOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF (plusPasses (Record.tws Cat K r)) tabTurns 1
      (Record.plusD Cat K r) 0 0 0 z t [])
    (hrootS : SelsOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF 1 (Record.plusD Cat K r) 0 0 z t [])
    {e e' : CExpr Q.R.signature} {vb tb oe : ℕ} {ρ : G} {σ : TSel Q.R.readerCount}
    (hsub : SubFlow TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF carries z t e vb tb oe ρ σ (Record.plusD Cat K r) 0 0 0 1 [])
    (ys' ts' : List (Fin Q.labels))
    (h : LettersOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF (plusPasses (Record.tws Cat K r)) tabTurns ρ e 0 0 0
      ((z.drop vb).take (nVars e)) ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ)
    (hS : SelsOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0
      ((z.drop vb).take (nVars e)) ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ)
    (h' : LettersOK TL hreaders code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' couponOutL tabF' passes'
      tabTurns' ρ e' 0 0 0 ys' ts' σ)
    (hS' : SelsOK TL hreaders code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' couponOutL tabF' ρ e' 0 0
      ys' ts' σ)
    (kk : ℕ) (hkk : kk < (Record.bwdLegs Cat K r).length) (xl : ℕ × ℕ)
    (hxl : (xl.1 + oe, xl.2) = Record.bwdLegLetter Cat K r kk) (w : ℕ)
    (hw : (xl, w) ∈ letterVals TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r))
      Q.X (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 0
      ((z.drop vb).take (nVars e)) ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ)
    (k : ℕ) (hk : k < (runTgt (Record.tws Cat K r) e 0).length) (hk' : k < (runTgt ws' e' 0).length)
    (s s' : List (FlowStep × Bool)) (x₀' : ℕ × ℕ) (iv : ℕ)
    (hc : LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) e xl s
      ((runTgt (Record.tws Cat K r) e 0).getD k letDflt).1)
    (hv' : (x₀', iv) ∈ varLetters e' 0 0) (hval : slotVal ys' iv = (pvU z kk).val)
    (hc' : LetterChainOK ws' passes' e' x₀' s' ((runTgt ws' e' 0).getD k letDflt).1)
    (hF : chainTransport TL code act (inPC TL X' ws') (outPC TL X' ws') X' ws' ρ e' ys' s' =
      chainTransport TL code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
        (Record.tws Cat K r) ρ e ((z.drop vb).take (nVars e)) s) :
    Q.R.posOf (flowAt TL hreaders code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' couponOutL tabF' ρ e'
        0 0 ys' ts' σ) k =
      Q.R.posOf (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
        (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 ((z.drop vb).take (nVars e))
        ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ) k := by
  have hroot' := letterVals_site_root z t hsub xl w hw
  rw [hxl] at hroot'
  have hw' := (printsLegs_letterVal Cat K r TL code pvU hpv z t hR hroot hrootS kk hkk).2 w hroot'
  subst hw'
  exact posOf_out_of_chains ρ e e' _ _ ys' ts' σ h hS h' hS' k hk hk' s s' xl x₀' _ iv hw hc hv' hval hc' hF

/-- **The fact (R1) at one output letter, the private side by its framed origin**: as `islandOccOut`, the private output
letter `k` of `d'` having, in the private reading valued along its strands, the framed origin of a private variable
holding the printed value, framed by the move of the public chain. -/
theorem islandOccOut_framed (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels)
    (hpv : PrintsLegs Cat K r TL (act := act) code pvU) (z t : List (Fin Q.labels))
    (hR : ReadsRange (Record.plusD Cat K r) z)
    (hroot : LettersOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF (plusPasses (Record.tws Cat K r)) tabTurns 1
      (Record.plusD Cat K r) 0 0 0 z t [])
    (hrootS : SelsOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF 1 (Record.plusD Cat K r) 0 0 z t [])
    {e e' : CExpr Q.R.signature} {vb tb oe : ℕ} {ρ : G} {σ : TSel Q.R.readerCount}
    (hsub : SubFlow TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF carries z t e vb tb oe ρ σ (Record.plusD Cat K r) 0 0 0 1 [])
    (ys' ts' : List (Fin Q.labels))
    (h : LettersOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF (plusPasses (Record.tws Cat K r)) tabTurns ρ e 0 0 0
      ((z.drop vb).take (nVars e)) ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ)
    (hS : SelsOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0
      ((z.drop vb).take (nVars e)) ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ)
    {carries' : Fin Q.R.signature.coupons → Bool} {tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
    {tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
    (hV' : FlowValL TL hreaders code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' couponOutL carries' tabF'
      tabOrig' tabSteps' ρ e' 0 0 ys' ts' σ)
    (kk : ℕ) (hkk : kk < (Record.bwdLegs Cat K r).length) (xl : ℕ × ℕ)
    (hxl : (xl.1 + oe, xl.2) = Record.bwdLegLetter Cat K r kk) (w : ℕ)
    (hw : (xl, w) ∈ letterVals TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r))
      Q.X (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 0
      ((z.drop vb).take (nVars e)) ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ)
    (k : ℕ) (hk : k < (runTgt (Record.tws Cat K r) e 0).length) (hk' : k < (outLettersC X' ws' e').length)
    (s : List (FlowStep × Bool))
    (hc : LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) e xl s
      ((runTgt (Record.tws Cat K r) e 0).getD k letDflt).1)
    (iv : ℕ) (hval : slotVal ys' iv = (pvU z kk).val)
    (hO : (outFlowL TL code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' tabOrig' ρ e' 0 0 ys').getD k
      FOrig.dflt = (.var iv, chainTransport TL code act (inPC TL Q.X (Record.tws Cat K r))
        (outPC TL Q.X (Record.tws Cat K r)) Q.X (Record.tws Cat K r) ρ e ((z.drop vb).take (nVars e)) s)) :
    Q.R.posOf (flowAt TL hreaders code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' couponOutL tabF' ρ e'
        0 0 ys' ts' σ) k =
      Q.R.posOf (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
        (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 ((z.drop vb).take (nVars e))
        ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ) k := by
  have hroot' := letterVals_site_root z t hsub xl w hw
  rw [hxl] at hroot'
  have hw' := (printsLegs_letterVal Cat K r TL code pvU hpv z t hR hroot hrootS kk hkk).2 w hroot'
  subst hw'
  have h1 := chain_val_at ρ e _ _ σ h hS s xl _ _ hc hw
  have h2 := tgtVal_mem ρ e 0 0 0 _ _ σ h k hk
  have e1 := letterVal_unique ρ e 0 0 0 _ _ σ h _ _ _ h1 h2
  have hne : ((outFlowL TL code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' tabOrig' ρ e' 0 0 ys').getD k
      FOrig.dflt).1 ≠ .occOut := by rw [hO]; simp
  rw [hV'.2.1 k hk' hne, hO, posOf_eq_pos, ← e1]
  simp only [FOrig.val, PosSrc.val, hval]

/-- **The fact (R1) at one output letter from one move** (the form for the framing of the two sides): the public
output at the letter `k` of `d` is the position carried by the letter of the backward leg `kk` moved by `π`, and the
private output letter `k` of `d'` has the framed origin of a private variable holding the printed value, framed by the
same `π`. -/
theorem islandOccOut_moved (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels)
    (hpv : PrintsLegs Cat K r TL (act := act) code pvU) (z t : List (Fin Q.labels))
    (hR : ReadsRange (Record.plusD Cat K r) z)
    (hroot : LettersOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF (plusPasses (Record.tws Cat K r)) tabTurns 1
      (Record.plusD Cat K r) 0 0 0 z t [])
    (hrootS : SelsOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF 1 (Record.plusD Cat K r) 0 0 z t [])
    {e e' : CExpr Q.R.signature} {vb tb oe : ℕ} {ρ : G} {σ : TSel Q.R.readerCount}
    (hsub : SubFlow TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF carries z t e vb tb oe ρ σ (Record.plusD Cat K r) 0 0 0 1 [])
    (ys' ts' : List (Fin Q.labels))
    {carries' : Fin Q.R.signature.coupons → Bool} {tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
    {tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
    (hV' : FlowValL TL hreaders code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' couponOutL carries' tabF'
      tabOrig' tabSteps' ρ e' 0 0 ys' ts' σ)
    (kk : ℕ) (hkk : kk < (Record.bwdLegs Cat K r).length) (xl : ℕ × ℕ)
    (hxl : (xl.1 + oe, xl.2) = Record.bwdLegLetter Cat K r kk) (w : ℕ)
    (hw : (xl, w) ∈ letterVals TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r))
      Q.X (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 0
      ((z.drop vb).take (nVars e)) ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ)
    (k : ℕ) (hk' : k < (outLettersC X' ws' e').length) (π : Equiv.Perm ℕ)
    (hPub : Q.R.posOf (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r))
      Q.X (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 ((z.drop vb).take (nVars e))
      ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ) k = π w)
    (iv : ℕ) (hval : slotVal ys' iv = (pvU z kk).val)
    (hO : (outFlowL TL code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' tabOrig' ρ e' 0 0 ys').getD k
      FOrig.dflt = (.var iv, π)) :
    Q.R.posOf (flowAt TL hreaders code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' couponOutL tabF' ρ e'
        0 0 ys' ts' σ) k =
      Q.R.posOf (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
        (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 ((z.drop vb).take (nVars e))
        ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ) k := by
  have hroot' := letterVals_site_root z t hsub xl w hw
  rw [hxl] at hroot'
  have hw' := (printsLegs_letterVal Cat K r TL code pvU hpv z t hR hroot hrootS kk hkk).2 w hroot'
  have hne : ((outFlowL TL code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' tabOrig' ρ e' 0 0 ys').getD k
      FOrig.dflt).1 ≠ .occOut := by rw [hO]; simp
  rw [hV'.2.1 k hk' hne, hO, hPub, hw']
  simp only [FOrig.val, PosSrc.val, hval]

/-- **An added variable of the converted tuple at a site holds the value printed at the leg of its rank** (the value
`hval` of `islandOccOut`): the converted tuple fills the added position `vb' + iv` from the proposal of the added
values, the value at the leg of rank `addedRank src (vb' + iv)`. -/
theorem slotVal_fill_added (dflt : Fin Q.labels) (src : List (Option ℕ)) {N M : ℕ} (hM : src.length = M)
    (z : Fin N → Fin Q.labels) (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels) (vb' n iv : ℕ) (hiv : iv < n)
    (hj : src[vb' + iv]? = some none) :
    slotVal (((fillTuple dflt src (List.ofFn z) (List.ofFn (addedVal (M := M) pvU src z))).drop vb').take n) iv =
      (pvU (List.ofFn z) (addedRank src (vb' + iv))).val := by
  rw [slotVal_loc _ _ _ hiv]
  have hlt : vb' + iv < M := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    omega
  rw [show slotVal (fillTuple dflt src (List.ofFn z) (List.ofFn (addedVal (M := M) pvU src z))) (vb' + iv) =
      (((fillTuple dflt src (List.ofFn z) (List.ofFn (addedVal (M := M) pvU src z)))[vb' + iv]?).map Fin.val).getD 0
      from rfl, getElem?_fillTuple_added dflt src _ _ hj (by simpa using hlt)]
  simp [addedVal, List.getElem?_ofFn, hlt]

end OccOut

/-! ## The leg of an added position -/

section Rank

/-- **A variable is carried by one letter of a reader.** -/
theorem varLetters_letter_unique {L : ExactFieldPresentation} {R₀ : RecordDatum L} :
    ∀ (c : CExpr R₀.signature) (vb o : ℕ) {x x' : ℕ × ℕ} {v : ℕ}, (x, v) ∈ varLetters c vb o →
      (x', v) ∈ varLetters c vb o → x = x'
  | .comp f g, vb, o, x, x', v, h, h' | .tensor f g, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_append] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact varLetters_letter_unique f _ _ h h'
      · have := varLetters_bounds f _ _ _ _ h; have := varLetters_bounds g _ _ _ _ h'; omega
      · have := varLetters_bounds g _ _ _ _ h; have := varLetters_bounds f _ _ _ _ h'; omega
      · exact varLetters_letter_unique g _ _ h h'
  | .read _, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h h'
      rw [h.1, h'.1]
  | .select ls, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h h'
      obtain ⟨j, -, rfl, rfl⟩ := h
      obtain ⟨j', -, rfl, hj⟩ := h'
      have : j' = j := by omega
      subst this
      rfl
  | .occ _, _, _, _, _, _, h, _ | .table _ _ _, _, _, _, _, _, h, _ | .identity _, _, _, _, _, _, h, _
  | .cup _, _, _, _, _, _, h, _ | .cap _, _, _, _, _, _, h, _ => by simp [varLetters] at h

variable {Q : PlusData} (Cat : PlusCatalogue Q) (K : RecordKit) (r : Record)

/-- **The leg of the rank of an added position is the leg of the site** (the rank link of (R1)): when the added
position `j` of the private sources `src` is kept, in `D⁺` with readers on the legs read backwards, from the variable
`p` of the reader at the leaf of the leg of rank `addedRank src j` (`addedReaders_ranks`), and from the reader at the
leaf `ol` of the site (the backward leg of the listed readout), then that leg is the leg at `ol`. -/
theorem bwdLegLetter_of_rank (cA : CExpr Q.R.signature) (src srcA : List (Option ℕ)) (j : ℕ) (ol : ℕ)
    (hrank : ∃ p, srcA[j]? = some (some p) ∧ ∃ hk : addedRank src j < (Record.bwdLegs Cat K r).length,
      (((Record.bwdLegs Cat K r)[addedRank src j].1, 1), p) ∈ varLetters cA 0 0)
    (hsite : ∀ p, srcA[j]? = some (some p) → ((ol, 1), p) ∈ varLetters cA 0 0) :
    addedRank src j < (Record.bwdLegs Cat K r).length ∧
      Record.bwdLegLetter Cat K r (addedRank src j) = (ol, 0) := by
  obtain ⟨p, hp, hk, hv⟩ := hrank
  have e := varLetters_letter_unique cA 0 0 hv (hsite p hp)
  simp only [Prod.mk.injEq, and_true] at e
  refine ⟨hk, ?_⟩
  simp only [Record.bwdLegLetter, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, e]

end Rank

end SymPlGH.Paper.Section14Record
