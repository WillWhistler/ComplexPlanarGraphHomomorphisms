module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveChainsShareMasked
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShare
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLinks

/-!
# The positions carried along chains with share steps at a compatible reading, at the tables (Section 14.10,
Lemma 14.46; proof of Lemma 14.23)

At a compatible reading whose caps read their slots or have summed letters only, the masked positions of the
witness built from the reading itself (`posWit_of_flowHyps`) are the positions of the reading at the source letters of
its tables (`exists_witFactsF`, the conjunct `TabSrcVals`). So a chain of letters with share steps from an unsummed reader
of a variable to a source letter of a table carries the slot of the variable there (`letterVals_of_chainS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Masked

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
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
  {occVal : ℕ → Fin d}

variable (T hreaders code act inProgram outP X ws letterCup couponOutL tabF) in
/-- **The masked positions at the source letters of the tables are positions of the reading.** -/
def TabSrcVals (V : ℕ × ℕ → Option ℕ) (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount) : Prop :=
  ∀ p l s t', (p, CExpr.table l s t') ∈ leavesFrom c o → ∀ k < (portWordAt ws s).length, ∀ m, V (p, k) = some m →
    ((p, k), m) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ

theorem witHyps_of_flowHyps (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (y t : List (Fin d)) (c : CExpr R₀.signature) (ρ : H) (vb tb : ℕ) (σ : TSel R₀.readerCount)
    (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ) :
    WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ
      (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, posWit_of_flowHyps couponLettersL y t c ρ vb tb σ htyp hV h⟩

/-- **The witness of a compatible reading built from the reading itself has its masked positions at the source letters
of its tables**: as `exists_witFactsS`, at the output of the reading, with `TabSrcVals`. -/
theorem exists_witFactsF (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a)) (y t : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb o : ℕ) (σ : TSel R₀.readerCount),
    LetTyped X ws c → TablesValL X ws letterCup tabC tabF tabOrig tabSteps c →
    TablesPassL X ws letterCup tabC tabF passes tabTurns c → CapsReadSm sm X ws letterCup c →
    CrossMask sm X ws passes c →
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ →
    ∃ v : ℕ × ℕ → Option ℕ, ∀ V : ℕ × ℕ → Option ℕ, (∀ x, o ≤ x.1 → x.1 < o + leafCount c → V x = v x) →
      WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c vb tb o y t σ
          (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ) V ∧
        LeafSome sm X ws V c o ∧
        TabSrcVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF V ρ c vb tb o y t σ
  | .comp f g, ρ, vb, tb, o, σ, htyp, hV, hP, hC, hX, h => by
      by_cases hor : (occReadNode carries f g || occReadLeg carries f g) = true
      · -- a reader layer of a local tensor: no table among its leaves
        have hW := witHyps_of_flowHyps (sm := sm) couponLettersL y t (.comp f g) ρ vb tb σ htyp hV h
        obtain ⟨v, HW⟩ := exists_witFactsS hsmD y t (.comp f g) ρ vb tb o σ _ htyp hP hC hX hW
        refine ⟨v, fun V hV' => ⟨(HW V hV').1, (HW V hV').2, ?_⟩⟩
        intro p l s t' hm
        exfalso
        cases h1 : occReadNode carries f g
        · rw [h1, Bool.false_or] at hor
          obtain ⟨k, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg hor
          simp [leavesFrom] at hm
        · obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode h1
          simp [leavesFrom] at hm
      · have hor' : (occReadNode carries f g || occReadLeg carries f g) = false := by simpa using hor
        obtain ⟨htf, htg, hfg⟩ := htyp
        obtain ⟨hf, hg⟩ := flowHypsL_comp_split ρ f g hor' vb tb y t σ h
        have Vf := flowValL_of_hyps couponLettersL y t f ρ vb tb σ htf hV.1 hf
        have hg' := hg (Vf.1.trans hfg)
        obtain ⟨vf, Hf⟩ := exists_witFactsF couponLettersL hsmD y t f ρ vb tb o σ htf hV.1 hP.1 hC.1 hX.1 hf
        obtain ⟨vg, Hg⟩ := exists_witFactsF couponLettersL hsmD y t g ρ _ _ (o + leafCount f) _ htg hV.2 hP.2 hC.2
          hX.2 hg'
        refine ⟨fun x => if x.1 < o + leafCount f then vf x else vg x, fun V hV' => ?_⟩
        have lc : leafCount (CExpr.comp f g) = leafCount f + leafCount g := rfl
        have hf' := Hf V fun x h1 h2 => by
          rw [hV' x h1 (by rw [lc]; omega)]
          exact if_pos h2
        have hg'' := Hg V fun x h1 h2 => by
          rw [hV' x (by omega) (by rw [lc]; omega)]
          exact if_neg (by omega)
        refine ⟨?_, leafSome_append rfl hf'.2.1 hg''.2.1, ?_⟩
        · rw [flowAt_comp]
          exact witFacts_comp ρ f g vb tb o y t σ _ _ V hfg hf'.1 hg''.1
        · intro p l s t' hm k hk m hVm
          simp only [leavesFrom, List.mem_append] at hm
          simp only [letterVals, List.mem_append]
          rcases hm with hm | hm
          · exact Or.inl (hf'.2.2 p l s t' hm k hk m hVm)
          · exact Or.inr (hg''.2.2 p l s t' hm k hk m hVm)
  | .tensor f g, ρ, vb, tb, o, σ, htyp, hV, hP, hC, hX, h => by
      obtain ⟨hf, hg⟩ := flowHypsL_tensor_split ρ f g vb tb y t σ h
      have Vf := flowValL_of_hyps couponLettersL y t f _ vb tb _ htyp.1 hV.1 hf
      have hlf : (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f vb tb y t
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)))).length =
          (outLettersC X ws f).length := by
        have := congrArg List.length Vf.1
        simpa [TSel.letters] using this
      obtain ⟨vf, Hf⟩ := exists_witFactsF couponLettersL hsmD y t f _ vb tb o _ htyp.1 hV.1 hP.1 hC.1 hX.1 hf
      obtain ⟨vg, Hg⟩ := exists_witFactsF couponLettersL hsmD y t g ρ _ _ (o + leafCount f) _ htyp.2 hV.2 hP.2 hC.2
        hX.2 hg
      refine ⟨fun x => if x.1 < o + leafCount f then vf x else vg x, fun V hV' => ?_⟩
      have lc : leafCount (CExpr.tensor f g) = leafCount f + leafCount g := rfl
      have hf' := Hf V fun x h1 h2 => by
        rw [hV' x h1 (by rw [lc]; omega)]
        exact if_pos h2
      have hg'' := Hg V fun x h1 h2 => by
        rw [hV' x (by omega) (by rw [lc]; omega)]
        exact if_neg (by omega)
      refine ⟨?_, leafSome_append rfl hf'.2.1 hg''.2.1, ?_⟩
      · refine witFacts_tensor (hreaders := hreaders) ρ f g vb tb o y t σ _ V h.1 ?_ ?_
        · rw [flowAt_tensor, ← hlf, List.take_left' rfl]
          exact hf'.1
        · rw [flowAt_tensor, ← hlf, List.drop_left' rfl]
          exact hg''.1
      · intro p l s t' hm k hk m hVm
        simp only [leavesFrom, List.mem_append] at hm
        simp only [letterVals, List.mem_append]
        rcases hm with hm | hm
        · exact Or.inl (hf'.2.2 p l s t' hm k hk m hVm)
        · exact Or.inr (hg''.2.2 p l s t' hm k hk m hVm)
  | .table l₀ s₀ t₀, ρ, vb, tb, o, σ, htyp, hV, hP, hC, hX, h => by
      have hW := witHyps_of_flowHyps (sm := sm) couponLettersL y t (.table l₀ s₀ t₀) ρ vb tb σ htyp hV h
      obtain ⟨v, HW⟩ := exists_witFactsS hsmD y t (.table l₀ s₀ t₀) ρ vb tb o σ _ htyp hP hC hX hW
      refine ⟨v, fun V hV' => ⟨(HW V hV').1, (HW V hV').2, ?_⟩⟩
      intro p l s t' hm k hk m hVm
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      have hc : IsLeafC (CExpr.table (S := R₀.signature) l s t') :=
        ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      have hkI : k < (inLettersC X ws (CExpr.table (S := R₀.signature) l s t')).length := by
        simpa [inLettersC] using hk
      have e2 := (HW V hV').1.2.1 k hkI
      rw [srcMoves_leaf hc] at e2
      have hrs : ((runSrc ws (CExpr.table (S := R₀.signature) l s t') p).getD k letDflt).1 = (p, k) := by
        simp [runSrc, lettersAt, List.getD_eq_getElem?_getD, hk]
      rw [hrs, hVm] at e2
      have hm' := maskS_eq_some e2.symm
      simp only [letterVals, leafVals, List.mem_append, List.mem_map, List.mem_range]
      refine Or.inl ⟨k, by simpa [runSrc, lettersAt] using hk, ?_⟩
      rw [hrs]
      simp [movesPerm] at hm'
      rw [hm'.2]
  | .occ k₀, ρ, vb, tb, o, σ, htyp, hV, hP, hC, hX, h
  | .read k₀, ρ, vb, tb, o, σ, htyp, hV, hP, hC, hX, h => by
      have hW := witHyps_of_flowHyps (sm := sm) couponLettersL y t _ ρ vb tb σ htyp hV h
      obtain ⟨v, HW⟩ := exists_witFactsS hsmD y t _ ρ vb tb o σ _ htyp hP hC hX hW
      exact ⟨v, fun V hV' => ⟨(HW V hV').1, (HW V hV').2, fun p l s t' hm => by simp [leavesFrom] at hm⟩⟩
  | .select k₀, ρ, vb, tb, o, σ, htyp, hV, hP, hC, hX, h
  | .identity k₀, ρ, vb, tb, o, σ, htyp, hV, hP, hC, hX, h
  | .cup k₀, ρ, vb, tb, o, σ, htyp, hV, hP, hC, hX, h
  | .cap k₀, ρ, vb, tb, o, σ, htyp, hV, hP, hC, hX, h => by
      have hW := witHyps_of_flowHyps (sm := sm) couponLettersL y t _ ρ vb tb σ htyp hV h
      obtain ⟨v, HW⟩ := exists_witFactsS hsmD y t _ ρ vb tb o σ _ htyp hP hC hX hW
      exact ⟨v, fun V hV' => ⟨(HW V hV').1, (HW V hV').2, fun p l s t' hm => by simp [leavesFrom] at hm⟩⟩


/-- **The masked positions move along the steps of the chains**, whatever the interfaces (as `witFacts_step`). -/
theorem witFacts_stepG {ρ : H} {c : CExpr R₀.signature} {y t : List (Fin d)} {σ σ' : TSel R₀.readerCount}
    {V : ℕ × ℕ → Option ℕ}
    (h : WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c 0 0 0 y t σ σ' V) :
    ∀ st x x', StepJoins ws passes c st x x' →
      V x' = (V x).map (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st)) := by
  intro st x x' hs
  obtain ⟨-, -, h3, h4, h5, -, -⟩ := h
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, hx, hx'⟩ := hs
      exact h3 i Tl Sr hi k x x' hx hx'
  | cross o j =>
      obtain ⟨l, s, t', hm, hj, hp, rfl, rfl⟩ := hs
      rw [h4 o l s t' hm j hj hp]
      cases V (o, tableCont ws s (portWordAt ws s).length j) <;> rfl
  | read o =>
      obtain ⟨⟨a, hm⟩, rfl, rfl⟩ := hs
      rw [h5 o a (hm.imp id (leavesFrom_mem_of_freeSelects c 0 _))]
      cases V (o, 1) <;> rfl

/-- **A chain of letters with share steps from an unsummed reader of a variable to a source letter of a table carries
the slot of the variable there** (Lemma 14.46): at a compatible reading of a closed compressed
expression typed by letters, whose tables have their values and pass their letters, whose caps read their slots or
have summed letters only and whose crossings pass unsummed letters. -/
theorem letterVals_of_chainS (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadSm sm X ws letterCup c)
    (hX : CrossMask sm X ws passes c) (hin : inLen ws c = 0) (ρ : H) (y t : List (Fin d)) (hR : ReadsRange c y)
    (ht : t.length = nTurns X ws letterCup c)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [])
    {x₀ : ℕ × ℕ} {v : ℕ} (hv : (x₀, v) ∈ varLetters c 0 0) (hu : TgtUnsummed sm X ws c 0 x₀)
    {sc : List (Option FlowStep × Bool)} {o k : ℕ} (hch : LetterChainS sm X ws letterCup passes tabTurns c x₀ sc (o, k))
    {l : ℕ} {s t' : ℕ × Bool} (hm : (o, CExpr.table l s t') ∈ leavesFrom c 0) (hk : k < (portWordAt ws s).length) :
    ((o, k), chainTransportS T code act inProgram outP X ws ρ c y sc (slotVal y v)) ∈
      letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t [] := by
  have hF := LiftedLetters.flowHypsL_self (T := T) (hreaders := hreaders) (code := code) (act := act)
    (inProgram := inProgram) (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL)
    (carries := carries) (tabC := tabC) (tabF := tabF) ρ c hin hR ht hc
  obtain ⟨vv, HW⟩ := exists_witFactsF (sm := sm) (passes := passes) (tabTurns := tabTurns) (tabOrig := tabOrig)
    (tabSteps := tabSteps) couponLettersL hsmD y t c ρ 0 0 0 [] htyp hV hP hC hX hF
  obtain ⟨H1, hL, hS⟩ := HW vv fun _ _ _ => rfl
  have h0 := H1.2.2.2.2.2.1 x₀ v hv hu
  have h1 := chain_someS ρ c y t vv (witFacts_stepG H1) H1.2.2.2.2.2.2 hL sc x₀ (o, k) _ hch h0
  exact hS o l s t' hm k hk _ h1

end Masked

end SymPlGH.Paper.Section14Record
