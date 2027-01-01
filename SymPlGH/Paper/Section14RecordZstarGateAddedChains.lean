module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubStart
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaint

/-!
# Chains of the first filling ending inside a hole (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

Along the public flow a context matches its two fillings. A chain of letters of the first filling from a letter of a
common subterm, or from a letter inside a hole, to a letter inside a hole is a chain with share steps of the second
filling with the same move, from the corresponding letter, or from a corresponding start, to a corresponding start
(`letterChain_splice_hole_end`): the chain is cut where it first leaves the hole of its start, at the letter of the
target of a band (the last letter in the hole when the band leaves through the target of the hole, the first letter
outside it otherwise); both parts reach that letter (`letterChain_splice_start`, the second one taken backwards), and
the private chains are joined there. A chain that stays in the hole of its start is first led out of the hole and back along a
chain from its start leaving the hole.

So the value printed at a leg read backwards of the first filling, the slot of a variable moved along a chain to the
letter of the leg, is the slot of the corresponding private variable moved along a chain with share steps of the
second filling to the letter of the added variable at that leg (`addedChains_ctx`): the hypothesis `hadd` of the gate
of the private expression.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Ends

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin R₀.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx R₀.signature} {ρ : H} {σ : TSel R₀.readerCount}

set_option hygiene false in
local notation "𝐓𝐩" => chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y
set_option hygiene false in
local notation "𝐓𝐪" => chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y'
set_option hygiene false in
local notation "𝐋𝐒" => LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR
set_option hygiene false in
local notation "𝐋𝐎" => LetterChainOK ws passes K.fillL
set_option hygiene false in
local notation "𝛍" => fun (x : ℕ × ℕ) => (K.offMap 0 0 x.1, x.2)

theorem letterChainOK_of_in {In : ℕ × ℕ → Prop} {c : CExpr R₀.signature} :
    ∀ (s : List (FlowStep × Bool)) (u v : ℕ × ℕ), LetterChainIn (ws := ws) (passes := passes) In c u s v →
      LetterChainOK ws passes c u s v
  | [], _, _, h => h
  | (_, true) :: rest, _, _, h => by
      obtain ⟨z, -, hs, hr⟩ := h
      exact ⟨z, hs, letterChainOK_of_in rest z _ hr⟩
  | (_, false) :: rest, _, _, h => by
      obtain ⟨z, -, hs, hr⟩ := h
      exact ⟨z, hs, letterChainOK_of_in rest z _ hr⟩

/-- **Two private chains to one letter, the second taken backwards.** -/
theorem chainS_join {u v z : ℕ × ℕ} {p q : List (Option FlowStep × Bool)} (hp : 𝐋𝐒 u p v) (hq : 𝐋𝐒 z q v) :
    𝐋𝐒 u (p ++ revStepsS q) z ∧ 𝐓𝐪 (p ++ revStepsS q) = (𝐓𝐪 q)⁻¹ * 𝐓𝐪 p := by
  refine ⟨letterChainS_append (sm := sm) (X := X') (ws := ws') (letterCup := letterCup') (passes := passes') (tabTurns := tabTurns') K.fillR p (revStepsS q) u v z hp
    (letterChainS_rev (sm := sm) (X := X') (ws := ws') (letterCup := letterCup') (passes := passes') (tabTurns := tabTurns') q z v hq), ?_⟩
  rw [chainTransportS_append, chainTransportS_revSteps]

/-- **Chains of the first filling ending inside a hole are chains with share steps of the second** (Lemma
14.47): a chain of letters of the first filling to a letter `z` inside a hole is a chain with share steps of
the second filling with the same move to a corresponding start of `z`, from the corresponding letter of its first
letter when that lies in a common subterm, and from a corresponding start of it when it lies inside a hole and a chain from it leaves the hole. -/
theorem letterChain_splice_hole_end (hlo : X'.letterOf = X.letterOf)
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      0 0 0 0 ρ σ)
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    (hfree : ∀ (z : ℕ × ℕ) (a : Fin R₀.letters), K.OffAt 0 z.1 → (z.1, CExpr.select [a]) ∈ freeSelects K.fillL 0 →
      (K.offMap 0 0 z.1, CExpr.select [a]) ∈ freeSelects K.fillR 0)
    (hseg : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        holeBnd ws e oE bu ju = some u → holeBnd ws e oE bv jv = some v →
        holeBnd ws' e' oE' bu ju = some u' → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ s', 𝐋𝐒 u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ * 𝐓𝐪 s' * holeCorr T code act X' ws' ρE e' vbE' y' bu ju =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ * 𝐓𝐩 s * holeCorr T code act X ws ρE e vbE y bu ju)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd ws e oE bv jv = some v → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ u' s', StartCorr u u' ∧ 𝐋𝐒 u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ * 𝐓𝐪 s' =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ * 𝐓𝐩 s)
    {eB eB' : CExpr R₀.signature} {vbB vbB' : ℕ} {ρB : H} {oB oB' : ℕ}
    (hB : CtxHole T X ws K 0 0 ρ 0 0 eB eB' vbB vbB' ρB oB oB') (z : ℕ × ℕ)
    (hz : oB ≤ z.1 ∧ z.1 < oB + leafCount eB) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (h : 𝐋𝐎 x₀ s z) :
    (K.OffAt 0 x₀.1 → ∃ z' s', StartCorr z z' ∧ 𝐋𝐒 (𝛍 x₀) s' z' ∧ 𝐓𝐪 s' = 𝐓𝐩 s) ∧
    (∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      (∃ s₀ w, 𝐋𝐎 x₀ s₀ w ∧ ¬ (oE ≤ w.1 ∧ w.1 < oE + leafCount e)) →
      ∃ x₀' z' s', StartCorr x₀ x₀' ∧ StartCorr z z' ∧ 𝐋𝐒 x₀' s' z' ∧ 𝐓𝐪 s' = 𝐓𝐩 s) := by
  have hrevB : ∀ (w w' : ℕ × ℕ) (q : List (FlowStep × Bool)), 𝐋𝐎 w q z → EndCorr T X ws ws' K ρ w w' →
      ∃ z' p, StartCorr z z' ∧ 𝐋𝐒 z' p w' ∧ 𝐓𝐪 p = (𝐓𝐩 q)⁻¹ := by
    intro w w' q hq hw
    obtain ⟨z', p, hz', hp, hT⟩ := letterChain_splice_start hlo hM hcross hfree hseg StartCorr hsegS hB z hz
      (revSteps q) w w' (letterChainOK_rev passes K.fillL q w z hq) hw
    exact ⟨z', p, hz', hp, by rw [hT, chainTransport_rev]⟩
  refine ⟨fun hx => ?_, fun e e' vbE vbE' ρE oE oE' hH h1 h2 hjoin => ?_⟩
  · obtain ⟨z', p, hz', hp, hT⟩ := hrevB x₀ (𝛍 x₀) s h (Or.inl ⟨hx, rfl⟩)
    refine ⟨z', revStepsS p, hz', letterChainS_rev (sm := sm) (X := X') (ws := ws') (letterCup := letterCup') (passes := passes') (tabTurns := tabTurns') p z' _ hp, ?_⟩
    rw [chainTransportS_revSteps, hT, inv_inv]
  suffices key : ∀ (s₁ : List (FlowStep × Bool)) (v : ℕ × ℕ) (st : FlowStep) (dir : Bool) (w : ℕ × ℕ)
      (s₂ : List (FlowStep × Bool)), (oE ≤ v.1 ∧ v.1 < oE + leafCount e) →
      LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL x₀ s₁ v →
      𝐋𝐎 v [(st, dir)] w → ¬ (oE ≤ w.1 ∧ w.1 < oE + leafCount e) → 𝐋𝐎 w s₂ z →
      ∃ x₀' z' q, StartCorr x₀ x₀' ∧ StartCorr z z' ∧ 𝐋𝐒 x₀' q z' ∧ 𝐓𝐪 q = 𝐓𝐩 (s₁ ++ (st, dir) :: s₂) by
    rcases chainSplitRun' (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) s x₀ z ⟨h1, h2⟩ h with
      hin | ⟨s₁, v, st, dir, w, s₂, rfl, hv, hin, hst, hw, hs₂⟩
    · obtain ⟨s₀, w', hs₀, hw'⟩ := hjoin
      rcases chainSplitRun' (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) s₀ x₀ w' ⟨h1, h2⟩ hs₀ with
        hin₀ | ⟨p, v, st, dir, w, q, -, hv, hp, hst, hw, -⟩
      · exact (hw' (letterChainIn_last s₀ x₀ w' ⟨h1, h2⟩ hin₀)).elim
      · have hb1 : 𝐋𝐎 w [(st, !dir)] v := by
          have := letterChainOK_rev passes K.fillL [(st, dir)] v w hst
          simpa [revSteps] using this
        have hb2 : 𝐋𝐎 v (revSteps p ++ s) z :=
          letterChainOK_append passes K.fillL _ _ v x₀ z (letterChainOK_rev passes K.fillL p x₀ v
            (letterChainOK_of_in p x₀ v hp)) (letterChainOK_of_in s x₀ z hin)
        have hback : 𝐋𝐎 w ((st, !dir) :: (revSteps p ++ s)) z :=
          letterChainOK_append passes K.fillL [(st, !dir)] (revSteps p ++ s) w v z hb1 hb2
        obtain ⟨x₀', z', q', ha, hb, hc, hT⟩ := key p v st dir w _ hv hp hst hw hback
        refine ⟨x₀', z', q', ha, hb, hc, ?_⟩
        rw [hT, show p ++ (st, dir) :: (st, !dir) :: (revSteps p ++ s) =
          p ++ ([(st, dir)] ++ (revSteps [(st, dir)] ++ (revSteps p ++ s))) by simp [revSteps]]
        simp only [chainTransport_append, chainTransport_rev]
        group
    · exact key s₁ v st dir w s₂ hv hin hst hw hs₂
  intro s₁ v st dir w s₂ hv hin hst hw hs₂
  obtain ⟨w₀, hs1, hw₀⟩ : ∃ w₀, (bif dir then StepJoins ws passes K.fillL st v w₀
      else StepJoins ws passes K.fillL st w₀ v) ∧ w₀ = w := by
    cases dir with
    | true => obtain ⟨w₀, h1, h2⟩ := hst; exact ⟨w₀, h1, h2⟩
    | false => obtain ⟨w₀, h1, h2⟩ := hst; exact ⟨w₀, h1, h2⟩
  subst hw₀
  have hwr : w₀.1 < leafCount K.fillL := by
    cases dir with
    | true => exact (stepJoins_range hs1).2
    | false => exact (stepJoins_range hs1).1
  have hband : ∃ i k, st = .band i k := by
    cases st with
    | band i k => exact ⟨i, k, rfl⟩
    | cross o jj =>
        cases dir <;> simp only [cond_true, cond_false] at hs1 <;>
          have := stepJoins_fst_of_not_band hs1 (fun _ _ h => by cases h) <;>
          exact (hw ⟨by omega, by omega⟩).elim
    | read o =>
        cases dir <;> simp only [cond_true, cond_false] at hs1 <;>
          have := stepJoins_fst_of_not_band hs1 (fun _ _ h => by cases h) <;>
          exact (hw ⟨by omega, by omega⟩).elim
  obtain ⟨i, k, rfl⟩ := hband
  have hNI : ∀ (a b : ℕ × ℕ), (a = v ∧ b = w₀ ∨ a = w₀ ∧ b = v) →
      ∀ (e₃ e₃' : CExpr R₀.signature) (vb₃ vb₃' : ℕ) (ρ₃ : H) (o₃ o₃' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e₃ e₃' vb₃ vb₃' ρ₃ o₃ o₃' →
      ¬ (o₃ ≤ a.1 ∧ a.1 < o₃ + leafCount e₃ ∧ o₃ ≤ b.1 ∧ b.1 < o₃ + leafCount e₃) := by
    intro a b hab e₃ e₃' vb₃ vb₃' ρ₃ o₃ o₃' hH₃ hh
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, -, -, -, -, rfl, -⟩ := ctxHole_unique hH hH₃ hv.1 hv.2 hh.1 hh.2.1
      exact hw ⟨hh.2.2.1, hh.2.2.2⟩
    · obtain ⟨rfl, -, -, -, -, rfl, -⟩ := ctxHole_unique hH hH₃ hv.1 hv.2 hh.2.2.1 hh.2.2.2
      exact hw ⟨hh.1, hh.2.1⟩
  cases dir with
  | true =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs1
      obtain ⟨i', Tl', Sr', v'', w'', b1, b2, b3, htc, -⟩ := band_ctx hlo hM 0 0 i Tl Sr k v w₀ hi hT hS
        (hNI v w₀ (Or.inl ⟨rfl, rfl⟩))
      obtain ⟨jv, hbv, hbv'⟩ := htc.2 e e' vbE vbE' ρE oE oE' hH hv.1 hv.2
      have hE : EndCorr T X ws ws' K ρ v v'' := Or.inr ⟨e, e', vbE, vbE', ρE, oE, oE', jv, hH, hbv, hbv'⟩
      obtain ⟨x₀', p₁, hx₀', hp₁, hT₁⟩ := letterChain_splice_start hlo hM hcross hfree hseg StartCorr hsegS hH x₀
        ⟨h1, h2⟩ s₁ v v'' (letterChainOK_of_in s₁ x₀ v hin) hE
      have hq : 𝐋𝐎 v ((FlowStep.band i k, true) :: s₂) z := ⟨w₀, ⟨Tl, Sr, hi, hT, hS⟩, hs₂⟩
      obtain ⟨z', p₂, hz', hp₂, hT₂⟩ := hrevB v v'' _ hq hE
      obtain ⟨hj, hjT⟩ := chainS_join (T := T) (code := code) (act := act) (ρ := ρ) (y' := y') hp₁ hp₂
      refine ⟨x₀', z', _, hx₀', hz', hj, ?_⟩
      rw [hjT, hT₂, hT₁, inv_inv]
      simp only [chainTransport_append]
  | false =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs1
      obtain ⟨i', Tl', Sr', w'', v'', b1, b2, b3, htc, -⟩ := band_ctx hlo hM 0 0 i Tl Sr k w₀ v hi hT hS
        (hNI w₀ v (Or.inr ⟨rfl, rfl⟩))
      have hE : EndCorr T X ws ws' K ρ w₀ w'' := by
        by_cases hwo : K.OffAt 0 w₀.1
        · exact Or.inl ⟨hwo, htc.1 hwo⟩
        · obtain ⟨e₂, e₂', vb₂, vb₂', ρ₂, o₂, o₂', hH₂, h₁, h₂⟩ :=
            (offAt_or_ctxHole K 0 0 ρ 0 0 w₀.1 (Nat.zero_le _) (by simpa using hwr)).resolve_left hwo
          obtain ⟨jw, hbw, hbw'⟩ := htc.2 e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' hH₂ h₁ h₂
          exact Or.inr ⟨e₂, e₂', vb₂, vb₂', ρ₂, o₂, o₂', jw, hH₂, hbw, hbw'⟩
      have hq₁ : 𝐋𝐎 x₀ (s₁ ++ [(FlowStep.band i k, false)]) w₀ :=
        letterChainOK_append passes K.fillL s₁ _ x₀ v w₀ (letterChainOK_of_in s₁ x₀ v hin)
          ⟨w₀, ⟨Tl, Sr, hi, hT, hS⟩, rfl⟩
      obtain ⟨x₀', p₁, hx₀', hp₁, hT₁⟩ := letterChain_splice_start hlo hM hcross hfree hseg StartCorr hsegS hH x₀
        ⟨h1, h2⟩ _ w₀ w'' hq₁ hE
      obtain ⟨z', p₂, hz', hp₂, hT₂⟩ := hrevB w₀ w'' s₂ hs₂ hE
      obtain ⟨hj, hjT⟩ := chainS_join (T := T) (code := code) (act := act) (ρ := ρ) (y' := y') hp₁ hp₂
      refine ⟨x₀', z', _, hx₀', hz', hj, ?_⟩
      rw [hjT, hT₂, hT₁, inv_inv, show s₁ ++ (FlowStep.band i k, false) :: s₂ =
        (s₁ ++ [(FlowStep.band i k, false)]) ++ s₂ by simp]
      simp only [chainTransport_append, mul_assoc]

/-- **The values printed at the legs read backwards are carried to the added variables** (Lemmas 14.46 and
14.47): when the value `pv k` printed at the leg `k` read backwards (letter `bwd k`) is the slot
of a variable of the first filling moved along a chain of letters to the letter of the leg, the value `w[j]` at an
added variable `j` of the sources `src` is the value printed at the leg of its rank `rk j`, whose letter lies inside a
hole with every corresponding start a letter of `j`, and every variable of the first filling has a kept private
variable carrying its label, with its letter in a common subterm or, inside a hole, with a chain from its letter leaving the hole and every
corresponding start of its letter a letter of it, then every added variable is reached from a kept variable by a chain with share steps of the second
filling moving its slot to `w[j]`. -/
theorem addedChains_ctx (hlo : X'.letterOf = X.letterOf)
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      0 0 0 0 ρ σ)
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    (hfree : ∀ (z : ℕ × ℕ) (a : Fin R₀.letters), K.OffAt 0 z.1 → (z.1, CExpr.select [a]) ∈ freeSelects K.fillL 0 →
      (K.offMap 0 0 z.1, CExpr.select [a]) ∈ freeSelects K.fillR 0)
    (hseg : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        holeBnd ws e oE bu ju = some u → holeBnd ws e oE bv jv = some v →
        holeBnd ws' e' oE' bu ju = some u' → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ s', 𝐋𝐒 u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ * 𝐓𝐪 s' * holeCorr T code act X' ws' ρE e' vbE' y' bu ju =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ * 𝐓𝐩 s * holeCorr T code act X ws ρE e vbE y bu ju)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd ws e oE bv jv = some v → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ u' s', StartCorr u u' ∧ 𝐋𝐒 u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ * 𝐓𝐪 s' =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ * 𝐓𝐩 s)
    (src : List (Option ℕ)) (w : List (Fin d)) (nb : ℕ) (bwd : ℕ → ℕ × ℕ) (pv : ℕ → Fin d) (rk : ℕ → ℕ)
    (hP : ∀ k < nb, ∃ (s : List (FlowStep × Bool)) (x₀ : ℕ × ℕ) (i : ℕ), (x₀, i) ∈ varLetters K.fillL 0 0 ∧
      𝐋𝐎 x₀ s (bwd k) ∧ (pv k).val = 𝐓𝐩 s (slotVal y i))
    (hw : ∀ j, src[j]? = some none → w[j]? = some (pv (rk j)))
    (hend : ∀ j, (∃ x, (x, j) ∈ varLetters K.fillR 0 0) → src[j]? = some none → rk j < nb ∧
      ∃ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
        CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' ∧ oE ≤ (bwd (rk j)).1 ∧
        (bwd (rk j)).1 < oE + leafCount e ∧ ∀ z', StartCorr (bwd (rk j)) z' → (z', j) ∈ varLetters K.fillR 0 0)
    (hoff : ∀ (x₀ : ℕ × ℕ) (i : ℕ), K.OffAt 0 x₀.1 → (x₀, i) ∈ varLetters K.fillL 0 0 →
      src[K.varMap 0 0 0 x₀.1 i]? ≠ some none ∧ y'[K.varMap 0 0 0 x₀.1 i]? = y[i]?)
    (hstart : ∀ (x₀ : ℕ × ℕ) (i : ℕ) (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      (x₀, i) ∈ varLetters K.fillL 0 0 → (∃ s₀ w, 𝐋𝐎 x₀ s₀ w ∧ ¬ (oE ≤ w.1 ∧ w.1 < oE + leafCount e)) ∧
      ∃ j₀, src[j₀]? ≠ some none ∧ y'[j₀]? = y[i]? ∧
        ∀ u', StartCorr x₀ u' → (u', j₀) ∈ varLetters K.fillR 0 0) :
    ∀ j, (∃ x, (x, j) ∈ varLetters K.fillR 0 0) → src[j]? = some none →
      ∃ (j₀ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)),
        src[j₀]? ≠ some none ∧ (x₀, j₀) ∈ varLetters K.fillR 0 0 ∧ 𝐋𝐒 x₀ s x₁ ∧ (x₁, j) ∈ varLetters K.fillR 0 0 ∧
        (w[j]?).map Fin.val = some (𝐓𝐪 s (slotVal y' j₀)) := by
  intro j hj hsj
  obtain ⟨hk, e, e', vbE, vbE', ρE, oE, oE', hB, hz1, hz2, hzj⟩ := hend j hj hsj
  obtain ⟨s, x₀, i, hx₀, hs, hpv⟩ := hP (rk j) hk
  have hval : (w[j]?).map Fin.val = some (𝐓𝐩 s (slotVal y i)) := by rw [hw j hsj, ← hpv]; rfl
  have hsplice := letterChain_splice_hole_end hlo hM hcross hfree hseg StartCorr hsegS hB (bwd (rk j))
    ⟨hz1, hz2⟩ x₀ s hs
  have hb := varLetters_bounds_gen K.fillL 0 0 x₀ i hx₀
  rcases offAt_or_ctxHole K 0 0 ρ 0 0 x₀.1 (Nat.zero_le _) (by simpa using hb.2.1) with hxo |
    ⟨eA, eA', vbA, vbA', ρA, oA, oA', hA, h1, h2⟩
  · obtain ⟨z', s', hz', hs', hT⟩ := hsplice.1 hxo
    obtain ⟨hk₀, hy₀⟩ := hoff x₀ i hxo hx₀
    refine ⟨_, _, z', s', hk₀, varLetters_ctx K 0 0 0 0 x₀ i hxo hx₀, hs', hzj z' hz', ?_⟩
    rw [hval, hT]
    unfold slotVal
    rw [hy₀]
  · obtain ⟨hjo, j₀, hk₀, hy₀, hv₀⟩ := hstart x₀ i eA eA' vbA vbA' ρA oA oA' hA h1 h2 hx₀
    obtain ⟨x₀', z', s', hx₀', hz', hs', hT⟩ := hsplice.2 eA eA' vbA vbA' ρA oA oA' hA h1 h2 hjo
    refine ⟨j₀, x₀', z', s', hk₀, hv₀ x₀' hx₀', hs', hzj z' hz', ?_⟩
    rw [hval, hT]
    unfold slotVal
    rw [hy₀]

end Ends

end SymPlGH.Paper.Section14Record
