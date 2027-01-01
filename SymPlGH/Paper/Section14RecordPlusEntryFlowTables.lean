module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterHyps
public import SymPlGH.Paper.Section14RecordPlusEntryTransportFactsS
public import SymPlGH.Paper.Section14RecordPlusEntryEvalStateTr
public import SymPlGH.Even.Direct.Lifted.LiftedTableTransportQ
public import SymPlGH.Even.Direct.Typed.TypedRouteTableLinks
public import SymPlGH.Even.Direct.LabelledTextLifts
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs

/-!
# The tables of `D⁺` along the strands (Section 14.10, Lemma 14.37; Lemma 14.46)

Every entry of the table of `D⁺` is the transport read of a current through a word of old letters, a read crossing at
the strand of its side or a transport at its bank current. At a right lift, at labels read from its slots, its output
is the new current at its one slot, then the travelling letters at their positions in the source
(`liftEntry_transportRead`). So the tables of `D⁺` have the values, the passes and the links asked by the flow of the
turn slots, with the origins `turn 0`, then the travelling letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The output of an entry whose typed image is a transport read -/

section Core

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
      T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
  (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
  (couponLettersT : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOutT k g su).letters = RT.signature.output k)
  {lo : ℕ → Letter → Fin RT.letters} {cl : ℕ → Fin RT.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin RT.signature.coupons}
  {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ M, RT.NaturalCoupon laws (tp x M))
  (keeps : TransportKeepsS couponOutT lo cl tp)

include couponLettersT natural keeps in
/-- **The output of a transport read relative to its current at labels reading a tuple**: the tuple is one slot, the
output reads the new current at it and the travelling letters at their positions in the input. -/
theorem transportReadS_out_of_heq {d : ℕ} (τ : List (Fin d)) (Y : Word) (N : ℕ) (hY : ∀ x ∈ Y, Q x) :
    ∀ {u' v' : List (Fin RT.letters)}, u' = foldWord lo tr Y N ++ [cl N] →
      v' = cl (trW tr Y N) :: foldWord lo tr Y N → ∀ (e' : OExpr RT.signature u' v'),
      HEq e' (transportReadS lo cl tr tp tin tout Y N) → ∀ ℓT, RT.ConsistentNode laws e' ℓT →
      readVals e' ℓT = τ.map Fin.val → ∀ z : SelWord RT, z.letters = u' →
      τ.length = 1 ∧ RT.posOf (outSel couponOutT e' ℓT z) 0 = slotVal τ 0 ∧
        ∀ i < Y.length, RT.posOf (outSel couponOutT e' ℓT z) (i + 1) = RT.posOf z i := by
  intro u' v' hu' hv' e' h' ℓT hc hv z hz
  subst hu' hv'
  obtain rfl := eq_of_heq h'
  have hrv := readVals_transportReadS_single_of (laws := laws) (lo := lo) (cl := cl) (tr := tr) (tin := tin)
    (tout := tout) natural Y N hY ℓT
  rw [hrv] at hv
  obtain ⟨j, rfl⟩ : ∃ j, τ = [j] := by
    have hl := congrArg List.length hv
    rcases τ with _ | ⟨j, _ | ⟨k, rest⟩⟩
    · simp at hl
    · exact ⟨j, rfl⟩
    · simp at hl
  obtain ⟨h0, hS⟩ := posOf_outSel_transportReadS_of couponLettersT natural keeps Y N hY j ℓT hc (hrv.trans hv) z hz
  refine ⟨rfl, by rw [h0]; simp [slotVal], fun i hi => hS i (by rw [length_foldWord]; exact hi)⟩

include hco couponLettersL couponLettersT natural keeps in
/-- **The output of an entry whose typed image is a transport read, at the labels read from its slots**: the slots are one slot, the output carries the letters of the target,
reads the new current at the slot and the travelling letters at their positions in the source. -/
theorem liftEntry_transportRead (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (hU : Expr.Untwisted T.σ e) (Y : Word) (N : ℕ) (hY : ∀ x ∈ Y, Q x)
    (huT : T.word u (leftLift T.σ u ρ) = foldWord lo tr Y N ++ [cl N])
    (hvT : T.word v (leftLift T.σ v ρ) = cl (trW tr Y N) :: foldWord lo tr Y N)
    (hT : HEq (LiftedLetters.typedImage I ρ e hU) (transportReadS lo cl tr tp tin tout Y N))
    {d : ℕ} (τ : List (Fin d)) (ℓ : Expr.Labels RT.Perms R₀.readerCount e)
    (hℓ : T.liftSlotLabels I laws hreaders ρ e hU τ = some ℓ) (σ : TSel R₀.readerCount) (hσ : TSel.letters σ = u) :
    τ.length = 1 ∧ TSel.letters (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ σ) = v ∧
      (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ σ).pos 0 = slotVal τ 0 ∧
      ∀ i < Y.length, (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ σ).pos (i + 1) = σ.pos i := by
  unfold LiftedLetters.liftSlotLabels at hℓ
  obtain ⟨ℓT, hT1, rfl⟩ := Option.map_eq_some_iff.mp hℓ
  obtain ⟨hc, hv⟩ := slotLabels_spec (laws := laws) hT1
  have hout := T.outSel_typedImage R₀.readerCount hreaders I couponOutT couponOutL hco couponLettersL ρ e hU
    ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) σ hσ
  have htl : LiftedLetters.typedLabel I R₀.readerCount hreaders ρ e hU
      ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) = ℓT :=
    Equiv.apply_symm_apply _ _
  rw [htl] at hout
  have hz := T.letters_selWord R₀.readerCount hreaders σ (leftLift T.σ u ρ) hσ
  obtain ⟨h1, h0, hS⟩ := transportReadS_out_of_heq laws couponOutT couponLettersT natural keeps τ Y N hY huT hvT _ hT
    ℓT hc hv _ hz
  have hpos : ∀ k, (T.outSelL R₀.readerCount hreaders couponOutL ρ e
      ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) σ).pos k =
      RT.posOf (outSel couponOutT (LiftedLetters.typedImage I ρ e hU) ℓT
        (T.selWord R₀.readerCount hreaders σ (leftLift T.σ u ρ))) k := by
    intro k
    rw [hout, T.posOf_selWord R₀.readerCount hreaders]
  refine ⟨h1, T.letters_outSelL couponLettersL ρ e _ σ hσ, by rw [hpos, h0], fun i hi => ?_⟩
  rw [hpos, hS i hi, T.posOf_selWord R₀.readerCount hreaders]

end Core


/-! ## The data of the tables along the strands -/

section Data

/-- **The origins at the output of a table of `D⁺`**: the new current is read at the slot `0`, then the travelling
letters come from the letters of the source before its current. -/
def plusTabOrig (ws : WordProgram) (_l : ℕ) (_s t : ℕ × Bool) : List PosSrc :=
  .turn 0 :: (List.range ((portWordAt ws t).length - 1)).map PosSrc.inp

/-- **The links of a table of `D⁺`**: none. -/
def plusTabSteps (_l : ℕ) (_s _t : ℕ × Bool) : List (PosSrc × PosSrc) := []

/-- **The letters that a table of `D⁺` passes**: a travelling letter `j ≥ 1` of the target, continuing the letter
`j - 1` of the source. -/
def plusPasses (ws : WordProgram) (_l : ℕ) (s _t : ℕ × Bool) (j : ℕ) : Prop :=
  0 < j ∧ tableCont ws s (portWordAt ws s).length j = j - 1

/-- **The turn slots carried by a table of `D⁺`**: its letter `0`, the new current, carries its slot `0`. -/
def plusTabTurns (_l : ℕ) (_s _t : ℕ × Bool) : List (ℕ × ℕ) := [(0, 0)]

theorem plusTabOrig_zero (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) :
    (plusTabOrig ws l s t).getD 0 .occOut = .turn 0 := rfl

theorem plusTabOrig_succ (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) {k : ℕ}
    (hk : k < (portWordAt ws t).length - 1) : (plusTabOrig ws l s t).getD (k + 1) .occOut = .inp k := by
  simp [plusTabOrig, List.getD_eq_getElem?_getD, hk]

end Data

/-! ## Expansions are typed by letters -/

theorem letTyped_of_expandVars {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
    (ws : WordProgram) : ∀ (c : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → LetTyped X ws c
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .table _ _ _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .comp f g, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨letTyped_of_expandVars X ws f hf, letTyped_of_expandVars X ws g hg,
        (outLettersC_spec X ws f hf).symm.trans (EvenProg.inLettersC_spec X ws g hg)⟩
  | .tensor f g, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨letTyped_of_expandVars X ws f hf, letTyped_of_expandVars X ws g hg⟩


/-! ## The tables of `D⁺` -/

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-- **The letter transports at the states of `D⁺` are natural at the old letters.** -/
theorem plusStateTpI_natural : ∀ x : Letter, x.1 ∈ (routeTable X R).oldLetters → ∀ M,
    (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex)
      (stateTpI (plusTD X R ex) (plusTIdxS X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜 (plusCurS X R) (routeM₀ X) x M) :=
  fun x hx M => (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _
    (plusTD_codeNatural_stateS X R ex x hx _ (cur_stateCur (plusCurS_m₀ X R) M) _)

/-- **The letter transports at the states of `D⁺` keep the slots of their travelling letters.** -/
theorem plusStateTpI_keeps :
    TransportKeepsS (plusCouponOutS X R ex) (stateLo (plusTD X R ex) 𝐬)
      (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X))
      (stateTpI (plusTD X R ex) (plusTIdxS X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜 (plusCurS X R) (routeM₀ X)) := by
  intro x M g s₀ s₁ _ h₁
  have hin := stateTpI_input (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex)
    𝐟 𝐜 (plusCurS_perm X R) (plusCurS_m₀ X R) x M
  have hout := stateTpI_output (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬
    (plusTypedCouponsOf X R ex) 𝐟 𝐜 (plusCurS_perm X R) (plusCurS_tr X R) (plusCurS_m₀ X R) x M
  have hbc : plusSmT X R ex (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X)
        (stateTr (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X) x M)) =
      plusSmT X R ex (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X) M) := by
    have hm := cur_stateCur (plusCurS_m₀ X R) M
    rw [plusSmT_stateClS, plusSmT_stateClS]
    unfold stateTr
    rw [stateCur_typedName (cur := plusCurS X R) (plusCurS_tr X R _ _ hm)]
    exact plusSm_routeTr X R ex _ hm
  have e := kindOutSel_of_pass (plusTDatum X R ex) (plusTD_readerCount_posT X R ex) hin hout
    (plusCurrentCountsS X R ex x M) [s₀, s₁]
  have h : s₁.2.val < (plusTDatum X R ex).readerCount (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X)
      (stateTr (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X) x M)) :=
    lt_of_lt_of_eq s₁.2.isLt ((congrArg (plusTDatum X R ex).readerCount h₁).trans
      (plusCurrentCountsS X R ex x M).symm)
  exact ⟨⟨_, ⟨s₁.2.val, h⟩⟩, (plusCouponOutS_passS X R ex hin hout (plusCurrentCountsS X R ex x M) hbc g _).trans
    (e.trans (by simp [swapSel, h]))⟩

variable (ws : WordProgram)

/-- **The typed image of an entry of the table of `D⁺` is the transport read of the state of its current.** -/
theorem plusEntry_typed {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusX X R ex).letterOf)
      ((portWordAt ws t).map (plusX X R ex).letterOf)}
    (he : (plusX X R ex).table l (portWordAt ws s) (portWordAt ws t) = some e) (ρ : Equiv.Perm 𝐕)
    (hU : Expr.Untwisted (𝐓𝐋𝐔).σ e) :
    ∃ (Y : Word) (N : ℕ), portWordAt ws s = Y ++ [(N, false)] ∧
      portWordAt ws t = (trW (routeTr (routeKeyData X R)) Y N, false) :: Y ∧
      (∀ y ∈ Y, y.1 ∈ (routeTable X R).oldLetters) ∧
      (𝐓𝐋𝐔).word ((portWordAt ws s).map (plusX X R ex).letterOf)
          (leftLift (𝐓𝐋𝐔).σ ((portWordAt ws s).map (plusX X R ex).letterOf) ρ) =
        foldWord (stateLo (plusTD X R ex) 𝐬) (stateTr (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) Y
          (typedName 𝐕 N ρ) ++ [stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X) (typedName 𝐕 N ρ)] ∧
      (𝐓𝐋𝐔).word ((portWordAt ws t).map (plusX X R ex).letterOf)
          (leftLift (𝐓𝐋𝐔).σ ((portWordAt ws t).map (plusX X R ex).letterOf) ρ) =
        stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X)
            (trW (stateTr (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) Y (typedName 𝐕 N ρ)) ::
          foldWord (stateLo (plusTD X R ex) 𝐬) (stateTr (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) Y
            (typedName 𝐕 N ρ) ∧
      HEq (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e hU)
        (transportReadS (stateLo (plusTD X R ex) 𝐬) (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X))
          (stateTr (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X))
          (stateTpI (plusTD X R ex) (plusTIdxS X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜 (plusCurS X R) (routeM₀ X))
          (stateTpI_input (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex)
            𝐟 𝐜 (plusCurS_perm X R) (plusCurS_m₀ X R))
          (stateTpI_output (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex)
            𝐟 𝐜 (plusCurS_perm X R) (plusCurS_tr X R) (plusCurS_m₀ X R)) Y (typedName 𝐕 N ρ)) := by
  have he' : plusTableT X R ex l (portWordAt ws s) (portWordAt ws t) = some e := he
  obtain ⟨-, Y, N, hu, hv, hY, hN, hq⟩ := plusTableT_trReadS X R ex he'
  have hu' : (portWordAt ws s).map (plusX X R ex).letterOf =
      Y.map (plusCore X R ex).lo ++ [(plusCore X R ex).lo (N, false)] := by
    rw [hu, List.map_append]
    rfl
  have hv' : (portWordAt ws t).map (plusX X R ex).letterOf =
      (plusCore X R ex).lo (trW (routeTr (routeKeyData X R)) Y N, false) :: Y.map (plusCore X R ex).lo := by
    rw [hv]
    rfl
  have hU' := untwisted_of_heq hu' hv' hq hU
  refine ⟨Y, N, hu, hv, hY, ?_, ?_, (heq_typedImage (plusTypedImage X R ex) ρ hu' hv' hq hU hU').trans
    (typedImage_readI (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
      (plusCurS_perm X R) (plusCurS_tr X R) (plusCurS_m₀ X R) (plusTypedImage X R ex) (plusTypedImage_coupon X R ex)
      Y N hN ρ hU')⟩
  · rw [hu']
    exact word_routeFoldIn (plusTD X R ex) 𝐬 𝐟 𝐜 (plusCurS_perm X R) (plusCurS_tr X R) (m₀ := routeM₀ X) Y N hN ρ
  · rw [hv']
    exact word_routeFoldOut (plusTD X R ex) 𝐬 𝐟 𝐜 (plusCurS_perm X R) (plusCurS_tr X R) (m₀ := routeM₀ X) Y N hN ρ

/-- **A table of `D⁺` with an entry has one turn slot.** -/
theorem plus_nTurns_table
    (letterCup : ∀ a : Letter, OExpr (plusRD X R ex).signature [] [(plusX X R ex).letterOf a,
      (plusX X R ex).letterOf (dualLetter a)]) {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusX X R ex).letterOf)
      ((portWordAt ws t).map (plusX X R ex).letterOf)}
    (he : (plusX X R ex).table l (portWordAt ws s) (portWordAt ws t) = some e) :
    nTurns (plusX X R ex) ws letterCup (.table l s t) = 1 := by
  have hU := plusTableT_untwistedT X R ex l _ _ e he
  obtain ⟨Y, N, -, -, hY, huT, hvT, hT⟩ := plusEntry_typed X R ex ws he 1 hU
  have h1 : (readSlots e).length = 1 := by
    have h := congrArg List.length (SymPlGH.Record.Direct.readSlots_typedImage (plusTypedImage X R ex) 1 e hU)
    rw [length_readSlots_of_heq huT hvT hT] at h
    exact h.symm.trans (length_readSlots_transportReadS_of (laws := plusTD_laws X R ex)
      (Q := fun x => x.1 ∈ (routeTable X R).oldLetters) (plusStateTpI_natural X R ex) Y _ hY)
  simp only [nTurns, wordCoords, turnCoords, he]
  exact h1

/-- **The output of a table of `D⁺` at a reading meeting its clause**: its source
is a travelling word followed by a current and its target the new current followed by the word; the reading has one
slot, the output carries the letters of the target, reads the new current at the slot and the travelling letters at
their positions in the source. -/
theorem plusTab_out {d : ℕ} {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusX X R ex).letterOf)
      ((portWordAt ws t).map (plusX X R ex).letterOf)}
    (he : (plusX X R ex).table l (portWordAt ws s) (portWordAt ws t) = some e) (ρ : Equiv.Perm 𝐕)
    (τ : List (Fin d)) (σ : TSel (fun a => (plusRD X R ex).readerCount a))
    (hσ : TSel.letters σ = (portWordAt ws s).map (plusX X R ex).letterOf) (hC : plusTabC X R ex ws l s t ρ τ σ) :
    ∃ (Y : Word) (N : ℕ), portWordAt ws s = Y ++ [(N, false)] ∧
      portWordAt ws t = (trW (routeTr (routeKeyData X R)) Y N, false) :: Y ∧ τ.length = 1 ∧
      TSel.letters (plusTabF X R ex ws l s t ρ τ σ) = (portWordAt ws t).map (plusX X R ex).letterOf ∧
      (plusTabF X R ex ws l s t ρ τ σ).pos 0 = slotVal τ 0 ∧
      ∀ i < Y.length, (plusTabF X R ex ws l s t ρ τ σ).pos (i + 1) = σ.pos i := by
  have hU := plusTableT_untwistedT X R ex l _ _ e he
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (𝐓𝐋𝐔).liftSlotLabels (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) ρ e hU τ =
      some ℓ := by
    unfold plusTabC at hC
    rw [he] at hC
    dsimp only at hC
    split at hC
    · exact Option.isSome_iff_exists.mp hC
    · rename_i hn
      exact absurd hU hn
  have hF : plusTabF X R ex ws l s t ρ τ σ =
      (𝐓𝐋𝐔).outSelL (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝) (plusCouponOutLS X R ex) ρ e ℓ σ := by
    simp only [plusTabF, LiftedLetters.liftTabF, LiftedLetters.liftEntryF, he]
    split
    · rename_i h'
      simp only [hℓ]
      rfl
    · rename_i hn
      exact absurd hU hn
  obtain ⟨Y, N, hu, hv, hY, huT, hvT, hT⟩ := plusEntry_typed X R ex ws he ρ hU
  obtain ⟨h1, hl, h0, hS⟩ := liftEntry_transportRead (𝐓𝐋𝐔) (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝)
    (plusCouponOutS X R ex) (plusCouponOutLS X R ex) (plusCouponOutLS_spec X R ex) (plusCouponOutLS_letters X R ex)
    (plusCouponOutS_letters X R ex) (Q := fun x => x.1 ∈ (routeTable X R).oldLetters) (plusStateTpI_natural X R ex)
    (plusStateTpI_keeps X R ex) ρ e hU Y _ hY huT hvT hT τ ℓ hℓ σ hσ
  rw [hF]
  exact ⟨Y, N, hu, hv, h1, hl, h0, hS⟩

variable (letterCup : ∀ a : Letter, OExpr (plusRD X R ex).signature [] [(plusX X R ex).letterOf a,
  (plusX X R ex).letterOf (dualLetter a)])

/-- **A table of `D⁺` with an entry has the shape of its origins.** -/
theorem plusTableShape {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusX X R ex).letterOf)
      ((portWordAt ws t).map (plusX X R ex).letterOf)}
    (he : (plusX X R ex).table l (portWordAt ws s) (portWordAt ws t) = some e) :
    TableShape (plusX X R ex) ws letterCup (plusTabOrig ws) plusTabSteps l s t := by
  have hn := plus_nTurns_table X R ex ws letterCup he
  obtain ⟨Y, N, hu, hv, -⟩ := plusEntry_typed X R ex ws he 1 (plusTableT_untwistedT X R ex l _ _ e he)
  have hlt : (portWordAt ws t).length = Y.length + 1 := by rw [hv]; simp
  have hls : (portWordAt ws s).length = Y.length + 1 := by rw [hu]; simp
  refine ⟨?_, fun o ho => ?_, fun p hp => by simp [plusTabSteps] at hp⟩
  · simp only [plusTabOrig, List.length_cons, List.length_map, List.length_range]
    omega
  · simp only [plusTabOrig, List.mem_cons, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨j, hj, rfl⟩
    · show 0 < nTurns (plusX X R ex) ws letterCup (.table l s t)
      omega
    · show j < (portWordAt ws s).length
      omega

/-- **A table of `D⁺` with an entry has its values at every lift** (`TableValL`): the new current at its slot, the
travelling letters at their positions in the source. -/
theorem plusTableValL {d : ℕ} {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusX X R ex).letterOf)
      ((portWordAt ws t).map (plusX X R ex).letterOf)}
    (he : (plusX X R ex).table l (portWordAt ws s) (portWordAt ws t) = some e) :
    TableValL (plusX X R ex) ws letterCup (plusTabC X R ex ws (d := d)) (plusTabF X R ex ws) (plusTabOrig ws)
      plusTabSteps l s t := by
  refine ⟨plusTableShape X R ex ws letterCup he, fun ρ τ σ hσ _ hC => ?_⟩
  obtain ⟨Y, N, -, hv, -, hl, h0, hS⟩ := plusTab_out X R ex ws he ρ τ σ hσ hC
  have hlt : (portWordAt ws t).length = Y.length + 1 := by rw [hv]; simp
  refine ⟨hl, fun k hk _ => ?_, fun p hp => by simp [plusTabSteps] at hp⟩
  cases k with
  | zero =>
      rw [plusTabOrig_zero]
      exact h0
  | succ k =>
      rw [plusTabOrig_succ ws l s t (by omega)]
      exact hS k (by omega)

/-- **A table of `D⁺` with an entry passes its travelling letters and carries its slot** (`TablePassL`). -/
theorem plusTablePassL {d : ℕ} {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusX X R ex).letterOf)
      ((portWordAt ws t).map (plusX X R ex).letterOf)}
    (he : (plusX X R ex).table l (portWordAt ws s) (portWordAt ws t) = some e) :
    TablePassL (plusX X R ex) ws letterCup (plusTabC X R ex ws (d := d)) (plusTabF X R ex ws) (plusPasses ws)
      plusTabTurns l s t := by
  intro ρ τ σ hσ _ hC
  have hn := plus_nTurns_table X R ex ws letterCup he
  obtain ⟨Y, N, hu, hv, -, -, h0, hS⟩ := plusTab_out X R ex ws he ρ τ σ hσ hC
  have hlt : (portWordAt ws t).length = Y.length + 1 := by rw [hv]; simp
  have hls : (portWordAt ws s).length = Y.length + 1 := by rw [hu]; simp
  refine ⟨fun j hj hp => ?_, fun p hp => ?_⟩
  · obtain ⟨hj0, hc⟩ := hp
    rw [hc]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel]
    exact hS j' (by omega)
  · simp only [plusTabTurns, List.mem_singleton] at hp
    subst hp
    exact ⟨by omega, by rw [hn]; omega, h0⟩

/-- **A table of `D⁺` with an entry satisfies its links at every lift** (`TableAgreeL`). -/
theorem plusTableAgreeL {d : ℕ} {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X R ex).signature ((portWordAt ws s).map (plusX X R ex).letterOf)
      ((portWordAt ws t).map (plusX X R ex).letterOf)}
    (he : (plusX X R ex).table l (portWordAt ws s) (portWordAt ws t) = some e) :
    LiftedLetters.TableAgreeL (plusX X R ex) ws letterCup (plusTabC X R ex ws (d := d)) (plusTabF X R ex ws)
      (plusTabOrig ws) plusTabSteps l s t := by
  refine ⟨plusTableShape X R ex ws letterCup he, fun ρ τ τ' σ σ' hσ hσ' _ _ hC hC' => ?_⟩
  obtain ⟨Y, N, -, hv, -, hl, h0, hS⟩ := plusTab_out X R ex ws he ρ τ σ hσ hC
  obtain ⟨Y', N', -, hv', -, hl', h0', hS'⟩ := plusTab_out X R ex ws he ρ τ' σ' hσ' hC'
  have hlt : (portWordAt ws t).length = Y.length + 1 := by rw [hv]; simp
  have hlt' : (portWordAt ws t).length = Y'.length + 1 := by rw [hv']; simp
  refine ⟨hl, hl', fun k hk hag => ?_, fun k hk _ hq => ?_, fun p hp => by simp [plusTabSteps] at hp⟩
  · cases k with
    | zero =>
        rw [plusTabOrig_zero] at hag
        exact h0.trans (hag.2.trans h0'.symm)
    | succ k =>
        rw [plusTabOrig_succ ws l s t (by omega)] at hag
        exact (hS k (by omega)).trans (hag.2.trans (hS' k (by omega)).symm)
  · cases k with
    | zero =>
        rw [plusTabOrig_zero]
        exact ⟨PosSrc.noConfusion, h0.symm.trans (hq.trans h0')⟩
    | succ k =>
        rw [plusTabOrig_succ ws l s t (by omega)]
        exact ⟨PosSrc.noConfusion, (hS k (by omega)).symm.trans (hq.trans (hS' k (by omega)))⟩

/-- **The tables of an expansion of `D⁺` have their values at every lift.** -/
theorem plusTablesValL {d : ℕ} : ∀ (c : CExpr (plusRD X R ex).signature)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (plusX X R ex) ws c = some (E, ps) →
    TablesValL (plusX X R ex) ws letterCup (plusTabC X R ex ws (d := d)) (plusTabF X R ex ws) (plusTabOrig ws)
      plusTabSteps c
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .table _ _ _, _, _, h => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      exact plusTableValL X R ex ws letterCup he
  | .comp f g, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨plusTablesValL f hf, plusTablesValL g hg⟩
  | .tensor f g, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨plusTablesValL f hf, plusTablesValL g hg⟩

/-- **The tables of an expansion of `D⁺` pass their travelling letters and carry their slots.** -/
theorem plusTablesPassL {d : ℕ} : ∀ (c : CExpr (plusRD X R ex).signature)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (plusX X R ex) ws c = some (E, ps) →
    TablesPassL (plusX X R ex) ws letterCup (plusTabC X R ex ws (d := d)) (plusTabF X R ex ws) (plusPasses ws)
      plusTabTurns c
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .table _ _ _, _, _, h => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      exact plusTablePassL X R ex ws letterCup he
  | .comp f g, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨plusTablesPassL f hf, plusTablesPassL g hg⟩
  | .tensor f g, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨plusTablesPassL f hf, plusTablesPassL g hg⟩

/-- **The tables of an expansion of `D⁺` satisfy their links at every lift.** -/
theorem plusTablesOKL {d : ℕ} : ∀ (c : CExpr (plusRD X R ex).signature)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (plusX X R ex) ws c = some (E, ps) →
    LiftedLetters.TablesOKL (plusX X R ex) ws letterCup (plusTabC X R ex ws (d := d)) (plusTabF X R ex ws)
      (plusTabOrig ws) plusTabSteps c
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .table _ _ _, _, _, h => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      exact plusTableAgreeL X R ex ws letterCup he
  | .comp f g, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨plusTablesOKL f hf, plusTablesOKL g hg⟩
  | .tensor f g, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨plusTablesOKL f hf, plusTablesOKL g hg⟩

/-- **The caps of `D⁺` whose words have letters read their slots**: every cap is a read cap. -/
theorem plusCapsReadC : ∀ c : CExpr (plusRD X R ex).signature, CapsReadC (plusX X R ex) ws letterCup c
  | .occ _ => trivial
  | .read _ => trivial
  | .select _ => trivial
  | .identity _ => trivial
  | .cup _ => trivial
  | .table _ _ _ => trivial
  | .cap q => fun hne => by
      have hcap : (plusX X R ex).cap (portWordAt ws q) = some (readCap (plusLo X R ex)
          (letterCapOf (R := plusRD X R ex) (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)))
          (portWordAt ws q)) := by
        show some (wordCapAt _ _ (fun _ => false) _) = _
        rw [wordCapAt_of_not_railWord (railWord_noRail _)]
      have hl : ∀ a, readSlots (letterCapOf (R := plusRD X R ex) (plusLo X R ex)
          ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) = [] := fun a => by
        unfold letterCapOf
        simp [readSlots_castSource, readSlots_castTarget, readSlots]
      rw [turnCoords_cap_of (letterCup := letterCup) hcap]
      intro h0
      have := congrArg List.length ((readSlots_readCap_of hl (portWordAt ws q)).symm.trans h0)
      simp only [List.length_map, length_readsSlots, List.length_append, List.length_nil] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
  | .comp f g => ⟨plusCapsReadC f, plusCapsReadC g⟩
  | .tensor f g => ⟨plusCapsReadC f, plusCapsReadC g⟩

/-- **The flow of the turn slots of an expansion of `D⁺` along a family of chains** (Lemma
14.46): at an expansion of `D⁺` with no input letter, the turn tuple of a family of chains of its turn coordinates,
through the passes of the tables of `D⁺` and their slots, is strand-compatible with every text tuple in range of
`Z_*`. -/
theorem plusFlowTurns {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d)
    (act : Equiv.Perm 𝐕 → (plusTDatum X R ex).Perms → (plusTDatum X R ex).Perms)
    (inProgram outP : CExpr (plusRD X R ex).signature → Equiv.Perm 𝐕) (carries : Fin (plusRD X R ex).signature.coupons → Bool)
    (c : CExpr (plusRD X R ex).signature) {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (E, ps)) (hin : inLettersC (plusX X R ex) ws c = [])
    (ρ : Equiv.Perm 𝐕) (Ch : ℕ → ℕ × List (FlowStep × Bool))
    (hCh : ChainsOK (plusX X R ex) ws letterCup (plusPasses ws) plusTabTurns c Ch) :
    FlowTurns (𝐓𝐋𝐔) (𝐡𝐫𝐝) code act inProgram outP (plusX X R ex) ws letterCup (plusCouponOutLS X R ex) carries
      (plusTabC X R ex ws) (plusTabF X R ex ws)
      (flowTurnsC (𝐓𝐋𝐔) code act inProgram outP (plusX X R ex) ws letterCup ρ c Ch) ρ c :=
  flowTurns_of_chains (plusCouponOutLS_letters X R ex) c (letTyped_of_expandVars _ ws c hE)
    (plusTablesValL X R ex ws letterCup c hE) (plusTablesPassL X R ex ws letterCup c hE)
    (plusCapsReadC X R ex ws letterCup c) hin ρ Ch hCh

end Plus

end SymPlGH.Paper.Section14Record
