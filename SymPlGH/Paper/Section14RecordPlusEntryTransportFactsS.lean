module

public import SymPlGH.Paper.Section14RecordPlusEntryStrandFolds
public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs

/-!
# The facts of the typed datum of `D⁺` asked by the walk of the entries (Section 14.10; Lemma 14.37)

The transports of the walk on `D⁺` are the transports of the states of the currents of `D⁺`, the bank letters and the
strands (`plusCurS`, `plusStateTpS`): every entry of the table, a read crossing or a transport entry, is a transport
read of the family (`plusTransportNodeTS`). A current and the current after a transition are both bank letters or both
the same strand: they have as many readers (`plusCurrentCountsS`) and are both summed or both not
(`plusSmT_stateClS_tr`), so the coupon outputs off the colours output the letter transports of the states by kind
(`plusCouponOutS_stateTpS`) and keep the slots of the travelling letters (`plusTransportKeepsS`). With them the facts of
the typed datum asked by the walk (`plusTransportFactsT`, `PlusTransportFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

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
local notation "𝐍" => (routeKeyData X R).names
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
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

/-! ## The currents of the states -/

/-- A current of `D⁺` is a name. -/
theorem plusCurS_name {m : ℕ} (hm : plusCurS X R m) : m ∈ 𝐍 := by
  rcases plusCurS_cases X R hm with hb | ⟨s, rfl⟩
  · exact routeNames_old X R _ (routeBankLetter_old X R hb)
  · exact (routeStrand_names X R s).1

/-- **The current of a state is summed exactly when the current is.** -/
theorem plusSmT_stateClS (M : ℕ) :
    plusSmT X R ex (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X) M) =
      plusSm X R ex (plusLo X R ex (stateCur (plusCurS X R) (routeM₀ X) M, false)) := by
  have e : stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X) M =
      (𝐓𝐋𝐔).lo (stateLift 𝐕 M) (plusLo X R ex (stateCur (plusCurS X R) (routeM₀ X) M, false)) := by
    rw [← lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)]
    rfl
  rw [e, plusSmT_lo]

/-- **A transition keeps a current summed or not**: a bank letter stays a bank letter, a strand stays. -/
theorem plusSm_routeTr (x : Letter) {m : ℕ} (hm : plusCurS X R m) :
    plusSm X R ex (plusLo X R ex (routeTr (routeKeyData X R) x m, false)) = plusSm X R ex (plusLo X R ex (m, false)) := by
  rcases plusCurS_cases X R hm with hb | ⟨s, rfl⟩
  · rw [plusSm_bank X R ex hb, plusSm_bank X R ex (routeCur_closed X R m hb x)]
  · rw [routeTr_strand]

theorem plusSmT_stateClS_tr (y : Letter) (N : ℕ) :
    plusSmT X R ex (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X)
        (stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X) y N)) =
      plusSmT X R ex (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X) N) := by
  have hm := cur_stateCur (plusCurS_m₀ X R) N
  rw [plusSmT_stateClS, plusSmT_stateClS]
  unfold stateTrT stateTr
  rw [stateCur_typedName (cur := plusCurS X R) (plusCurS_tr X R _ _ hm)]
  exact plusSm_routeTr X R ex _ hm

/-- **The current of a state and the current after a transition have the same number of readers**, at the currents
of `D⁺`. -/
theorem plusCurrentCountsS :
    CurrentCounts (R := plusTDatum X R ex) (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X))
      (stateTr (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) := by
  intro x N
  have hm := cur_stateCur (plusCurS_m₀ X R) N
  have hm' := plusCurS_tr X R x _ hm
  have hc₁ : canonLetter 𝐍 (routeTr (routeKeyData X R) x (stateCur (plusCurS X R) (routeM₀ X) N), false) =
      (routeTr (routeKeyData X R) x (stateCur (plusCurS X R) (routeM₀ X) N), false) :=
    Prod.ext (canonName_of_mem (plusCurS_name X R hm')) rfl
  have hc₂ : canonLetter 𝐍 (stateCur (plusCurS X R) (routeM₀ X) N, false) =
      (stateCur (plusCurS X R) (routeM₀ X) N, false) :=
    Prod.ext (canonName_of_mem (plusCurS_name X R hm)) rfl
  unfold stateCl stateTr
  rw [stateCur_typedName (cur := plusCurS X R) hm', stateLift_typedName, hc₁, hc₂]
  refine plusTD_readerCount_congr X R ex (plusCurS_name X R hm') (plusCurS_name X R hm) ?_ _ _
  rcases plusCurS_cases X R hm with hb | ⟨s, hs⟩
  · exact routeNameSort_routeTr X R x hb
  · show routeNameSort X (routeTr (routeKeyData X R) x (stateCur (plusCurS X R) (routeM₀ X) N)) =
      routeNameSort X (stateCur (plusCurS X R) (routeM₀ X) N)
    rw [hs, routeTr_strand]

/-! ## The letter transports of the states output by kind -/

/-- **A passage `[a, b] → [c, a]` whose new letter is summed exactly when the old is outputs by kind** off the
colours. -/
theorem plusCouponOutS_passS {k : Fin (plusTDatum X R ex).signature.coupons} {a b c : Fin (plusTDatum X R ex).letters}
    (hin : (plusTDatum X R ex).signature.input k = [a, b]) (hout : (plusTDatum X R ex).signature.output k = [c, a])
    (hc : (plusTDatum X R ex).readerCount c = (plusTDatum X R ex).readerCount b)
    (hbc : plusSmT X R ex c = plusSmT X R ex b) (g : (plusTDatum X R ex).Perms) (su : SelWord (plusTDatum X R ex)) :
    plusCouponOutS X R ex k g su = kindOutSel (plusTDatum X R ex) (plusTD_readerCount_posT X R ex)
      ((plusTDatum X R ex).signature.input k) ((plusTDatum X R ex).signature.output k) su := by
  show summedOutSel _ _ _ _ _ su = _
  rw [hin, hout]
  refine summedOutSel_of_not_leak _ _ _ ?_ (mirrorPair_pass _ hc) su
  simp [summedLeak, hbc]

/-- **The letter transport at a state of a typed letter outputs by kind** off the colours, at the currents of
`D⁺`. -/
theorem plusCouponOutS_stateTpS (y : Letter) (N : ℕ) (g : (plusTDatum X R ex).Perms)
    (su : SelWord (plusTDatum X R ex)) :
    plusCouponOutS X R ex (plusStateTpS X R ex y N) g su =
      kindOutSel (plusTDatum X R ex) (plusTD_readerCount_posT X R ex)
        ((plusTDatum X R ex).signature.input (plusStateTpS X R ex y N))
        ((plusTDatum X R ex).signature.output (plusStateTpS X R ex y N)) su :=
  plusCouponOutS_passS X R ex (plusStateTpS_input X R ex y N) (plusStateTpS_output X R ex y N)
    (plusCurrentCountsS X R ex (untypeL y) N) (plusSmT_stateClS_tr X R ex y N) g su

/-- **The coupon outputs off the colours keep the slots of the travelling letters** at the letter transports of the
states: the slot of the current at the new current, then the travelling letter at its slot. -/
theorem plusTransportKeepsS :
    TransportKeepsS (plusCouponOutS X R ex) (stateLoT (plusTD X R ex) 𝐬)
      (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X)) (plusStateTpS X R ex) := by
  intro y M g s₀ s₁ _ h₁
  have e := kindOutSel_of_pass (plusTDatum X R ex) (plusTD_readerCount_posT X R ex) (plusStateTpS_input X R ex y M)
    (plusStateTpS_output X R ex y M) (plusCurrentCountsS X R ex (untypeL y) M) [s₀, s₁]
  have h : s₁.2.val < (plusTDatum X R ex).readerCount (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X)
      (stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X) y M)) :=
    lt_of_lt_of_eq s₁.2.isLt ((congrArg (plusTDatum X R ex).readerCount h₁).trans
      (plusCurrentCountsS X R ex (untypeL y) M).symm)
  exact ⟨⟨_, ⟨s₁.2.val, h⟩⟩, (plusCouponOutS_stateTpS X R ex y M g _).trans (e.trans (by simp [swapSel, h]))⟩

/-! ## The facts of the typed datum asked by the walk -/

/-- **The facts of the typed datum of `D⁺` asked by the walk of the entries** (Lemma 14.37), at the coupon outputs off the colours and the transports of the states of the currents of
`D⁺`, at every word program and every typed decorated program. -/
def plusTransportFactsT (ws : WordProgram) (PT : DecoProgram) :
    PlusTransportFacts (laws := plusTD_laws X R ex) (T := 𝐓𝐋𝐔) (readers := fun a => (plusRD X R ex).readerCount a)
      (hreaders := 𝐡𝐫𝐝) (act := 𝐚𝐜𝐭) (PT := PT)
      (I := plusTypedImage X R ex) (lo₀ := plusLo X R ex) (table₀ := plusTableT X R ex) (ws := ws)
      (couponOut := plusCouponOutS X R ex) (cl := stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X))
      (tr := stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) (trLabel := plusTrLabel X R)
      (couponOutL := plusCouponOutLS X R ex) (A := plusTwist X R ex) (lo' := (plusTD X R ex).lo)
      (tl := routeTypedLetter 𝐍 (routePerm X)) where
  hd' := (plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)
  hlo := lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)
  hmate := routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)
    (tablePerm_dual D DL DR C X.fixed X.finite)
  hdual := routeTypedLetter_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)
    (tablePerm_dual D DL DR C X.fixed X.finite)
  hcup := plusHcupT X R ex
  couponLetters := plusCouponOutS_letters X R ex
  hco := plusCouponOutLS_spec X R ex
  hcoL := plusCouponOutLS_letters X R ex
  hA1 := plusTwist_unit X R ex
  hact := fun g => copySlotConj_one _ _ g
  htabU := plusTableT_untwistedT X R ex
  forcedT := fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage (plusTypedImage X R ex) (plusTD_laws X R ex)
    (plusTwist X R ex) (plusTwist_unit X R ex) ρ e hU (plusTableT_forcedRByT X R ex l u v e he)
  lo := stateLoT (plusTD X R ex) 𝐬
  tp := plusStateTpS X R ex
  tin := plusStateTpS_input X R ex
  tout := plusStateTpS_output X R ex
  capG := stateCapG (plusTD X R ex) 𝐬 𝐟 𝐜 (cur := plusCurS X R) (m₀ := routeM₀ X)
    (tablePerm_dual D DL DR C X.fixed X.finite)
  Q := fun y => ∃ x : Letter, x.1 ∈ (routeTable X R).oldLetters ∧ untypeL y = canonLetter 𝐍 x
  natural := plusStateTpS_natural X R ex
  keeps := plusTransportKeepsS X R ex
  htrans := fun s t e he ρ hU i fb hpw =>
    plusTransportNodeTS X R ex (plusTypedImage X R ex) (plusTypedImage_coupon X R ex) ws PT s t e he ρ hU i fb hpw

end SymPlGH.Paper.Section14Record
