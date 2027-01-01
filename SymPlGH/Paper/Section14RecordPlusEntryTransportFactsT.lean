module

public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs
public import SymPlGH.Paper.Section14RecordPlusEntryTransportStates
public import SymPlGH.Paper.Section14RecordPlusEntryTransportSkip
public import SymPlGH.Paper.Section14RecordPlusEntryEvalKeeps
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTableT
public import SymPlGH.Paper.Section14RecordPlusEntryWalkLaws
public import SymPlGH.Even.Direct.Typed.TypedRouteTableLinks

/-!
# The transports of `D⁺` at the typed datum (Section 14.10; Lemma 14.37)

The transport entries of `D⁺` are the transport reads of the route at its bank currents (`transTable_trGuard`). At the
coupon outputs of `D⁺` off its summed letters (the colours; `plusCouponOutS`):

* a current of a bank is not summed (`plusSm_bank`, `plusSmT_stateCl`), so the letter transports of the states output
  by kind, the swap of the current (`plusCouponOutS_pass`, `plusCouponOutS_stateTpI`, `plusCouponOutS_stateTpT`);
* the typed images of the transport entries keep the selected parts off the colours (`plusTransKeeps`), the typed transports keeping them away from their new current
  (`plusTD_transport_skip`);
* the typed cups of the letters are the cups of the typed letters (`plusHcupT`).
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

/-! ## The currents are not summed -/

/-- **A current of a bank is not a colour** of `D⁺`: the currents are old letters, the colours are not. -/
theorem plusSm_bank {m : ℕ} (hm : m ∈ (routeLetters X).bankLetterList) :
    plusSm X R ex (plusLo X R ex (m, false)) = false := by
  unfold plusSm
  refine decide_eq_false ?_
  rintro ⟨s, c, h⟩
  have hmn : m ∈ 𝐍 := routeNames_old X R _ (routeBankLetter_old X R hm)
  obtain ⟨hsn, hso⟩ := routeStrand_names X R s
  have e1 := (plusCore X R ex).names_nameOf_lo (a := (m, false)) hmn
  have e2 := (plusCore X R ex).names_nameOf_lo (a := colourAt X R s c) hsn
  have h' : nameOf ((plusCore X R ex).lo (m, false)) = nameOf ((plusCore X R ex).lo (colourAt X R s c)) :=
    congrArg nameOf h
  have hms : m = (routeTable X R).L.strand s :=
    e1.symm.trans ((congrArg (fun j => 𝐍[j]) h').trans e2)
  exact hso (hms ▸ routeBankLetter_old X R hm)

/-- **The current of a state is not summed** at the typed datum of `D⁺`. -/
theorem plusSmT_stateCl (M : ℕ) :
    plusSmT X R ex (stateCl (plusTD X R ex) 𝐬 (RouteCurTD X) (routeM₀ X) M) = false := by
  have hc := cur_stateCur (routeM₀_mem X) M
  have e : stateCl (plusTD X R ex) 𝐬 (RouteCurTD X) (routeM₀ X) M =
      (𝐓𝐋𝐔).lo (stateLift 𝐕 M) (plusLo X R ex (stateCur (RouteCurTD X) (routeM₀ X) M, false)) := by
    rw [← lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex)]
    rfl
  rw [e, plusSmT_lo]
  exact plusSm_bank X R ex hc

/-! ## The letter transports of the states output the swap of the current -/

/-- **A passage `[a, b] → [c, a]` of a letter that is not summed outputs by kind** off the colours. -/
theorem plusCouponOutS_pass {k : Fin (plusTDatum X R ex).signature.coupons} {a b c : Fin (plusTDatum X R ex).letters}
    (hin : (plusTDatum X R ex).signature.input k = [a, b]) (hout : (plusTDatum X R ex).signature.output k = [c, a])
    (hc : (plusTDatum X R ex).readerCount c = (plusTDatum X R ex).readerCount b) (hb : plusSmT X R ex b = false)
    (g : (plusTDatum X R ex).Perms) (su : SelWord (plusTDatum X R ex)) :
    plusCouponOutS X R ex k g su = kindOutSel (plusTDatum X R ex) (plusTD_readerCount_posT X R ex)
      ((plusTDatum X R ex).signature.input k) ((plusTDatum X R ex).signature.output k) su := by
  show summedOutSel _ _ _ _ _ su = _
  rw [hin, hout]
  refine summedOutSel_of_not_leak _ _ _ ?_ (mirrorPair_pass _ hc) su
  simp [summedLeak, hb]

/-- **The letter transport at a state outputs the swap of its current.** -/
theorem plusCouponOutS_stateTpI (x : Letter) (M : ℕ) (g : (plusTDatum X R ex).Perms)
    (su : SelWord (plusTDatum X R ex)) :
    plusCouponOutS X R ex (stateTpI (plusTD X R ex) (plusTIdx X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
        (RouteCurTD X) (routeM₀ X) x M) g su =
      swapSel (stateCl (plusTD X R ex) 𝐬 (RouteCurTD X) (routeM₀ X)
        (stateTr (routeKeyData X R) 𝐬 (RouteCurTD X) (routeM₀ X) x M)) su := by
  have hin := stateTpI_input (plusTD X R ex) (plusTIdx X R ex) (plusTIdx_words X R ex) 𝐬 (plusTypedCouponsOf X R ex)
    𝐟 𝐜 (routeCur_perm X R) (routeM₀_mem X) x M
  have hout := stateTpI_output (plusTD X R ex) (plusTIdx X R ex) (plusTIdx_words X R ex) 𝐬
    (plusTypedCouponsOf X R ex) 𝐟 𝐜 (routeCur_perm X R) (routeCur_tr X R) (routeM₀_mem X) x M
  rw [plusCouponOutS_pass X R ex hin hout (plusCurrentCountsT X R ex x M) (plusSmT_stateCl X R ex M) g su]
  exact kindOutSel_of_pass _ _ hin hout (plusCurrentCountsT X R ex x M) su

/-- **The letter transport at a state of a typed letter outputs by kind** off the colours. -/
theorem plusCouponOutS_stateTpT (y : Letter) (N : ℕ) (g : (plusTDatum X R ex).Perms)
    (su : SelWord (plusTDatum X R ex)) :
    plusCouponOutS X R ex (plusStateTpT X R ex y N) g su =
      kindOutSel (plusTDatum X R ex) (plusTD_readerCount_posT X R ex)
        ((plusTDatum X R ex).signature.input (plusStateTpT X R ex y N))
        ((plusTDatum X R ex).signature.output (plusStateTpT X R ex y N)) su :=
  plusCouponOutS_pass X R ex (plusStateTpT_input X R ex y N) (plusStateTpT_output X R ex y N)
    (plusCurrentCountsT X R ex (untypeL y) N) (plusSmT_stateCl X R ex N) g su

/-! ## The transport entries keep the selected parts -/

section Irreducible

attribute [local irreducible] plusCore plusTD

theorem plusTypedImage_coupon :
    (plusTypedImage X R ex).coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (plusTypedCouponsOf X R ex) := rfl

/-- **The typed images of the transport entries of `D⁺` keep the selected parts off the colours**. -/
theorem plusTransKeeps (u v : Word)
    (e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))
    (he : transTable X R ex u v = some e) (ρ : Equiv.Perm 𝐕) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e) :
    KeepsSelS (plusTD_laws X R ex) (plusSmT X R ex) (plusCouponOutS X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e h) := by
  obtain ⟨Y, N, hu, hv, -, hN, hq⟩ := transTable_trGuard X R ex he
  have hu' : u.map (plusLo X R ex) = Y.map (plusCore X R ex).lo ++ [(plusCore X R ex).lo (N, false)] := by
    rw [hu, List.map_append]
    rfl
  have hv' : v.map (plusLo X R ex) =
      (plusCore X R ex).lo (trW (routeTr (routeKeyData X R)) Y N, false) :: Y.map (plusCore X R ex).lo := by
    rw [hv]
    rfl
  have hU' := untwisted_of_heq hu' hv' hq h
  refine keepsSelS_of_heq (by rw [hu']) (by rw [hv']) (heq_typedImage (plusTypedImage X R ex) ρ hu' hv' hq h hU') ?_
  exact keepsSelS_typedImage_readI (plusTD X R ex) (plusTIdx X R ex) (plusTIdx_words X R ex) 𝐬
    (plusTypedCouponsOf X R ex) 𝐟 𝐜 (routeCur_perm X R) (routeCur_tr X R) (routeM₀_mem X) (plusTypedImage X R ex) (plusTypedImage_coupon X R ex)
    (plusCouponOutS_letters X R ex) (plusSmT X R ex) (plusCurrentCountsT X R ex) (plusCouponOutS_stateTpI X R ex)
    (fun x M ρ' => plusTD_transport_skip X R ex x M ρ') Y N hN ρ hU'

end Irreducible

/-! ## The cups of the typed letters -/

section CupImage

attribute [local irreducible] plusCore plusTD

/-- **The typed coupon of the cup of a letter is the cup of its typed letter.** -/
theorem plusHcupT (ρ : Equiv.Perm 𝐕) (a : Letter) :
    (plusTypedImage X R ex).coupon ρ (datumCup (plusRD X R ex) (plusLo X R ex a)) =
      datumCup (plusTDatum X R ex) ((plusTD X R ex).lo (routeTypedLetter 𝐍 (routePerm X) a ρ)) :=
  routeTypedCoupon_cup_lo (plusTypedCouponsOf X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a

end CupImage

end SymPlGH.Paper.Section14Record
