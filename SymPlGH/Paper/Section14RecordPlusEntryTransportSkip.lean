module

public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs
public import SymPlGH.Even.Direct.Route.RouteTransportCode

/-!
# The transports of `D⁺` keep the selected parts away from their new current (Section 14.10; Lemma 14.37)

The transport coupons of `D⁺` are the transport coupons of the route at their indices in the datum of the expansion.
The typed datum of the expansion has the letters, readers and carriers of the typed datum of the route, and its typed
coupon of a coupon of the route has the words and the entries of the typed coupon of the route
(`plusTD_old_words`, `plusTD_old_table`). So the typed transport of a current through a letter is natural for every
code (`plusTD_codeNatural_old`), carries the code reader of the travelling letter (`plusTD_letterCode_old`) and keeps
the selected parts away from its new current (`plusTD_transport_skip`), as at the
route (`routeTD_transport_skip`).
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
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names

/-! ## The coupons of the route in the datum of the expansion -/

/-- **The coupon of a coupon of the route in the datum of the expansion.** -/
abbrev plusOld (k : Fin (routeDatumAt X R).coupons) : Fin (plusCore X R ex).coupons :=
  EvenDatumCore'.oldIdx (routeDatumAt X R) (plusKeysAt X R ex) (plusWords (routeTable X R) (routeKeyData X R))
    (plusTable (routeTable X R) (routeKeyData X R)) k

theorem plusOld_words (k : Fin (routeDatumAt X R).coupons) :
    (plusCore X R ex).couponWords (plusOld X R ex k) = (routeDatumAt X R).couponWords k :=
  EvenDatumCore'.oldIdx_words _ _ _ _ k

theorem plusOld_table (k : Fin (routeDatumAt X R).coupons) :
    (plusCore X R ex).couponTable (plusOld X R ex k) = (routeDatumAt X R).couponTable k :=
  EvenDatumCore'.oldIdx_table _ _ _ _ k

/-- **The typed coupon of a coupon of the route has the words of the typed coupon of the route.** -/
theorem plusTD_old_words (k : Fin (routeDatumAt X R).coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num (.inl (plusOld X R ex k, ρ))) =
      (routeTD X R).couponWords ((routeTypedCouponsOf X R).num (.inl (k, ρ))) := by
  rw [((plusTypedCouponsOf X R ex).num_spec _).1, ((routeTypedCouponsOf X R).num_spec _).1]
  simp only [typedCouponWords, plusOld_words]

/-- **The typed coupon of a coupon of the route has the entries of the typed coupon of the route.** -/
theorem plusTD_old_table (k : Fin (routeDatumAt X R).coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).couponTable ((plusTypedCouponsOf X R ex).num (.inl (plusOld X R ex k, ρ))) =
      (routeTD X R).couponTable ((routeTypedCouponsOf X R).num (.inl (k, ρ))) := by
  rw [((plusTypedCouponsOf X R ex).num_spec _).2, ((routeTypedCouponsOf X R).num_spec _).2]
  simp only [typedCouponTable, plusOld_table]

/-- A transport matrix is the matrix of its entries. -/
theorem transportMatrix_eq_of_apply {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
    (C : EvenDatumCore K' e names dimOf) (k : Fin C.coupons) {a b d : Fin (2 * names.length)}
    (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a])
    (B : Matrix (WordIdx C.dim [d, a]) (WordIdx C.dim [a, b]) ℂ)
    (hB : ∀ o i, B o i = e (C.couponTable k (idxList C.dim [d, a] o) (idxList C.dim [a, b] i))) :
    C.transportMatrix k hin hout = B := by
  ext o i
  rw [transportMatrix_apply, hB]

section Transfer

attribute [local irreducible] Fintype.card plusCore routeDatumAt

/-- **A typed coupon of a coupon of the route is natural for every code where the typed coupon of the route is.** -/
theorem plusTD_codeNatural_old (k : Fin (routeDatumAt X R).coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (h : (routeTD X R).CodeNatural ((routeTypedCouponsOf X R).num (.inl (k, ρ)))) :
    (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num (.inl (plusOld X R ex k, ρ))) := by
  unfold EvenDatumCore.CodeNatural EvenDatumCore.couponMatrixC at h ⊢
  rw [plusTD_old_table]
  generalize hw : (plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num (.inl (plusOld X R ex k, ρ))) = w
  rw [plusTD_old_words] at hw
  subst hw
  exact h

/-- **A typed coupon of a coupon of the route carries the code reader of its travelling letter where the typed
coupon of the route does.** -/
theorem plusTD_letterCode_old (k : Fin (routeDatumAt X R).coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    {a b d : Fin (2 * (typedNames (ClassVariant D DL DR C) 𝐍).length)}
    (hin : ((plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num (.inl (plusOld X R ex k, ρ)))).1.map
      (plusTD X R ex).lo = [a, b])
    (hout : ((plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num (.inl (plusOld X R ex k, ρ)))).2.map
      (plusTD X R ex).lo = [d, a])
    (hin' : ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num (.inl (k, ρ)))).1.map (routeTD X R).lo =
      [a, b])
    (hout' : ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num (.inl (k, ρ)))).2.map (routeTD X R).lo =
      [d, a])
    (h : (routeTD X R).LetterCode a b d ((routeTD X R).transportMatrix _ hin' hout')) :
    (plusTD X R ex).LetterCode a b d ((plusTD X R ex).transportMatrix _ hin hout) := by
  have hB : ∀ (o : WordIdx (plusTD X R ex).dim [d, a]) (i : WordIdx (plusTD X R ex).dim [a, b]),
      (routeTD X R).transportMatrix ((routeTypedCouponsOf X R).num (.inl (k, ρ))) hin' hout' o i =
      (routeLetters X).K.complexEmbedding
      ((plusTD X R ex).couponTable ((plusTypedCouponsOf X R ex).num (.inl (plusOld X R ex k, ρ)))
        (idxList (plusTD X R ex).dim [d, a] o) (idxList (plusTD X R ex).dim [a, b] i)) := fun o i => by
    refine (transportMatrix_apply (routeTD X R) _ hin' hout' o i).trans ?_
    exact congrArg (routeLetters X).K.complexEmbedding
      (congrFun (congrFun (plusTD_old_table X R ex k ρ) _) _).symm
  rw [transportMatrix_eq_of_apply (plusTD X R ex) _ hin hout _ hB]
  exact h

/-- **The transports of `D⁺` keep the selected parts away from their new current at the typed datum**: the typed transport of every name through every letter at every right lift has the clause
`CouponSwapSkipAt` at its new current, its output port `0`, as at the route (`routeTD_transport_skip`): through an old
letter a bank current travels with the code reader of the letter, every other transport is zero. -/
theorem plusTD_transport_skip (x : Letter) (M : ℕ) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    CouponSwapSkipAt (plusTD_laws X R ex) ((plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
        (.inl (plusOld X R ex ((routeCouponsAt X R).transIdx x M), ρ))))
      ((plusTD X R ex).lo (typedLetter 𝐬 (canonLetter 𝐍 (routeTr (routeKeyData X R) x M, false))
        ((𝐬 (canonLetter 𝐍 x))⁻¹ * ρ))) 0 := by
  have hpos := (routeDatumAt X R).names_pos
  have hfT := plusTD_rangeSection X R ex
  have hidx : (routeCouponsAt X R).transIdx x M = (routeCouponsAt X R).transIdx
      (canonLetter 𝐍 x) (canonName 𝐍 M) := by
    simp only [RouteCoupons.transIdx, canonLetter_idem hpos, canonName_idem hpos]
  by_cases hxo : (canonLetter 𝐍 x).1 ∈ (routeLetters X).oldLetters
  swap
  · refine (plusTD X R ex).couponSwapSkipAt_of_zero hfT (plusTD_laws X R ex) _ (fun o i => ?_) _ 0
    refine (congrFun (congrFun (plusTD_old_table X R ex _ ρ) o) i).trans ?_
    rw [((routeTypedCouponsOf X R).num_spec _).2]
    exact routeTransIdx_zero_of_not_old X R x hxo M o i
  by_cases hMb : canonName 𝐍 M ∈ (routeLetters X).bankLetterList
  swap
  · refine (plusTD X R ex).couponSwapSkipAt_of_zero hfT (plusTD_laws X R ex) _ (fun o i => ?_) _ 0
    refine (congrFun (congrFun (plusTD_old_table X R ex _ ρ) o) i).trans ?_
    rw [((routeTypedCouponsOf X R).num_spec _).2]
    change (routeDatumAt X R).couponTable ((routeCouponsAt X R).transIdx x M) o i = 0
    rw [hidx]
    exact routeTransIdx_zero X R _ hxo _ (by rwa [canonName_idem hpos]) o i
  obtain ⟨sh, A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hMb
  have hMs : canonName 𝐍 M ∈
      EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) sh := ⟨A, hA⟩
  have hMo := routeBankLetter_old X R hMb
  have hN := routeCur_closed X R _ hMb (canonLetter 𝐍 x)
  have hNo := routeBankLetter_old X R hN
  have hs : routeNameSort X (routeTr (routeKeyData X R) (canonLetter 𝐍 x) (canonName 𝐍 M)) =
      routeNameSort X (canonName 𝐍 M) := by
    rw [routeTr_shoreTr X R x hxo M sh hMs hMb,
      routeNameSort_bank X sh ((routeLetters X).shoreTr_mem sh _ _ hMs), routeNameSort_bank X sh hMs]
  have hcd : canonLetter 𝐍 (routeTr (routeKeyData X R) x M, false) =
      (routeTr (routeKeyData X R) (canonLetter 𝐍 x) (canonName 𝐍 M), false) := by
    have htr' : routeTr (routeKeyData X R) x M = routeTr (routeKeyData X R) (canonLetter 𝐍 x) (canonName 𝐍 M) := by
      simp only [routeTr, canonLetter_idem hpos, canonName_idem hpos]
    rw [htr']
    exact Prod.ext (canonName_of_mem (routeNames_old X R _ hNo)) rfl
  rw [hcd, hidx]
  have hw := typedTransport_words (routeCouponsAt X R) (routeTypedCouponsOf X R) (routeNames_old X R _ hxo)
    (routeNames_old X R _ hMo) (routeNames_old X R _ hNo)
    ((routeLetters X).tablePerm_bankLetter X.fixed X.finite hMb)
    ((routeLetters X).tablePerm_bankLetter X.fixed X.finite hN) ρ
  have hwP := (plusTD_old_words X R ex _ ρ).trans hw
  refine (plusTD X R ex).couponSwapSkipAt_transport_of_code hfT (routeLetters X).conj_emb (plusTD_laws X R ex) _ _ _ _
    (by rw [hwP]; rfl) (by rw [hwP]; rfl)
    (routeTD_readerCount_congr X R 𝐟 𝐜 (routeNames_old X R _ hNo) (routeNames_old X R _ hMo) hs _ _)
    (plusTD_codeNatural_old X R ex _ ρ (routeTD_codeNatural_transport X R _ hxo _ hMb ρ)) ?_
  exact plusTD_letterCode_old X R ex _ ρ _ _ (by rw [hw]; rfl) (by rw [hw]; rfl)
    (routeTD_transport_letterCode X R (routeTD_rail_letterCode X R) x hxo M hMb ρ _ _)

end Transfer

end SymPlGH.Paper.Section14Record
