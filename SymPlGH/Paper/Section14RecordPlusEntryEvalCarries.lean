module

public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Even.Direct.Route.RouteTypedSide

/-!
# The carrying coupons of the typed datum of `D⁺` (Section 14.10, proof of Lemma 14.37)

A coupon of the typed datum of `D⁺` carries positions (`plusCarriesT`) when it is the typed coupon of a carrying
coupon of `D⁺` at some right lift, or the genuine cup of a summed typed letter, or a genuine cap; a retyping carries
none. The typed coupon of a coupon of `D⁺` carries exactly when the coupon does (`plusCarriesT_table`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)
  (cr : Fin (plusRD X R ex).signature.coupons → Bool) (smT : Fin (plusTDatum X R ex).letters → Bool)

/-- **The carrying coupons of the typed datum of `D⁺`**, from the carrying coupons `cr` of `D⁺` and the summed typed
letters `smT`: the typed coupon of a coupon at a right lift carries when the coupon does, a retyping carries none,
the genuine cup of a typed letter carries when the letter is summed, and a genuine cap carries. -/
def plusCarriesT (k : Fin (plusTDatum X R ex).signature.coupons) : Bool :=
  if h₁ : k.val < (plusTD X R ex).coupons then
    match typedCouponOf (plusTD X R ex) (plusTypedCouponsOf X R ex) ⟨k.val, h₁⟩ with
    | .inl (k₀, _) => cr ((plusCore X R ex).tableCoupon (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) k₀)
    | .inr _ => false
  else if h₂ : k.val < (plusTD X R ex).coupons + 2 * (typedNames (ClassVariant D DL DR C)
      (routeKeyData X R).names).length then
    smT (⟨k.val - (plusTD X R ex).coupons, by omega⟩ : Fin (2 * (typedNames (ClassVariant D DL DR C)
      (routeKeyData X R).names).length))
  else true

attribute [local irreducible] plusCore plusTD in
/-- **The typed coupon of a coupon of `D⁺` at a right lift carries exactly when the coupon does.** -/
theorem plusCarriesT_table (k₀ : Fin (plusCore X R ex).coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    plusCarriesT X R ex cr smT ((plusTD X R ex).tableCoupon (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) ((plusTypedCouponsOf X R ex).num (.inl (k₀, ρ)))) =
      cr ((plusCore X R ex).tableCoupon (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) k₀) := by
  have h₁ : (((plusTD X R ex).tableCoupon (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      ((plusTypedCouponsOf X R ex).num (.inl (k₀, ρ)))) : ℕ) < (plusTD X R ex).coupons :=
    ((plusTypedCouponsOf X R ex).num (.inl (k₀, ρ))).isLt
  unfold plusCarriesT
  rw [dite_eq_left h₁]
  have hc : (⟨(((plusTD X R ex).tableCoupon (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      ((plusTypedCouponsOf X R ex).num (.inl (k₀, ρ)))) : ℕ), h₁⟩ : Fin (plusTD X R ex).coupons) =
      (plusTypedCouponsOf X R ex).num (.inl (k₀, ρ)) := rfl
  rw [hc, typedCouponOf_num]

end SymPlGH.Paper.Section14Record
