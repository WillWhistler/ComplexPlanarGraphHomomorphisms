module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalCarries
public import SymPlGH.Paper.Section14RecordPlusEntryLive
public import SymPlGH.Paper.Section14RecordPlusEntryVisitedLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift
public import SymPlGH.Even.Direct.Typed.TypedSelections
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLetters

/-!
# The carrying coupons of the typed datum of `D⁺` keep the selected parts on the line letters (Lemma 14.37)

A coupon of the typed datum of `D⁺` carrying positions (`plusCarriesT`) outputs summed letters only
(`plusCarriesT_summed`): the typed coupon of a carrying coupon of `D⁺` outputs the lifts of its summed output letters,
the genuine cup of a summed typed letter outputs it and its dual, and a genuine cap outputs nothing. No line letter is
summed (`plusSmT_of_isLine`): every typed letter is a lift of its untyped letter, and the lifts of the colours are no
lines. So the coupon outputs off the summed letters keep the selected parts at the carrying coupons with line outputs
(`plusCouponSelT`, the hypothesis `couponSel` of the data of an entry at a tuple).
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
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
  X).K.K)
  (routePerm X) (plusCore X R ex)

/-- **Every typed letter of `D⁺` is a lift of its untyped letter.** -/
theorem plus_exists_lift (b : Fin (plusTDatum X R ex).letters) :
    ∃ l, b = (𝐓𝐋𝐔).lo l (routeUntyped X R b) :=
  routeLifted_lo_untyped (C := plusTD X R ex) (C₀ := plusCore X R ex) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (routeNames_nodup X R) b

/-- **No line letter of the typed datum of `D⁺` is summed**: the lifts of the colours are no lines. -/
theorem plusSmT_of_isLine (b : Fin (plusTDatum X R ex).letters) (hb : (plusML X R ex).isLine b) :
    plusSmT X R ex b = false := by
  cases h : plusSmT X R ex b with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨l, hl⟩ := plus_exists_lift X R ex b
      simp only [plusSmT, plusSm, decide_eq_true_eq] at h
      obtain ⟨s, c, hc⟩ := h
      rw [hl, hc] at hb
      exact plusML_not_line_colour X R ex s c l hb

/-- The dual of a summed typed letter of `D⁺` is summed. -/
theorem plusSmT_dual (b : Fin (plusTDatum X R ex).letters) (hb : plusSmT X R ex b = true) :
    plusSmT X R ex ((plusTDatum X R ex).dual b) = true := by
  obtain ⟨l, hl⟩ := plus_exists_lift X R ex b
  unfold plusSmT at hb ⊢
  show plusSm X R ex (routeUntyped X R (dualAt b)) = true
  rw [routeUntyped_dualAt X R b]
  have e : routeUntyped X R b = plusLo X R ex ((Nat.unpair (untypedLetter b).1).1, (untypedLetter b).2) := rfl
  rw [e] at hb ⊢
  rw [← EvenDatumCore.lo_dual]
  rw [plusSm_dual]
  exact hb

/-- A letter of a lifted word is a lift of a letter of the word. -/
theorem mem_lifted_word : ∀ {w : List (Fin (plusRD X R ex).letters)} {l : Equiv.Perm (ClassVariant D DL DR C)}
    {a : Fin (plusTDatum X R ex).letters}, a ∈ (𝐓𝐋𝐔).word w l → ∃ y ∈ w, ∃ μ, a = (𝐓𝐋𝐔).lo μ y
  | [], _, _, h => by simp [LiftedLetters.word] at h
  | x :: w, l, a, h => by
      simp only [LiftedLetters.word, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨x, List.mem_cons_self, l, rfl⟩
      · obtain ⟨y, hy, μ, rfl⟩ := mem_lifted_word h
        exact ⟨y, List.mem_cons_of_mem _ hy, μ, rfl⟩

attribute [local irreducible] plusCore plusTD in
/-- **A carrying coupon of the typed datum of `D⁺` outputs summed letters only.** -/
theorem plusCarriesT_summed (k : Fin (plusTDatum X R ex).signature.coupons)
    (hk : plusCarriesT X R ex (plusCarries X R ex) (plusSmT X R ex) k = true) :
    ∀ a ∈ (plusTDatum X R ex).signature.output k, plusSmT X R ex a = true := by
  rcases typedCoupon_cases (plusTD X R ex) 𝐟 𝐜 (plusTypedCouponsOf X R ex) k with ⟨c, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rcases c with ⟨k₀, ρ⟩ | x
    · rw [plusCarriesT_table] at hk
      intro a ha
      have hc : (plusTypedImage X R ex).coupon ρ ((plusCore X R ex).tableCoupon 𝐟 𝐜 k₀) =
          (plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num (.inl (k₀, ρ))) :=
        routeTypedCoupon_table (plusTypedCouponsOf X R ex) ρ k₀
      have e1 := (plusTypedImage X R ex).output ρ ((plusCore X R ex).tableCoupon 𝐟 𝐜 k₀)
      rw [hc] at e1
      rw [e1] at ha
      obtain ⟨y, hy, μ, rfl⟩ := mem_lifted_word X R ex ha
      rw [plusSmT_lo]
      exact List.all_eq_true.mp hk y hy
    · exfalso
      have h₁ : (((plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num (.inr x))) : ℕ) <
          (plusTD X R ex).coupons := ((plusTypedCouponsOf X R ex).num (.inr x)).isLt
      unfold plusCarriesT at hk
      rw [dite_eq_left h₁] at hk
      have hc : (⟨(((plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num (.inr x))) : ℕ), h₁⟩ :
          Fin (plusTD X R ex).coupons) = (plusTypedCouponsOf X R ex).num (.inr x) := rfl
      rw [hc, typedCouponOf_num] at hk
      exact Bool.noConfusion hk
  · have hlt : b.val < 2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length := b.isLt
    have h₁ : ¬ (datumCup (plusTDatum X R ex) b).val < (plusTD X R ex).coupons := by
      change ¬ (plusTD X R ex).coupons + b.val < (plusTD X R ex).coupons
      omega
    have h₂ : (datumCup (plusTDatum X R ex) b).val < (plusTD X R ex).coupons +
        2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length := by
      change (plusTD X R ex).coupons + b.val < (plusTD X R ex).coupons +
        2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length
      omega
    unfold plusCarriesT at hk
    rw [dite_eq_right h₁, dite_eq_left h₂] at hk
    have e : (⟨(datumCup (plusTDatum X R ex) b).val - (plusTD X R ex).coupons, by omega⟩ :
        Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)) = b := by
      ext
      change (plusTD X R ex).coupons + b.val - (plusTD X R ex).coupons = b.val
      omega
    rw [e] at hk
    intro a ha
    rw [datumCup_output] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hk
    · exact plusSmT_dual X R ex b hk
  · intro a ha
    rw [datumCap_output] at ha
    exact absurd ha List.not_mem_nil

/-- **The carrying coupons of the typed datum of `D⁺` keep the selected parts at their line outputs** (the hypothesis
`couponSel` of the data of an entry at a tuple): they output summed letters only, and no line letter is summed. -/
theorem plusCouponSelT : CouponSelL (plusTD_laws X R ex) (plusCouponOutS X R ex)
    (plusCarriesT X R ex (plusCarries X R ex) (plusSmT X R ex)) (plusML X R ex).isLine :=
  couponSelL_of_couponSelS (sm := plusSmT X R ex) (plusSmT_of_isLine X R ex)
    (fun k hk _ _ _ _ => selMapS_of_summed (plusCarriesT_summed X R ex k hk) _ _ _)

end SymPlGH.Paper.Section14Record
