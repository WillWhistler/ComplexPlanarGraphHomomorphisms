module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift
public import SymPlGH.Paper.Section14RecordPlusEntryEvalCap
public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordPlusEntryTransportSkip

/-!
# The equality tensor of a colour is natural at every lift (Section 14.10)

The equality tensor of the dual colour and the colour of a side (`.eqCap`) is untwisted, its two letters having
permutation one (`plusUntwisted_eqCap`), and its typed coupons are natural for every code
(`plusTD_codeNatural_eqCap`); so it is natural at the typed datum at every lift (`plusEqCap_liftNatural`).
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

attribute [local irreducible] plusCore plusTD

set_option hygiene false in
local notation "𝐋𝐍" => RouteLiftNat (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)

/-- **The equality tensor of a colour is untwisted** (both letters have permutation one). -/
theorem plusUntwisted_eqCap (s : Bool) (h : PlusKey.eqCap (colourAt X R s false) ∈ plusKeysAt X R ex) :
    RouteUntwisted (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X)
      (keyCoupon X R ex (.eqCap (colourAt X R s false)) h) := by
  unfold RouteUntwisted
  rw [keyCoupon_input, keyCoupon_output]
  have hw : plusWords (routeTable X R) (routeKeyData X R) (.eqCap (colourAt X R s false)) =
      ([colourAt X R s true, colourAt X R s false], []) := rfl
  rw [hw]
  have h1 := plusSigma_colour X R ex s true
  have h0 := plusSigma_colour X R ex s false
  simp only [List.map_cons, List.map_nil, wordPerm] at h1 h0 ⊢
  rw [h1, h0, one_mul]
  rfl

/-- **The equality tensor of a colour is natural at the typed datum at every lift**. -/
theorem plusEqCap_liftNatural (s : Bool) (h : PlusKey.eqCap (colourAt X R s false) ∈ plusKeysAt X R ex) :
    (𝐋𝐍) (keyCoupon X R ex (.eqCap (colourAt X R s false)) h) := by
  refine (routeLiftNatural_iff_naturalCoupon (plusTypedImage X R ex) (plusTwist_unit X R ex) _
    (plusUntwisted_eqCap X R ex s h)).mpr fun ρ => ?_
  change (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex) (routeTypedCoupon (plusTypedCouponsOf X R ex) ρ
    ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusKeyIdx X R ex (.eqCap (colourAt X R s false)) h)))
  rw [routeTypedCoupon_table]
  exact (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _
    (plusTD_codeNatural_eqCap X R ex s h ρ)

/-- The datum letter of the colour of a side is a rail letter of the route. -/
theorem colour_isRail (s c : Bool) :
    RouteCoupons.IsRail (κ := routeKeyData X R) ((routeDatumAt X R).lo (colourAt X R s c)) ∧
      RouteCoupons.nameLetterOf (κ := routeKeyData X R) ((routeDatumAt X R).lo (colourAt X R s c)) =
        colourAt X R s c := by
  have e : RouteCoupons.nameLetterOf (κ := routeKeyData X R) ((routeDatumAt X R).lo (colourAt X R s c)) =
      colourAt X R s c := RouteCoupons.nameLetterOf_lo (routeStrand_names X R s).1
  refine ⟨?_, e⟩
  unfold RouteCoupons.IsRail
  rw [e, mem_routeRailLetters]
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The unit of COPY at the colour of a side is natural at the typed datum at every lift**. -/
theorem plusOne_liftNatural (s : Bool)
    (h : CouponKey.one (colourAt X R s false) ∈ (routeKeyData X R).keys (T := routeTable X R)) :
    (𝐋𝐍) (oldCoupon X R ex (.one (colourAt X R s false)) h) := by
  obtain ⟨hj, e⟩ := colour_isRail X R s false
  have hidx : (routeCouponsAt X R).idx (.one (colourAt X R s false)) h =
      (routeCouponsAt X R).oneIdx ((routeDatumAt X R).lo (colourAt X R s false)) hj := by
    unfold RouteCoupons.oneIdx
    congr 1
    exact congrArg CouponKey.one e.symm
  have hun : RouteUntwisted (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X)
      (oldCoupon X R ex (.one (colourAt X R s false)) h) := by
    unfold RouteUntwisted
    rw [(oldCoupon_words X R ex _ h).1, (oldCoupon_words X R ex _ h).2]
    have hw : (routeKeyData X R).words (T := routeTable X R) (.one (colourAt X R s false)) =
        ([], [colourAt X R s false]) := rfl
    rw [hw]
    have h0 := plusSigma_colour X R ex s false
    simp only [List.map_cons, List.map_nil, wordPerm] at h0 ⊢
    rw [h0, one_mul]
  refine (routeLiftNatural_iff_naturalCoupon (plusTypedImage X R ex) (plusTwist_unit X R ex) _ hun).mpr
    fun ρ => ?_
  change (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex) (routeTypedCoupon (plusTypedCouponsOf X R ex) ρ
    ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOldIdx X R ex ((routeCouponsAt X R).idx _ h))))
  rw [routeTypedCoupon_table]
  refine (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _ ?_
  refine plusTD_codeNatural_old X R ex _ ρ ?_
  rw [hidx]
  have hs : tablePerm D DL DR C X.fixed X.finite
      (RouteCoupons.nameLetterOf (κ := routeKeyData X R) ((routeDatumAt X R).lo (colourAt X R s false))) = 1 := by
    rw [e]
    exact tablePerm_of_not_old X (routeStrand_names X R s).2 _
  exact codeNatural_routeOne (routeCouponsAt X R) (routeTypedCouponsOf X R) hj hs ρ fun t => by
    rw [e]
    exact routeTD_unitGateData X R s false ρ t

/-- **The duplication of COPY at the colour of a side is natural at the typed datum at every lift**. -/
theorem plusDup_liftNatural (s : Bool)
    (h : CouponKey.dup (colourAt X R s false) (colourAt X R s false) ∈ (routeKeyData X R).keys (T := routeTable X R)) :
    (𝐋𝐍) (oldCoupon X R ex (.dup (colourAt X R s false) (colourAt X R s false)) h) := by
  obtain ⟨hj, e⟩ := colour_isRail X R s false
  have hidx : (routeCouponsAt X R).idx (.dup (colourAt X R s false) (colourAt X R s false)) h =
      (routeCouponsAt X R).dupIdx ((routeDatumAt X R).lo (colourAt X R s false))
        ((routeDatumAt X R).lo (colourAt X R s false)) hj hj rfl := by
    unfold RouteCoupons.dupIdx
    congr 1
    rw [e]
  have hun : RouteUntwisted (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X)
      (oldCoupon X R ex (.dup (colourAt X R s false) (colourAt X R s false)) h) := by
    unfold RouteUntwisted
    rw [(oldCoupon_words X R ex _ h).1, (oldCoupon_words X R ex _ h).2]
    have hw : (routeKeyData X R).words (T := routeTable X R) (.dup (colourAt X R s false) (colourAt X R s false)) =
        ([colourAt X R s false], [colourAt X R s false, colourAt X R s false]) := rfl
    rw [hw]
    have h0 := plusSigma_colour X R ex s false
    simp only [List.map_cons, List.map_nil, wordPerm] at h0 ⊢
    rw [h0, one_mul, one_mul]
  refine (routeLiftNatural_iff_naturalCoupon (plusTypedImage X R ex) (plusTwist_unit X R ex) _ hun).mpr
    fun ρ => ?_
  change (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex) (routeTypedCoupon (plusTypedCouponsOf X R ex) ρ
    ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOldIdx X R ex ((routeCouponsAt X R).idx _ h))))
  rw [routeTypedCoupon_table]
  refine (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _ ?_
  refine plusTD_codeNatural_old X R ex _ ρ ?_
  rw [hidx]
  have hs : tablePerm D DL DR C X.fixed X.finite
      (RouteCoupons.nameLetterOf (κ := routeKeyData X R) ((routeDatumAt X R).lo (colourAt X R s false))) = 1 := by
    rw [e]
    exact tablePerm_of_not_old X (routeStrand_names X R s).2 _
  exact codeNatural_routeDup (routeCouponsAt X R) (routeTypedCouponsOf X R) hj hj rfl hs hs ρ fun t => by
    rw [e]
    exact routeTD_dupGateData X R s false false ρ t

end SymPlGH.Paper.Section14Record
