module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalTrans
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTable
public import SymPlGH.Even.Direct.Route.RouteIslandCore

/-!
# The crossings and the transports of `D⁺` are natural at every lift (Section 14.10)

At the coupon image of the lifts of `D⁺` (`plusTypedImage`), an untwisted coupon is natural at the typed datum at
every lift exactly when its typed coupons are natural (`routeLiftNatural_iff_naturalCoupon`). Hence a crossing with an
old letter (`plusCross_liftNatural`) and a transport of a bank current through an old letter (`plusTrans_untwisted`,
`plusTrans_liftNatural`) are natural at every lift.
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
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
/-- The twist of `D⁺` at the identity lift is one. -/
theorem plusTwist_unit : plusTwist X R ex 1 = 1 := (plusTwist_laws X R ex).one

attribute [local irreducible] plusCore plusTD

set_option hygiene false in
local notation "𝐋𝐍" => RouteLiftNat (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)

/-- A letter passed by a letter of permutation one to a letter of permutation one keeps the permutation. -/
theorem wordPerm_pass_of_one {n : ℕ} {V : Type} [Group V] (σ : Fin n → V) (a b c : Fin n) (hb : σ b = 1)
    (hc : σ c = 1) : wordPerm σ [a, b] = wordPerm σ [c, a] := by
  simp only [wordPerm_cons, wordPerm_nil, hb, hc, one_mul, mul_one]

/-- **The coupon image of the lifts of `D⁺`**: the typed coupons of its coupons at the right lifts. -/
abbrev plusTypedImage : (𝐓𝐋𝐔).CouponImage (routeMat (plusCore X R ex) 𝐟 𝐜) :=
  routeCouponImage (plusTypedCouponsOf X R ex) (tablePerm_dual D DL DR C X.fixed X.finite)
    (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex) (RingHom.id _) (fun _ => rfl)

/-- **A crossing of a colour with an old letter is natural at the typed datum at every lift** (the colour has permutation one), from either side, for the colour and for its dual. -/
theorem plusCross_liftNatural (s c dir : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c dir false y ∈ plusKeysAt X R ex) : (𝐋𝐍) (keyCoupon X R ex (.cross s c dir false y) h) := by
  refine (routeLiftNatural_iff_naturalCoupon (plusTypedImage X R ex) (plusTwist_unit X R ex) _
    (plusUntwisted_cross X R ex s c dir false y h)).mpr fun ρ => ?_
  change (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex) (routeTypedCoupon (plusTypedCouponsOf X R ex) ρ
    ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusKeyIdx X R ex (.cross s c dir false y) h)))
  rw [routeTypedCoupon_table]
  exact (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _
    (plusTD_codeNatural_cross X R ex s c dir y hy h ρ)

/-- **A transport of a bank current through an old letter is untwisted**: the currents have
permutation one. -/
theorem plusTrans_untwisted (x : Letter) (m : ℕ) (hm : m ∈ (routeLetters X).bankLetterList) :
    RouteUntwisted (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTrCoupon X R ex x m) := by
  unfold RouteUntwisted
  have hσ : ∀ n, n ∈ (routeLetters X).bankLetterList → (𝐓𝐋𝐔).σ (plusLo X R ex (n, false)) = 1 := fun n hn => by
    rw [routeLifted_σ_lo_canon (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex),
      canonLetter_of_mem X R (y := (n, false)) (routeNames_old X R _ (routeBankLetter_old X R hn))]
    exact (routeLetters X).tablePerm_bankLetter X.fixed X.finite hn
  rw [plusTrCoupon_input, plusTrCoupon_output]
  exact wordPerm_pass_of_one _ _ _ _ (hσ m hm) (hσ _ (routeCur_closed X R m hm x))

/-- **A transport of a bank current through an old letter is natural at the typed datum at every lift**. -/
theorem plusTrans_liftNatural (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ)
    (hm : m ∈ (routeLetters X).bankLetterList) : (𝐋𝐍) (plusTrCoupon X R ex x m) := by
  refine (routeLiftNatural_iff_naturalCoupon (plusTypedImage X R ex) (plusTwist_unit X R ex) _
    (plusTrans_untwisted X R ex x m hm)).mpr fun ρ => ?_
  change (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex) (routeTypedCoupon (plusTypedCouponsOf X R ex) ρ
    ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOldIdxD X R ex ((routeCouponsAt X R).transIdx x m))))
  rw [routeTypedCoupon_table]
  exact (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _
    (plusTD_codeNatural_transport X R ex x hx m hm ρ)

end SymPlGH.Paper.Section14Record
