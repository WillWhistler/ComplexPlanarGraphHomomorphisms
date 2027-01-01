module

public import SymPlGH.Paper.Section14PlusCrossDualWordPair

/-!
# The colour crossing one old letter (Lemma 14.51)

The typed crossing of the colour of a side with one old letter is a plain expression and satisfies the bent law on any
words (`plusTypedCrossOne_pair`): the one-letter case of the unitarity of the crossings of Rule 2.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The range section of the field of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The plain bent law on any words at the typed datum. -/
local notation "𝐁" => StepsDiscs.BentShape (plusTDatum X R ex).letterDim 𝐜 (plusTDatum X R ex).signatureMat
/-- Plain expressions of the typed datum. -/
local notation "𝐏" => StepsDiscs.Expr.PlainPass (plusTDatum X R ex)

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2400000 in
/-- **The typed crossing of the colour of a side with one old letter is plain and satisfies the bent law on any
words** (Lemma 14.51: the crossings are unitary). -/
theorem plusTypedCrossOne_pair (s : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    {e₁ : OExpr (plusRD X R ex).signature [plusLo X R ex y, plusLo X R ex (colourAt X R s false)]
      [plusLo X R ex (colourAt X R s false), plusLo X R ex y]}
    (he : crossOneR X R ex s false false y = some e₁) (μ : Equiv.Perm (ClassVariant D DL DR C))
    (hu : Expr.Untwisted (𝐓𝐋𝐔).σ e₁) :
    𝐏 (LiftedLetters.typedImage (plusTypedImage X R ex) μ e₁ hu) ∧
      𝐁 (LiftedLetters.typedImage (plusTypedImage X R ex) μ e₁ hu) := by
  have hmem : PlusKey.cross s false true false y ∈ plusKeysAt X R ex := by
    by_contra hm
    simp [crossOneR, hm] at he
  have hyn : y.1 ∈ (routeKeyData X R).names := routeNames_old X R _ hy
  simp only [crossOneR, dite_eq_left_of_eq_true (eq_true hmem), Option.some.injEq] at he
  subst he
  have hout₂ := ((plusTD X R ex).tableCoupon_output (f := 𝐟) (conj := 𝐜) ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, μ)))).trans
    (plusCrossR_out X R ex s false y hyn hmem μ)
  have hin₂ := ((plusTD X R ex).tableCoupon_input (f := 𝐟) (conj := 𝐜) ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, μ)))).trans
    (plusCrossR_in X R ex s false y hyn hmem μ)
  have hsig : (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) μ _ hu⟩ :
      Σ u v, OExpr (plusTDatum X R ex).signature u v) =
      ⟨_, _, castTarget hout₂ (castSource hin₂ (Expr.coupon ((plusTD X R ex).tableCoupon 𝐟 𝐜
        ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, μ))))))⟩ := by
    refine (sigma_typedImage_castSrc _ μ _ _ _).trans ((sigma_typedImage_castTgt _ _ _ _ _).trans ?_)
    unfold keyExpr
    refine (sigma_typedImage_castCoupon _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ ((Record.Direct.sigma_castTarget _ _).trans (Record.Direct.sigma_castSource _ _)).symm
    rw [show (plusTypedImage X R ex).coupon μ (keyCoupon X R ex (.cross s false true false y) hmem) =
      (plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
        (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, μ))) from routeTypedCoupon_table _ _ _]
  have hB := EvenDatumCore.transportMatL_heq (f := 𝐟) (conj := 𝐜) ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, μ)))
    (plusCrossR_in X R ex s false y hyn hmem μ) (plusCrossR_out X R ex s false y hyn hmem μ)
  have hpass := EvenDatumCore.transportMatL_passes (conj := 𝐜) (plusTD_rangeSection X R ex) _
    (plusCrossR_in X R ex s false y hyn hmem μ) (plusCrossR_out X R ex s false y hyn hmem μ)
    (plusTD_codeNatural_crossR X R ex s false y hy hmem μ)
  exact StepsDiscs.plainBent_coupon_pair (R := plusTDatum X R ex) 𝐜 _ hin₂ hout₂ hsig _ hB hpass
    (plusCrossR_bentLaw X R ex s false y hy hmem μ)

end SymPlGH.Paper.Section14Record
