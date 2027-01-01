module

public import SymPlGH.Paper.Section14PlusCrossDualWordPair

/-!
# The typed crossing of the colour of a side with one old letter has a right inverse (Lemma 14.51)

At `D⁺` the typed crossing of the colour of a side from the right with one old letter is, at every right lift, a
natural crossing coupon with a right inverse at every consistent label (`plusTypedCrossOne_rightInv`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker

/-- A right inverse passes along an equality of expressions with their words. -/
theorem rightInvProp_of_sigma {L' : PlanarCounting.Statement.ExactFieldPresentation} {R' : RecordDatum L'}
    (laws : R'.Laws) {u v u' v' : List (Fin R'.letters)} {e : OExpr R'.signature u v}
    {e' : OExpr R'.signature u' v'} (he : (⟨u, v, e⟩ : Σ u v, OExpr R'.signature u v) = ⟨u', v', e'⟩)
    (h : RightInvProp R' laws u' v' e') : RightInvProp R' laws u v e := by
  cases he
  exact h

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
set_option maxHeartbeats 16000000 in
/-- **The typed crossing of the colour of a side with one old letter has a right inverse** at every right lift. -/
theorem plusTypedCrossOne_rightInv (s : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    {e₁ : OExpr (plusRD X R ex).signature [plusLo X R ex y, plusLo X R ex (colourAt X R s false)]
      [plusLo X R ex (colourAt X R s false), plusLo X R ex y]}
    (he : crossOneR X R ex s false false y = some e₁) (μ : Equiv.Perm (ClassVariant D DL DR C))
    (hu : Expr.Untwisted (𝐓𝐋𝐔).σ e₁) :
    RightInvProp (plusTDatum X R ex) (plusTD_laws X R ex) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) μ e₁ hu) := by
  have hmem : PlusKey.cross s false true false y ∈ plusKeysAt X R ex := by
    by_contra hm
    simp [crossOneR, hm] at he
  simp only [crossOneR, dite_eq_left_of_eq_true (eq_true hmem), Option.some.injEq] at he
  subst he
  have hsig : (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) μ _ hu⟩ :
      Σ u v, OExpr (plusTDatum X R ex).signature u v) =
      ⟨_, _, castTarget (((plusTD X R ex).tableCoupon_output _).trans
            (plusCrossR_out X R ex s false y (routeNames_old X R _ hy) hmem μ))
          (castSource (((plusTD X R ex).tableCoupon_input _).trans
            (plusCrossR_in X R ex s false y (routeNames_old X R _ hy) hmem μ))
            (SymPlGH.Evaluation.Odd.Record.Expr.coupon ((plusTD X R ex).tableCoupon 𝐟 𝐜
              ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, μ))))))⟩ := by
    refine (sigma_typedImage_castSrc _ μ _ _ _).trans ((sigma_typedImage_castTgt _ _ _ _ _).trans ?_)
    unfold keyExpr
    refine (sigma_typedImage_castCoupon _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ ((Record.Direct.sigma_castTarget _ _).trans (Record.Direct.sigma_castSource _ _)).symm
    rw [show (plusTypedImage X R ex).coupon μ (keyCoupon X R ex (.cross s false true false y) hmem) =
      (plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
        (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, μ))) from routeTypedCoupon_table _ _ _]
  obtain ⟨-, -, hW⟩ := plusCrossR_laws X R ex s false y hy hmem μ
  exact rightInvProp_of_sigma (plusTD_laws X R ex) hsig hW

end SymPlGH.Paper.Section14Record
