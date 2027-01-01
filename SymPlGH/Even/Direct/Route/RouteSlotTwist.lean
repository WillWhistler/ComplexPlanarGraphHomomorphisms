module

public import SymPlGH.Even.Direct.Route.RouteTypedDatum
public import SymPlGH.Evaluation.Odd.Record.TypedSlotTwist

/-!
# The twist of the copies on the global slots of the datum of the typed names of the route

Lemma 14.24, at the datum of the typed names of the route (`routeTD`): its twist
(`routeTwist`, the copy reorders of the regular range read in the field of the letters) acts on the global slots by the
copy permutations of the slots of the route frame (`routeTD_slotTwist`), for any permutations of the letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The twist of the datum of the typed names of the route on its global slots** (Lemma 14.24): the
copy permutation of the slots of the route frame at the lift `t` is the action of the copy reorder `routeTwist t`, for
the lifted letters of the route with any permutations `s` of the letters, the readers of a typed letter numbered by
the points of the physical code of its name. -/
theorem routeTD_slotTwist (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) :
    SlotTwist (routeLifted (routeTD X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) s)
      (routeTwist X R)
      (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (fun a => Fintype.card ((routeCodes X).X
        (LocalCode.forget (routeNameSort X (routeKeyData X R).names[nameOf a]))))
      (typedDatum_readerCount (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
        (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
        (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
        (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
        (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
        (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
          (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
        (fun c => typedCouponTable (routeDatumAt X R).couponTable
          (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
        (routeDatumAt X R).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) s)
      (fun t => copySigma (routeSort X)
        (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)) t) :=
  typedDatum_slotTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) s (routeTD_rangeSection X R)
    (fun t i j => rangeSection_spec _ (routeTwistMem X t i j))

end SymPlGH.Record.Direct
