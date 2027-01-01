module

public import SymPlGH.Even.Direct.Route.RouteProbeRowBankL
public import SymPlGH.Even.Direct.Route.RouteFrameTwist

/-!
# The bank of the probe rows at the lifts of the route with its twists

Lemma 14.37 (the finite bank of directions), Lemmas 13.19, 13.27, 13.28, 14.24 and 14.35,
read in the labelled frame of Lemma 14.24.

The twists of the datum of the typed names of the route are the copy reorders of the regular range read in the field of
its letters (`routeTwist`). The copy reorders commute with the regular projection (`copyReorder_range`) and are bank
members at the frame chart for the codes of the route placed through their physical codes (`copyReorder_frameMem`), so
the full alphabet with the twists has finite type when the coupons are zero or bank members
(`routeTD_twFullAlphabet_rays_finite`, as `routeTD_fullAlphabet_rays_finite`). With the typed coupons of the route
(`routeTypedCouponsOf`) the probe rows at the lifts of the route with the twisted values lie in one finite bank at every
bound of the input words (`routeTD_twistedProbeRowBankL`, from `routeTwisted_probeRowBankL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.CopyPartition FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

set_option quotPrecheck false in
/-- The copy reorders of the frame of the route, read in `ℂ`. -/
local notation "𝐀̂" => copyReorder (routeCodes X) (routeSort X)
  (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))

/-- **The full alphabet of the datum of the typed names of the route with its twists has finite
type** (Lemmas 13.19, 14.24 and 14.35): at a finite raw type of the cyclic presentation, when the
coupons of the datum are
zero or bank members, the copy reorders of the frame being bank members at the frame chart. -/
theorem routeTD_twFullAlphabet_rays_finite (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : RouteTDCouponsMem X R) :
    ∀ X' Y' : ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).TWord,
      (projectiveRay ℂ '' Set.range (((routeTD X R).twFullAlphabet (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) 𝐀̂).read' :
          Diagram (((routeTD X R).datum (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K)).TwGen (Equiv.Perm (ClassVariant D DL DR C))) X' Y' → _)).Finite := by
  obtain ⟨rootL, rootR, rootW, readL, readR, readW⟩ := D.exists_originalBankRootCoefficients DL DR C X.fixed
  exact (routeTD X R).twFullAlphabet_rays_finite (routeTD_rangeSection X R)
    (fun X' Y' => typedPaletteFiniteType_coefficientExtend Cp finite (routeLetters X).ι (routeLetters X).ι_emb X' Y')
    (routeCodePl X R (routeLetters X).ι (routeLetters X).ι_emb)
    (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb) (routeTD_dim_pos X R)
    (fun s => ExchangeFamily.localMul_mem
      (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)) period
      (routeLetters X).ι (routeLetters X).ι_emb X.M X.edge X.left X.right X.conjK X.keep s)
    (fun s t => ExchangeFamily.localCross_mem
      (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)) period
      (routeLetters X).ι (routeLetters X).ι_emb s t)
    (fun s => ExchangeFamily.localUnit_mem
      (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)) period
      (routeLetters X).ι (routeLetters X).ι_emb s
      (localCodeUnit_mem D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s))
    (fun a s => routeTD_name_passMem X R (routeLetters X).ι (routeLetters X).ι_emb (nameOf a) (orientOf a) s)
    ((routeTD X R).memCoaction_of_names (routeCodePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (routeTD_name_coactionMem X R (routeLetters X).ι (routeLetters X).ι_emb rootW readW rootL readL rootR
        readR))
    hcoupon
    (fun t => copyReorder_frameMem (routeCodes X) (routeSort X)
      (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))
      (fun c => ExchangeFamily.localPlacement (entranceExchangeFamily D DL DR C X.ex X.opposite X.fixes X.probes)
        period (routeLetters X).ι (routeLetters X).ι_emb c)
      (fun s t => ExchangeFamily.localCross_mem (entranceExchangeFamily D DL DR C X.ex X.opposite X.fixes X.probes)
        period (routeLetters X).ι (routeLetters X).ι_emb s t) t)

/-- **The probe row bank at the lifts of the route with its twists** (Lemmas 13.19, 14.24, 14.35 and 14.37): at a finite
raw type of the cyclic presentation, when the coupons of the datum of
the typed names are zero or bank members, the probe rows at the lifts of the route at the twists `routeTwist` at the
input words of length at most `N` lie in one finite bank. -/
theorem routeTD_twistedProbeRowBankL (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : RouteTDCouponsMem X R)
    {M : MoritaLines ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (routeTD_laws X R)}
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (readers : Fin (2 * (routeKeyData X R).names.length) → ℕ)
    (hreaders : ∀ l a, ((routeTD X R).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount
        ((routeLifted (routeTD X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
          (tablePerm D DL DR C X.fixed X.finite)).lo l a) = readers a) (N : ℕ) :
    (routeLifted (routeTD X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (tablePerm D DL DR C X.fixed X.finite)).ProbeRowBankL
      (routeMat (routeDatumAt X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (routeTwist X R) readers hreaders ML N :=
  routeTwisted_probeRowBankL (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (routeTD_laws X R) ML
    (routeDatumAt X R)
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X R) (routeTD_rangeSection X R)
    (RingHom.id _) (fun _ => rfl) (routeTypedCouponsOf X R).lift (routeTypedCouponsOf X R).retype
    (Â := 𝐀̂) (fun t => copyReorder_range (routeCodes X) (routeSort X)
      (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)) (routeResolution X) t)
    (routeTD_twFullAlphabet_rays_finite X R Cp finite hcoupon)
    (embMat_typedTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
      (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
      (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
      (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
        (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
      (fun c => typedCouponTable (routeDatumAt X R).couponTable
        (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
      (routeDatumAt X R).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun t i j => rangeSection_spec _ (routeTwistMem X t i j)))
    (routeTwist_laws X R) readers hreaders N

end SymPlGH.Record.Direct
