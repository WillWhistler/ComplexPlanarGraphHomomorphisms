module

public import SymPlGH.Even.Direct.Route.RouteTDParts
public import SymPlGH.Even.Direct.Even.EvenProbeRowBank

/-!
# The probe row bank at the route

Lemma 14.37, the finiteness paragraph of Section 13 and Lemma 14.37 (Sections 13 and 14), Section 13, at the datum
of the typed names of the route (Section 13 and Lemma 14.24).

The full alphabet of the datum of the typed names of the route has finite type when its coupons are zero or bank
members (`routeTD_fullAlphabet_rays_finite`): its letters are placed at the placements of the codes and of the names of
the route (`routeCodePl`, `routeNamePl`) on the local palette with the coefficients of the letters, as for the frame
parts of the route (`routeTD_parts`). So the probe rows of the typed datum lie in one finite bank at every bound of the
input words, for all Morita lines of the typed datum and their lines with multiplicities (`routeTD_probeRowBank`: the
field `probeRowBank` of `LabelledRouteData` at the route).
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

/-- **The full alphabet of the datum of the typed names of the route has finite type** (Section 13 and Theorem 15.22):
at a finite raw type of the cyclic presentation, when the coupons of the datum are zero or bank members at the
placements of the codes and of the names (`RouteTDCouponsMem`), with the coefficients of the letters. -/
theorem routeTD_fullAlphabet_rays_finite (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : RouteTDCouponsMem X R) :
    ∀ X' Y' : SymPlGH.Decision.Spaces.Word (Option (Fin ((routeTD X R).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).tensorsR.letters)),
      (projectiveRay ℂ '' Set.range (((routeTD X R).fullAlphabet (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).read' : Diagram _ X' Y' → _)).Finite := by
  obtain ⟨rootL, rootR, rootW, readL, readR, readW⟩ := D.exists_originalBankRootCoefficients DL DR C X.fixed
  exact (routeTD X R).fullAlphabet_rays_finite (routeTD_rangeSection X R)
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

/-- **The probe row bank at the route** (Lemma 14.37; the field `probeRowBank` of `LabelledRouteData`
at the route): at a finite raw type of the cyclic presentation, when the coupons of the datum of the typed names are
zero or bank members, the probe rows of the typed datum lie in one finite bank at every bound of the input words, for
all Morita lines of the typed datum and their lines with multiplicities. -/
theorem routeTD_probeRowBank (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : RouteTDCouponsMem X R)
    {laws : ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Laws}
    {M : MoritaLines ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) laws}
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (N : ℕ) : ProbeRowBank ML N :=
  (routeTD X R).probeRowBank_of_fullFiniteType (routeTD_rangeSection X R)
    (routeTD_fullAlphabet_rays_finite X R Cp finite hcoupon) laws ML N

end SymPlGH.Record.Direct
