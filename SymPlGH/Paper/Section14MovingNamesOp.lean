module

public import SymPlGH.Paper.Section14MovingNamesExpansion
public import SymPlGH.Even.Direct.Route.RouteTDParts
public import SymPlGH.Even.Direct.Route.RouteFrameTwist
public import SymPlGH.Even.Direct.Route.RouteLabelledOp
public import SymPlGH.Paper.Section14RecordPlusEntryProbeDatum
/-!
# The operation `φ` at the expansion `D⁺` (Section 14.10, Lemma 14.54)

When the coupons of the typed datum of the expansion are zero or bank members at the placements of the codes and of
the names (`PlusTDCouponsMemT`, Lemma 14.35 at `D⁺`), the code legs of the expansion on its slots have a physical frame
with its closure, its top wiring, finitely many rays at every boundary and the realization of the labelled twisted
resolutions (`plusTD_parts`), at a finite raw type of the cyclic presentation. So the family of the labelled frame of
the expansion has finitely many rays and a common Mal'tsev operation (`plusLabelledOp_exists`, `plusOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MovingNames

open Matrix SymPlGH SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Even.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition FieldReaderCycle SymPlGH.Record.Direct SymPlGH.Paper.Section14Record SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open PhysicalFrame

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

local notation "PDat" => (plusTD X R ex).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
local notation "𝐏" => typedRouteAt X R
  (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
  (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
    (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
  (fun c => typedCouponTable (plusCore X R ex).couponTable
    (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
  (plusCore X R ex).table_algebraic
local notation "𝐏𝐂" => typedCodePl X R
  (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
  (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
    (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
  (fun c => typedCouponTable (plusCore X R ex).couponTable
    (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
  (plusCore X R ex).table_algebraic
local notation "VFam" => variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)

/-- **The coupons of the typed datum of the expansion are zero or bank members** (Lemma 14.35 at `D⁺`) at
the placements of the codes and of the names, on the local palette with the coefficients of the letters. -/
def PlusTDCouponsMemT : Prop :=
  (𝐏).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (𝐏𝐂) (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)

/-- **The twist of the frame of the typed datum of the expansion**: its copy reorders. -/
def plusFrameTwist :
    (plusTD X R ex).FrameTwist (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (plusTwist X R ex) :=
  typedFrameTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (fun t i j => rangeSection_spec _ (routeTwistMem X t i j))

/-- **The frame parts of the expansion**: when its coupons are zero or
bank members, the code legs of the typed datum of the expansion on its slots have a physical frame with its closure,
its top wiring, finitely many rays of diagrams at every boundary and the realization of the labelled twisted
resolutions, at a finite raw type of the cyclic presentation. -/
theorem plusTD_parts (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) :
    0 < (PDat).slotWidth ∧ ∃ PF : PhysicalFrame (PDat) (PDat).slotWidth,
      PhysicalClosure PF (plusTD_laws X R ex) (RecordCodeLegs.ofSlots (PDat) (le_refl _) (plusTD_laws X R ex)) ∧
        TopWiring PF ∧
        (∀ (s t : SymPlGH.Evaluation.Odd.Record.Shape (PDat).letters) (a : PF.Attach s) (b : PF.Attach t),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite) ∧
        TwistClosure (RecordCodeLegs.ofSlots (PDat) (le_refl _) (plusTD_laws X R ex)) (plusTwist X R ex)
          (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
          PF := by
  obtain ⟨rootL, rootR, rootW, readL, readR, readW⟩ := D.exists_originalBankRootCoefficients DL DR C X.fixed
  exact (𝐏).parts_of_names_twist_slots (plusTD_rangeSection X R ex) (routeLetters X).conj_emb (𝐏𝐂)
    (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)
    (routeEmptyWire X (routeLetters X).ι (routeLetters X).ι_emb)
    (fun s => ExchangeFamily.localMul_mem VFam period (routeLetters X).ι (routeLetters X).ι_emb X.M X.edge X.left
      X.right X.conjK X.keep s)
    (fun s t => ExchangeFamily.localCross_mem VFam period (routeLetters X).ι (routeLetters X).ι_emb s t)
    (fun s => ExchangeFamily.localUnit_mem VFam period (routeLetters X).ι (routeLetters X).ι_emb s
      (localCodeUnit_mem D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s))
    (fun s => ExchangeFamily.localComul_mem VFam period (routeLetters X).ι (routeLetters X).ι_emb s)
    (fun s => ExchangeFamily.localCounit_mem VFam period (routeLetters X).ι (routeLetters X).ι_emb X.M X.edge X.left
      X.right X.conjK X.keep s (localCodeUnit_mem D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s))
    (localExt_adjointClosed period (routeLetters X).ι (routeLetters X).ι_emb X.M X.edge X.left X.right
      (starRingEnd (routeLetters X).K.K) (routeLetters X).star_emb)
    (fun a s => (𝐏).codePass_word_of_names (𝐏𝐂) (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (fun i o s => typedRouteAt_name_passMem X R _ _ _ _ i o s) a s)
    (fun i o => routeName_coactionMem X R (routeLetters X).ι (routeLetters X).ι_emb rootW readW rootL readL rootR
      readR (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).1
      (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem i.isLt))
      (typedLift (ClassVariant D DL DR C)
        (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).2) o)
    (fun s => Classical.choice (routeX_nonempty X s))
    (EvenDatumCore.couponsZeroMem D.residuePalette (routeLetters X).ι period (𝐏)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (𝐏𝐂)
      (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (routeEmptyWire X (routeLetters X).ι (routeLetters X).ι_emb) (plusTD_rangeSection X R ex) (routeTD_dim_pos X R)
      hcoupon)
    (routeFrameStateAct_iff X (routeLetters X).ι (routeLetters X).ι_emb)
    (fun X' Y' => typedPaletteFiniteType_coefficientExtend Cp finite (routeLetters X).ι (routeLetters X).ι_emb X' Y')
    (plusTwist_laws X R ex) (plusFrameTwist X R ex)
    (fun t s => codeTransfer_relabel_mem (F₀ := routeCodes X)
      (fun c => ExchangeFamily.localPlacement (entranceExchangeFamily D DL DR C X.ex X.opposite X.fixes X.probes)
        period (routeLetters X).ι (routeLetters X).ι_emb c) t s)

/-- **A common Mal'tsev operation of the family of the labelled frame of the expansion**: when the coupons of the typed datum of the expansion are zero or bank members, at
a cyclic presentation of finite raw type, the family has finitely many rays and so a Mal'tsev operation preserving the
supports of all its members. -/
theorem plusLabelledOp_exists (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) :
    ∃ op : Fin (PDat).slotWidth → Fin (PDat).slotWidth → Fin (PDat).slotWidth → Fin (PDat).slotWidth,
      IsMalTsev op ∧ PlusFamilyOp X R ex (le_refl _) op := by
  obtain ⟨-, PF, closure, top, rays, twist⟩ := plusTD_parts X R ex Cp finite hcoupon
  have hfin := twPlanarFamily_rays_finite_of_physical closure top rays twist ((PDat).slotWidth * (PDat).slotWidth)
  exact ⟨_, labelledOp_malTsev _ _ _ hfin, fun _ _ hF => labelledOp_preserves _ _ _ hfin hF⟩

/-- **The operation `φ` of the expansion**, under the hypothesis of `plusLabelledOp_exists`. -/
def plusOp (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) :
    Fin (PDat).slotWidth → Fin (PDat).slotWidth → Fin (PDat).slotWidth → Fin (PDat).slotWidth :=
  Classical.choose (plusLabelledOp_exists X R ex Cp finite hcoupon)

theorem plusOp_spec (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) :
    IsMalTsev (plusOp X R ex Cp finite hcoupon) ∧ PlusFamilyOp X R ex (le_refl _) (plusOp X R ex Cp finite hcoupon) :=
  Classical.choose_spec (plusLabelledOp_exists X R ex Cp finite hcoupon)

end SymPlGH.Paper.MovingNames
