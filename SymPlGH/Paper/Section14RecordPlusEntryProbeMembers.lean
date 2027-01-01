module

public import SymPlGH.Paper.Section14RecordPlusEntryProbeCross
public import SymPlGH.Paper.Section14RecordPlusEntryProbeCoupons
public import SymPlGH.Even.Direct.Route.RouteTDCouponsAt

/-!
# The coupons read by the transports of the expansion are zero or bank members

The coupons of the datum of the expansion read by the transports of its states (Lemma 14.37) are zero or bank members
at the placements of the codes and of the names of the route (`plusProbeIdx_mem`): a coupon of the route has the words
and the entries of the coupon of the route, which is zero or a bank member (`plusRouteCore_mem`), and a crossing of the
forward colour of a side from the right with a letter is zero off the old letters and a bank member at an old letter
(`couponMem_rotForward`). So are their typed coupons at every lift (`plusProbeTyped_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The placements of the names of the route. -/
local notation "𝐏𝐋" => routeNamePl₀ X R (routeLetters X).ι (routeLetters X).ι_emb

/-- **The coupons of the route are zero or bank members** at the placements of the codes and of the names. -/
theorem plusRouteCore_mem (k₀ : Fin (routeDatumAt X R).coupons) :
    ((routeDatumAt X R).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k₀) = 0 ∨
      (routeDatumAt X R).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
        (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k₀ := by
  have hplaced := routeNamePl₀_placedAs X R
  have hrl : (routeKeyData X R).railLetters = [((routeTable X R).L.strandL, false),
      ((routeTable X R).L.strandL, true), ((routeTable X R).L.strandR, false), ((routeTable X R).L.strandR, true)] :=
    rfl
  refine RouteCoupons.memCoupon_route D.residuePalette (routeLetters X).ι period (routeLetters X).ι_emb
    (routeLetters X).star_emb (routeTable X R) (routeKeyData X R) (routeDatumAt X R) (routeCouponsAt X R)
    𝐟 𝐜 (routeDatum_rangeSection X R)
    (routeActualFor X R) (routeFamilyPl X R) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋)
    (routePlaced_old hplaced) (routeNames_old X R) rfl (fun s => (routeStrand_names X R s).1)
    (routePlaced_strand hplaced) (fun a ha => ?_) (fun s => shoreUnitGadget D.residuePalette s)
    (fun s => EvenTableInputs.dup_gadget (D := D) (DL := DL) (DR := DR) s) (routeTransActual X R)
    (routeExtraMem hplaced) (routeRotMem hplaced) (routeRailMem X R 𝐏𝐋) (routeTransMem X R 𝐏𝐋) k₀
  rw [hrl] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩
  · exact ⟨true, rfl⟩

/-- **A coupon of the route in the datum of the expansion is zero or a bank member**: it has the words and the entries
of the coupon of the route. -/
theorem plusOld_mem (j : Fin (routeDatumAt X R).coupons) (k₀ : Fin (plusCore X R ex).coupons)
    (hk : k₀ = plusOldIdxD X R ex j) :
    ((plusCore X R ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k₀) = 0 ∨
      (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
        (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k₀ := by
  have hplaced := routeNamePl₀_placedAs X R
  have hw : (plusCore X R ex).couponWords k₀ = (routeDatumAt X R).couponWords j := by
    rw [hk]; exact EvenDatumCore'.oldIdx_words _ _ _ _ j
  have ht : (plusCore X R ex).couponTable k₀ = (routeDatumAt X R).couponTable j := by
    rw [hk]; exact EvenDatumCore'.oldIdx_table _ _ _ _ j
  have hdim : ∀ a : Letter, (plusCore X R ex).fullDim 𝐟 𝐜 (some ((plusCore X R ex).lo a)) =
      (routeDatumAt X R).fullDim 𝐟 𝐜 (some ((routeDatumAt X R).lo a)) := fun a =>
    ((plusCore X R ex).dim_lo_canon a).trans ((routeDatumAt X R).dim_lo_canon a).symm
  have T := (routeDatumAt X R).couponMem_transfer D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (plusCore X R ex)
    (routeDatum_rangeSection X R) (plusCore_rangeSection X R ex) (routeFamilyPl X R)
    (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) (routeFamilyPl X R)
    (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) j k₀
    (fun a _ => physicalLetter_named (routeDatumAt X R) 𝐟 𝐜 hplaced (routeFamilyPl X R) a)
    (fun a _ => physicalLetter_named (routeDatumAt X R) 𝐟 𝐜 hplaced (routeFamilyPl X R) a)
    (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) a)
    (fun a _ => physicalLetter_named (plusCore X R ex) 𝐟 𝐜 hplaced (routeFamilyPl X R) a)
    (by rw [hw]) (by rw [hw]) (by rw [hw]) (by rw [hw]) (fun _ _ => by rw [hw]) (fun _ _ => by rw [hw])
    (by rw [hw]; exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun a _ => hdim a)))
    (by rw [hw]; exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun a _ => hdim a)))
    (fun o i => by rw [ht])
  rcases plusRouteCore_mem X R j with h | h
  · exact Or.inl (T.1 h)
  · exact Or.inr (T.2 h)

theorem plusCore_nameIdx : (plusCore X R ex).nameIdx = (routeDatumAt X R).nameIdx := by
  funext n
  unfold EvenDatumCore.nameIdx
  rfl

/-- **A crossing of the forward colour of a side from the right with a letter is zero or a bank member**: zero off the
old letters, a bank member at an old letter (`couponMem_rotForward`). -/
theorem plusCross_mem (s : Bool) (y : Letter) (h : PlusKey.cross s false true false y ∈ plusKeysAt X R ex)
    (k₀ : Fin (plusCore X R ex).coupons) (hk : k₀ = plusKeyIdx X R ex (.cross s false true false y) h) :
    ((plusCore X R ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k₀) = 0 ∨
      (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
        (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k₀ := by
  have hplaced := routeNamePl₀_placedAs X R
  have ht : (plusCore X R ex).couponTable k₀ = plusTable (routeTable X R) (routeKeyData X R)
      (.cross s false true false y) := by
    rw [hk]; exact plusKeyIdx_table X R ex (.cross s false true false y) h
  have hw : (plusCore X R ex).couponWords k₀ =
      ([y, ((routeTable X R).L.strand s, false)], [((routeTable X R).L.strand s, false), y]) := by
    rw [hk, plusKeyIdx_words]; rfl
  by_cases ho : y.1 ∈ (routeTable X R).oldLetters
  · refine Or.inr (couponMem_rotForward D.residuePalette (routeLetters X).ι period
      (routeLetters X).ι_emb (routeLetters X).star_emb (routeTable X R) (plusCore X R ex) 𝐟 𝐜
      (plusCore_rangeSection X R ex) (routeActualFor X R) (routeFamilyPl X R)
      (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋)
      (fun x hx => by rw [plusCore_nameIdx]; exact routePlaced_old hplaced x hx) (routeNames_old X R) s
      (routeStrand_names X R s).1 (by rw [plusCore_nameIdx]; exact routePlaced_strand hplaced s) rfl y ho k₀ hw (fun o i => by rw [ht]; rfl))
  · refine Or.inl ((plusCore X R ex).alphRead_coupon_eq_zero 𝐟 𝐜 (plusCore_rangeSection X R ex) _ fun o i => ?_)
    rw [ht]
    exact routeTable_pass_of_not_old X R s (dualLetter y) ho _ _ _ _

/-- **The coupons read by the transports are zero or bank members.** -/
theorem plusProbeIdx_mem (k₀ : Fin (plusCore X R ex).coupons) (hk : PlusProbeIdx X R ex k₀) :
    ((plusCore X R ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k₀) = 0 ∨
      (plusCore X R ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜 (routeFamilyPl X R)
        (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k₀ := by
  rcases hk with ⟨j, hj⟩ | ⟨s, y, h, hy⟩
  · exact plusOld_mem X R ex j k₀ hj
  · exact plusCross_mem X R ex s y h k₀ hy

end SymPlGH.Paper.Section14Record
