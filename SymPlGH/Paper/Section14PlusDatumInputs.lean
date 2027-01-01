module

public import SymPlGH.Paper.Section14MovingNamesOp
public import SymPlGH.Paper.Section14MovingNamesExpansion
public import SymPlGH.Paper.Section14RecordPlusEntryLive
public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowReached
public import SymPlGH.Even.Direct.Route.RouteSupportData
public import SymPlGH.Even.Direct.Route.RouteVisibleClasses
public import SymPlGH.Paper.Section14PlusDatumLines

/-!
# The data of the datum of the fold of the support at the expansion `D⁺` (Lemma 14.36)

The fold of the support of the table of `D⁺` (`routeSupportData`) is read at the typed datum `plusTD` of the
expansion over its untyped datum `plusCore`, with the twists `plusTwist` and their action `plusAct` on the lists, the
copy permutations `plusTau`, the readers of the untyped letters and the Morita lines `plusML`. This file fixes the
choices of the fold that do not depend on the text and proves the facts of the datum that the fold asks for:

* the choices: the readers (`plusDI_readers`), the selection algebra (`plusDI_Asel`), all sorts (`plusDI_Phi`), no
  group words (`plusDI_words`), the slot operation `φ` (`plusDI_op`, `plusDI_hop`), the coupon outputs at the lifts
  (`plusDI_couponOutL`), and no carrying coupons and no islands (`plusDI_carries`, `plusDI_island`);
* the facts: the twist laws, the twists of the letters and readers, the slot twist, the action on the sorts, the
  section of the entries, the laws of the untyped datum, the positivity of the readers, the typed coupons, the
  Mal'tsev property of `φ` and its preservation of the supports of the family (`plusDI_*`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
  SymPlGH.Evaluation.Summation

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

/-! ## The choices of the fold that do not depend on the text -/

/-- **The readers of the untyped letters of the expansion.** -/
abbrev plusDI_readers : Fin (2 * (routeKeyData X R).names.length) → ℕ := fun a => (plusRD X R ex).readerCount a

/-- **The readers of the typed letters at the lifts are those of their untyped letters.** -/
theorem plusDI_hreaders : ∀ l a, (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo l a) = plusDI_readers X R ex a :=
  fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) l a

/-- **The selection algebra of the fold**: the explicit selections of the typed datum. -/
abbrev plusDI_Asel : SelAlg (plusTDatum X R ex) := SelAlg.explicit (plusTDatum X R ex)

/-- **All sorts of the typed datum.** -/
abbrev plusDI_Phi : Finset (plusTDatum X R ex).sorts := Finset.univ

/-- **No group words.** -/
abbrev plusDI_words : List GroupWordNode := []

/-- **No coupon of the untyped datum carries a strand.** -/
abbrev plusDI_carries : Fin (plusRD X R ex).signature.coupons → Bool := fun _ => false

/-- **No island.** -/
abbrev plusDI_island : CExpr (plusRD X R ex).signature → Bool := fun _ => false

variable (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X R ex)

/-- **The slot operation `φ` of the expansion** (Section 14.10). -/
abbrev plusDI_op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
    Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth :=
  plusOp X R ex Cp finite hcoupon

/-- **`φ` is a Mal'tsev operation.** -/
theorem plusDI_hmal : IsMalTsev (plusDI_op X R ex Cp finite hcoupon) := (plusOp_spec X R ex Cp finite hcoupon).1

/-- **`φ` preserves the supports of all members of the family of the labelled frame.** -/
theorem plusDI_hfam : ∀ m (F : (Fin m → Fin (plusTDatum X R ex).slotWidth) → (routeLetters X).K.K),
    F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex))
      (plusTwist X R ex) (plusAct X R ex)).functions m → PreservesRelation (plusDI_op X R ex Cp finite hcoupon)
        (fun a => F a ≠ 0) :=
  (plusOp_spec X R ex Cp finite hcoupon).2

/-- **`φ` is a slot operation of the frame of all sorts.** -/
theorem plusDI_hop : TwistOperation ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ)
    (plusDI_op X R ex Cp finite hcoupon) :=
  plusTwistOperation (le_refl _) (plusDI_hmal X R ex Cp finite hcoupon) (plusDI_hfam X R ex Cp finite hcoupon)

/-! ## The facts of the datum -/

/-- The twist laws at the action on the lists. -/
theorem plusDI_hA : TwistLaws (plusTDatum X R ex) (plusTwist X R ex) (plusAct X R ex) := plusTwist_lawsAct X R ex

/-- The twist of the identity is the identity. -/
theorem plusDI_hA1 : plusTwist X R ex 1 = 1 := (plusTwist_lawsAct X R ex).one

/-- The typed letters are twisted by the copy reorders. -/
theorem plusDI_hT : TwistsLetters (plusTwist X R ex)
    (routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X))
    (plusTD_laws X R ex) :=
  plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- The permutation of a dual letter is the inverse. -/
theorem plusDI_mate : ∀ x : Letter, routePerm X (x.1, !x.2) = (routePerm X x)⁻¹ :=
  tablePerm_dual D DL DR C X.fixed X.finite

/-- The entries of the untyped datum lie in the range of the section. -/
theorem plusDI_hf₀ : ∀ z ∈ (plusCore X R ex).complexData.entries,
    (routeLetters X).K.complexEmbedding (rangeSection (routeLetters X).K z) = z :=
  plusCore_rangeSection X R ex

/-- The entries of the typed datum lie in the range of the section. -/
theorem plusDI_hf : ∀ z ∈ (plusTD X R ex).complexData.entries,
    (routeLetters X).K.complexEmbedding (rangeSection (routeLetters X).K z) = z :=
  plusTD_rangeSection X R ex

/-- The laws of the untyped datum. -/
theorem plusDI_laws₀ : (plusRD X R ex).Laws := plusRD_laws X R ex

/-- Every untyped letter has a reader. -/
theorem plusDI_hpos : ∀ a, 0 < plusDI_readers X R ex a := fun a => plusRD_readerCount_pos X R ex a

/-- Every typed letter has a reader. -/
theorem plusDI_hcount : ∀ x, 0 < (plusTDatum X R ex).readerCount x := plusTD_readerCount_posT X R ex

/-- The copy permutations of the lifts are the actions of the twists on the global slots. -/
theorem plusDI_hτ : SlotTwist (𝐓𝐋𝐔) (plusTwist X R ex) (plusAct X R ex) (plusDI_readers X R ex)
    (plusDI_hreaders X R ex) (plusTau X R ex) :=
  plusSlotTwist X R ex

/-- All sorts are in the frame. -/
theorem plusDI_hΦall : ∀ x, (plusTDatum X R ex).letterSort x ∈ plusDI_Phi X R ex := fun _ => Finset.mem_univ _

/-- The copy permutations keep the frame of all sorts. -/
theorem plusDI_hτΦ : ∀ t x, (plusTau X R ex t x).1 ∈ plusDI_Phi X R ex ↔ x.1 ∈ plusDI_Phi X R ex :=
  fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)

/-- The action of a twist fixes the identity list. -/
theorem plusDI_hact1 : ∀ t, plusAct X R ex t 1 = 1 := plusAct_unit X R ex

/-- The readers are twisted by the copy reorders. -/
theorem plusDI_hR : TwistsReaders (plusTwist X R ex) (𝐓𝐋𝐔) (plusDI_readers X R ex) (plusDI_hreaders X R ex) :=
  plusTwistsReaders X R ex

/-- The lifts act on the sorts of the typed letters as on the slot permutations. -/
theorem plusDI_hS : (𝐓𝐋𝐔).ActsOnSorts (plusDI_readers X R ex) (plusDI_hreaders X R ex) (plusAct X R ex) :=
  plusActsOnSorts X R ex

/-- The coupons of the typed datum are the typed coupons of the untyped datum. -/
theorem plusDI_Hc : TypedCouponsOf (plusTD X R ex) (routePerm X) (plusCore X R ex) := plusTypedCouponsOf X R ex

/-- The field map of the fold: the identity, with the complex embedding. -/
theorem plusDI_hφ : ∀ x, (routeLetters X).K.complexEmbedding ((RingHom.id (routeLetters X).K.K) x) =
    (routeLetters X).K.complexEmbedding x := fun _ => rfl

/-- The typed datum has a slot. -/
theorem plusDI_hq₀ : 0 < (plusTDatum X R ex).slotWidth := plusTD_slotWidth_pos X R ex

end SymPlGH.Paper.Section14Record
