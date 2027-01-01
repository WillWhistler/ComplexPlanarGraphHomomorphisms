module

public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Evaluation.Odd.Record.TypedSorts
public import SymPlGH.Evaluation.Odd.Record.TypedSlotTwist
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessWalk

/-!
# The lifts of the letters of `D⁺` (Section 14.10, 'Lifts and names'; Lemma 14.37)

The typed names of the expansion `D⁺` lift the letters of its untyped datum (`routeLiftedU` at `plusTD`, `plusCore`).
At the readers of the untyped letters:

* the copy permutations of the lifts are the actions of the twists on the global slots (`plusSlotTwistR`);
* the lifts act on the sorts of the typed letters as on the slot permutations (`plusActsOnSortsR`);
* the datum letter of the typed letter of a letter at a lift is the lifted letter (`plusWord_hlo`), the permutation of
  a dual letter is the inverse (`plusWord_hmate`), and the typed letter of a dual letter at the lift after the letter
  is the dual of the typed letter (`plusWord_hdual`).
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

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The action of the twists on the slot permutations. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

/-- **The copy permutations of the lifts of `D⁺` are the actions of its twists on the global slots**, at the readers
of the untyped letters. -/
theorem plusSlotTwistR : SlotTwist (𝐓𝐋𝐔) (plusTwist X R ex) (𝐚𝐜𝐭) (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫)
    (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))) :=
  slotTwist_of_readers _ (typedDatum_slotTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
    (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_rangeSection X R ex)
    (fun t i j => rangeSection_spec _ (routeTwistMem X t i j)))

/-- **The lifts of `D⁺` act on the sorts of its typed letters** as on the slot permutations, at the readers of the
untyped letters. -/
theorem plusActsOnSortsR : (𝐓𝐋𝐔).ActsOnSorts (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫) (𝐚𝐜𝐭) :=
  actsOnSorts_of_readers _ (routeLifted_actsOnSorts (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
    (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X))

/-- **The action of the lifts of `D⁺` on the lists of its typed datum**: the conjugation by the copy permutations. -/
def plusAct : Equiv.Perm (ClassVariant D DL DR C) → (plusTDatum X R ex).Perms → (plusTDatum X R ex).Perms := 𝐚𝐜𝐭

/-- **The copy permutations of the lifts of `D⁺` on the global slots of its typed datum.** -/
def plusTau : Equiv.Perm (ClassVariant D DL DR C) →
    Equiv.Perm (Σ s, Fin ((plusTDatum X R ex).slots s)) :=
  copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))

/-- `plusSlotTwistR` at `plusAct` and `plusTau`. -/
theorem plusSlotTwist : SlotTwist (𝐓𝐋𝐔) (plusTwist X R ex) (plusAct X R ex) (fun a => (plusRD X R ex).readerCount a)
    (𝐡𝐫) (plusTau X R ex) :=
  plusSlotTwistR X R ex

/-- `plusActsOnSortsR` at `plusAct`. -/
theorem plusActsOnSorts : (𝐓𝐋𝐔).ActsOnSorts (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫) (plusAct X R ex) :=
  plusActsOnSortsR X R ex

/-- `plusTwist_laws` at `plusAct`. -/
theorem plusTwist_lawsAct : TwistLaws (plusTDatum X R ex) (plusTwist X R ex) (plusAct X R ex) :=
  plusTwist_laws X R ex

/-- **The datum letter of the typed letter of a letter at a lift is the lifted letter.** -/
theorem plusWord_hlo (y : Letter) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) y l) =
      (𝐓𝐋𝐔).lo l (plusLo X R ex y) :=
  lo_routeTypedLetter (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex) y l

/-- **The permutation of the datum letter of a dual letter is the inverse.** -/
theorem plusWord_hmate (y : Letter) :
    (𝐓𝐋𝐔).σ (plusLo X R ex (dualLetter y)) = ((𝐓𝐋𝐔).σ (plusLo X R ex y))⁻¹ :=
  routeLifted_σ_lo_dual (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) y

/-- **The typed letter of a dual letter at the lift after the letter is the dual of the typed letter.** -/
theorem plusWord_hdual (y : Letter) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    routeTypedLetter (routeKeyData X R).names (routePerm X) (dualLetter y) ((𝐓𝐋𝐔).σ (plusLo X R ex y) * l) =
      dualLetter (routeTypedLetter (routeKeyData X R).names (routePerm X) y l) :=
  routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) y l


end SymPlGH.Paper.Section14Record
