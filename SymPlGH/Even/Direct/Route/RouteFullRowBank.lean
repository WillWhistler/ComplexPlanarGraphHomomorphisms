module

public import SymPlGH.Even.Direct.Route.RouteTypedDatum
public import SymPlGH.Evaluation.Odd.Record.Row.RowBankLiftedBlocks

/-!
# The bank of the full rows at the lifts of the route

Lemma 14.37 (Lemmas 14.34 and 14.37), at the lifts of the letters
(Lemma 14.24).

At the datum of the typed names of the route the lifted letters are twisted by the copy reorders, letters and readers
alike (`routeTD_twistsLetters`, `routeTD_twistsReaders`, the route instances of `typedTwist_twistsLetters` and
`typedTwist_twistsReaders`; `twistsReaders_congr` changes the count of the readers). So the full row of every consistent
node at lifts keeping the selected parts is zero or a multiple of the full bank vector of two stored lists
(`inLines_fullRowOfL`), and over the finite group of lifts one finite bank of nonzero full rows, each at one input
block and one output column, contains all of them (`routeTD_fullRowBank`, from `exists_fullRowBankL_blocks`), together
with the full rows of the consistent nodes of the typed datum itself (`inLines_fullRowOf`, the lift `1`). No finite type
is used: at lifts a full row is fixed by two corners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {A : H → Matrix R.Reg R.Reg L.K}

/-- **The twist of the readers does not depend on their count**: two counts of the readers of the lifted letters,
through their two identifications, are twisted alike. -/
theorem twistsReaders_congr {readers readers' : Fin n → ℕ}
    {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {hreaders' : ∀ l a, R.readerCount (T.lo l a) = readers' a}
    (h : TwistsReaders A T readers hreaders) : TwistsReaders A T readers' hreaders' := by
  intro a b d i'
  have e : readers' a = readers a := (hreaders' b a).symm.trans (hreaders b a)
  have key : ∀ l, T.liftedReader readers' hreaders' l a i' = T.liftedReader readers hreaders l a (finCongr e i') := by
    intro l
    have hi : finCongr (hreaders' l a).symm i' = finCongr (hreaders l a).symm (finCongr e i') := Fin.ext rfl
    unfold LiftedLetters.liftedReader
    rw [hi]
  rw [key b, key d]
  exact h a b d (finCongr e i')

end SymPlGH.Evaluation.Odd.Record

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

/-- **The typed letters of the route are twisted by the copy reorders** (Lemma 14.24; `typedTwist_twistsLetters`): the
passage of a lifted letter at the lift `d` is its passage at the lift `b` conjugated by the twist of `d⁻¹ b`. -/
theorem routeTD_twistsLetters (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (hcons : ∀ n, s (n, false) = tablePerm D DL DR C X.fixed X.finite (n, false))
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (laws : ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Laws) :
    TwistsLetters (routeTwist X R)
      (routeLifted (routeTD X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) s) laws :=
  typedTwist_twistsLetters (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) s hcons mate (routeTD_rangeSection X R) laws
    (fun t i j => rangeSection_spec _ (routeTwistMem X t i j))

/-- **The readers of the typed letters of the route are twisted by the copy reorders** (Lemma 14.24;
`typedTwist_twistsReaders`), at every count of the readers of the untyped letters. -/
theorem routeTD_twistsReaders (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (readers : Fin (2 * (routeKeyData X R).names.length) → ℕ)
    (hreaders : ∀ l a,
      ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).readerCount
        ((routeLifted (routeTD X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) s).lo l a) =
          readers a) :
    TwistsReaders (routeTwist X R)
      (routeLifted (routeTD X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) s)
      readers hreaders :=
  twistsReaders_congr (typedTwist_twistsReaders (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) s (routeTD_rangeSection X R)
    (fun t i j => rangeSection_spec _ (routeTwistMem X t i j)))

set_option quotPrecheck false in
local notation "RDat" => (routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option quotPrecheck false in
local notation "RLift" s =>
  routeLifted (routeTD X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) s
set_option quotPrecheck false in
local notation "RAct" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

end SymPlGH.Record.Direct
