module

public import SymPlGH.Even.Direct.Even.EvenFrameTwist
public import SymPlGH.Even.Direct.Route.RouteTypedDatum
public import SymPlGH.Even.Direct.VariantFamily
public import SymPlGH.Even.Direct.Even.EvenRouteCodeInputs
public import SymPlGH.Evaluation.Odd.Record.TypedTwist

/-!
# The labelled twisted resolutions in the physical frame of the route

Lemma 14.35, read in the labelled frame of Lemma 14.24.

* `typedFrameTwist`: the copy reorders of the regular range are a twist of the frame of the datum of the typed names:
  the copy permutation of the slots, the relabelling of the local codes and of their points
  (`copyReorderComp_compSlotImage`).
* `codeTransfer_relabel_mem`: when the local codes are placed through their physical codes (`LocalCode.forget`), the
  transfer of the points of a local code to its relabelled code is the identity of the placement, a member: the copy
  `D_v` and the copy `D_(u v)` are one physical code (Lemma 14.24: the realisable probe has the same physical carrier
  `D_r` at both ends).
* `routeCodePl`, `routeFrameTwist`, `routeTD_parts_of_names_twist`: at the datum of the typed names of the route, its
  codes placed through the local variant family of placed exchanges (`variantFamily`, the entrance exchange family
  pulled back along `LocalCode.forget`) and its twist the copy reorders (`routeTwist`), the frame parts of
  `EvenDatumCore.parts_of_names` together with the physical realization of the labelled twisted resolutions, for one
  physical frame and one family of code legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open PhysicalFrame

/-! ## The copy reorders as a twist of the frame -/

section Typed

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {names : List ℕ} {dimOf : ℕ → ℕ}
  (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R) (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The copy reorders are a twist of the frame of the datum of the typed names** (Lemma 14.24): the slot
`k` of the copy `D_v` moves to the slot `k` of the copy `D_(t v)`, the local codes and their points are relabelled, and
the copy reorder of the regular range moves the compressed slot images accordingly. -/
def typedFrameTwist
    (hfA : ∀ t i j, L.complexEmbedding (f (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j)) =
      copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j) :
    EvenDatumCore.FrameTwist (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
        carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact)
      (f := f) (conj := conj)
      (typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj) where
  σ t := copySlotPerm sort (slotCount_relabel_of_full sort F₀ full) t
  πs t := relabelEquiv t
  πx t := relabelPointEquiv F₀ t
  sort_move t i := sort_copySlotPerm sort (slotCount_relabel_of_full sort F₀ full) t i
  move t c i := by
    have h := copyReorderComp_compSlotImage F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t c i
    rw [← embMat_typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj hfA t] at h
    exact h

end Typed

/-! ## The copies placed as one physical code -/

section Transfer

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr}

/-- **A copy and its relabelled copy are one physical code at a placement through the physical codes** (Lemma 14.24: the
realisable probe has the same physical carrier `D_r` at both ends): when the local codes are placed through
their physical codes, the transfer of the points of a local code to its relabelled code is the identity of the
placement, a member. -/
theorem codeTransfer_relabel_mem (codePl₀ : ∀ c : EntranceCode, PortPlacement Rp (F₀.X c)) (u : Equiv.Perm R)
    (s : LocalCode R) :
    codeTransfer (F := localFamily (R := R) F₀) (relabelEquiv u) (relabelPointEquiv F₀ u) s ∈
      Rp.currentCodeMapBank (shores (codePl₀ (LocalCode.forget s)).word)
        (shores (codePl₀ (LocalCode.forget (relabelEquiv u s))).word) (currents (codePl₀ (LocalCode.forget s)).word)
        (currents (codePl₀ (LocalCode.forget (relabelEquiv u s))).word) (codePl₀ (LocalCode.forget s)).wordChart
        (codePl₀ (LocalCode.forget (relabelEquiv u s))).wordChart := by
  cases s with
  | inl v =>
    refine (congrArg (· ∈ _) ?_).mp (codePl₀ .classCode).wordChart_wire
    ext y x
    rw [Matrix.one_apply]
    rfl
  | inr b =>
    refine (congrArg (· ∈ _) ?_).mp (codePl₀ (LocalCode.forget (.inr b : LocalCode R))).wordChart_wire
    ext y x
    rw [Matrix.one_apply]
    rfl

end Transfer

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) {E : ExactFieldPresentation} (lift : D.presentation.field.K →+* E.K)
  (keep : ∀ z, E.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

/-- **The placements of the local codes of the route**: the codes of the local variant family of placed exchanges on
the local palette with extended coefficients, each local code placed through its physical code. -/
abbrev routeCodePl (s : (routeTD X R).sorts) :
    PortPlacement (localExt D.residuePalette period lift) ((routeTD X R).family.X s) :=
  ExchangeFamily.localPlacement (variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C))
    period lift keep s

/-- **The twist of the frame of the datum of the typed names of the route**: its copy reorders
(`typedFrameTwist`). -/
def routeFrameTwist :
    (routeTD X R).FrameTwist (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeTwist X R) :=
  typedFrameTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (fun t i j => rangeSection_spec _ (routeTwistMem X t i j))

set_option quotPrecheck false in
local notation "RTD" => routeTD X R
set_option quotPrecheck false in
local notation "RDat" => (routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option quotPrecheck false in
local notation "RPal" => localExt D.residuePalette period lift
set_option quotPrecheck false in
local notation "RCP" => routeCodePl X R lift keep
set_option quotPrecheck false in
local notation "RWord" => SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter RPal)
set_option quotPrecheck false in
local notation "RNames" => typedNames (ClassVariant D DL DR C) (routeKeyData X R).names

end Route

end SymPlGH.Record.Direct
