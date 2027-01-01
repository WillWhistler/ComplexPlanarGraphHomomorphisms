module

public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Even.Direct.Route.RouteMemoHandle
public import SymPlGH.Even.Direct.Route.RouteRailNatural

/-!
# The crossings of the colours at the typed datum of the expansion

The colour wire of a side passes a word from its right, `Y A → A Y` (Section 14.10, 'The expansion of the closed
diagram'). At the typed datum of the expansion the colour is a current that does not move (its permutation is one),
read with its lift: a state is the typed name of a colour at the lift on its left, the letter before a
state is the typed letter at the lift before the letter (`stateLo`), the colour of a state is the typed colour
(`stateCl`), the transition through a letter keeps the colour and passes to the lift before the letter
(`plusStateTr`), and the crossing at a state is the typed coupon of the crossing of its colour with the canonical
letter at the lift of the state (`plusStateTp`).

* `plusStrand`, `plusCur`, `plusSide`: the colours of the two sides, as names.
* `plusTp`: the crossing of the colour of a side from the right with a letter, `[x, A] → [A, x]`, at the datum of the
  expansion; `plusStateTp_input`, `plusStateTp_output`: its words at a state.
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

/-! ## The colours -/

/-- **The colour of a side, as a name.** -/
abbrev plusStrand (b : Bool) : ℕ := (routeTable X R).L.strand b

/-- The colours of the two sides are apart. -/
theorem plusStrand_ne : plusStrand X R false ≠ plusStrand X R true := by
  show (routeTable X R).L.strandL ≠ (routeTable X R).L.strandR
  change (tablePhysicalLabels _).strandL ≠ (tablePhysicalLabels _).strandR
  simp [tablePhysicalLabels]

/-- **A colour**: the colour of one of the two sides. -/
def plusCur (m : ℕ) : Prop := m = plusStrand X R false ∨ m = plusStrand X R true

/-- **The side of a colour.** -/
def plusSide (m : ℕ) : Bool := decide (m = plusStrand X R true)

theorem plusCur_strand (b : Bool) : plusCur X R (plusStrand X R b) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem plusSide_strand (b : Bool) : plusSide X R (plusStrand X R b) = b := by
  cases b
  · exact decide_eq_false (plusStrand_ne X R)
  · exact decide_eq_true rfl

theorem plusStrand_side {m : ℕ} (hm : plusCur X R m) : plusStrand X R (plusSide X R m) = m := by
  rcases hm with rfl | rfl
  · rw [plusSide_strand]
  · rw [plusSide_strand]

/-- The colours are names of the route. -/
theorem plusStrand_mem (b : Bool) : plusStrand X R b ∈ (routeKeyData X R).names := by
  obtain ⟨hL, hR, -⟩ := routeNames_phys X R
  cases b
  · exact hL
  · exact hR

theorem plusCur_mem {m : ℕ} (hm : plusCur X R m) : m ∈ (routeKeyData X R).names := by
  rw [← plusStrand_side X R hm]
  exact plusStrand_mem X R _

/-- **The colours have permutation one**. -/
theorem plusPerm_cur {m : ℕ} (hm : plusCur X R m) :
    routePerm X (canonLetter (routeKeyData X R).names (m, false)) = 1 := by
  have hc : canonLetter (routeKeyData X R).names (m, false) = (m, false) := by
    simp [canonLetter, canonName_of_mem (plusCur_mem X R hm)]
  rw [hc, ← plusStrand_side X R hm]
  exact tablePerm_strand D DL DR C X.fixed X.finite _ false

theorem plusCanon_cur {m : ℕ} (hm : plusCur X R m) : canonName (routeKeyData X R).names m = m :=
  canonName_of_mem (plusCur_mem X R hm)

/-! ## The crossings at the datum of the expansion -/

/-- **The key of the crossing of the colour of the side of `M` from the right with the canonical letter of `x`.** -/
def plusCrossKey (x : Letter) (M : ℕ) : PlusKey :=
  .cross (plusSide X R M) false true false (canonLetter (routeKeyData X R).names x)

theorem plusCrossKey_mem (x : Letter) (M : ℕ) : plusCrossKey X R x M ∈ plusKeysAt X R ex :=
  cross_mem_plusKeys _ _ _ _ _ _ _ (canonName_mem (routeNames_pos X R) x.1)

/-- **The datum coupon of a crossing.** -/
def plusTrIdx (x : Letter) (M : ℕ) : Fin (plusCore X R ex).coupons :=
  plusKeyIdx X R ex (plusCrossKey X R x M) (plusCrossKey_mem X R ex x M)

theorem plusTrIdx_words (x : Letter) (M : ℕ) :
    (plusCore X R ex).couponWords (plusTrIdx X R ex x M) =
      ([canonLetter (routeKeyData X R).names x, (plusStrand X R (plusSide X R M), false)],
        [(plusStrand X R (plusSide X R M), false), canonLetter (routeKeyData X R).names x]) := by
  rw [plusTrIdx, plusKeyIdx_words]
  rfl

/-- The colour of the side of a number, as a letter of the datum. -/
abbrev plusCl (M : ℕ) : Fin (plusRD X R ex).letters := plusLo X R ex (plusStrand X R (plusSide X R M), false)

/-- **The crossing of the colour of the side of `M` with a letter**, a coupon of the datum of the expansion. -/
def plusTp (x : Letter) (M : ℕ) : Fin (plusRD X R ex).signature.coupons :=
  (plusCore X R ex).tableCoupon (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (plusTrIdx X R ex x M)

theorem plusTp_input (x : Letter) (M : ℕ) :
    (plusRD X R ex).signature.input (plusTp X R ex x M) = [plusLo X R ex x, plusCl X R ex M] := by
  rw [plusTp, EvenDatumCore.tableCoupon_input, plusTrIdx_words]
  simp only [List.map_cons, List.map_nil, EvenDatumCore.lo_canonLetter]
  rfl

theorem plusTp_output (x : Letter) (M : ℕ) :
    (plusRD X R ex).signature.output (plusTp X R ex x M) =
      [plusCl X R ex ((fun _ M => M : Letter → ℕ → ℕ) x M), plusLo X R ex x] := by
  rw [plusTp, EvenDatumCore.tableCoupon_output, plusTrIdx_words]
  simp only [List.map_cons, List.map_nil, EvenDatumCore.lo_canonLetter]
  rfl

/-! ## The states -/

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐓𝐃" => plusTD X R ex
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **The transition of a state through a letter**: the same colour, at the lift before the letter. -/
def plusStateTr (x : Letter) (M : ℕ) : ℕ :=
  typedName 𝐕 (stateCur (plusCur X R) (plusStrand X R false) M)
    ((routePerm X (canonLetter 𝐍 x))⁻¹ * stateLift 𝐕 M)

/-- **The crossing at a state**: the typed coupon of the crossing of its colour at its lift. -/
def plusStateTp (x : Letter) (M : ℕ) : Fin ((𝐓𝐃).datum 𝐟 𝐜).signature.coupons :=
  (𝐓𝐃).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
    (.inl (plusTrIdx X R ex x (stateCur (plusCur X R) (plusStrand X R false) M), stateLift 𝐕 M)))

theorem plusCur_stateCur (M : ℕ) : plusCur X R (stateCur (plusCur X R) (plusStrand X R false) M) :=
  cur_stateCur (plusCur_strand X R false) M

theorem plusStateTp_input (x : Letter) (M : ℕ) :
    ((𝐓𝐃).datum 𝐟 𝐜).signature.input (plusStateTp X R ex x M) =
      [stateLo (𝐓𝐃) (routePerm X) M x, stateCl (𝐓𝐃) (routePerm X) (plusCur X R) (plusStrand X R false) M] := by
  have hc := plusCur_stateCur X R M
  have h1 := plusPerm_cur X R hc
  have hx : canonLetter 𝐍 (canonLetter 𝐍 x) = canonLetter 𝐍 x := canonLetter_idem (routeNames_pos X R) x
  have hm : canonLetter 𝐍 (plusStrand X R (plusSide X R (stateCur (plusCur X R) (plusStrand X R false) M)), false) =
      canonLetter 𝐍 (stateCur (plusCur X R) (plusStrand X R false) M, false) := by
    rw [plusStrand_side X R hc]
  rw [plusStateTp, EvenDatumCore.tableCoupon_input, ((plusTypedCouponsOf X R ex).num_spec _).1]
  simp only [typedCouponWords, plusTrIdx_words, List.map_cons, List.map_nil, hx, hm, LiftedCodes.walk, h1,
    one_mul, mul_one, typedWord, mul_inv_cancel_left]
  rfl

theorem plusStateTp_output (x : Letter) (M : ℕ) :
    ((𝐓𝐃).datum 𝐟 𝐜).signature.output (plusStateTp X R ex x M) =
      [stateCl (𝐓𝐃) (routePerm X) (plusCur X R) (plusStrand X R false) (plusStateTr X R x M),
        stateLo (𝐓𝐃) (routePerm X) M x] := by
  have hc := plusCur_stateCur X R M
  have h1 := plusPerm_cur X R hc
  have hx : canonLetter 𝐍 (canonLetter 𝐍 x) = canonLetter 𝐍 x := canonLetter_idem (routeNames_pos X R) x
  have hm : canonLetter 𝐍 (plusStrand X R (plusSide X R (stateCur (plusCur X R) (plusStrand X R false) M)), false) =
      canonLetter 𝐍 (stateCur (plusCur X R) (plusStrand X R false) M, false) := by
    rw [plusStrand_side X R hc]
  rw [plusStateTp, EvenDatumCore.tableCoupon_output, ((plusTypedCouponsOf X R ex).num_spec _).1]
  simp only [typedCouponWords, plusTrIdx_words, List.map_cons, List.map_nil, hx, hm, LiftedCodes.walk, h1,
    one_mul, mul_one, typedWord, stateCl, plusStateTr, stateCur_typedName hc, stateLift_typedName]
  rfl

end SymPlGH.Paper.Section14Record
