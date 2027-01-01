module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeReadings
public import SymPlGH.Evaluation.Odd.Record.NewCrossSymmPairs
public import SymPlGH.Evaluation.Odd.Fine.SecondPairSymmReflect
public import SymPlGH.Evaluation.Odd.Fine.Notation

/-!
# The symmetry of the crossings of the codes of a cell from their frame readings (Section 15)

Lemma 15.17 (the relative crossing of two lifts at independent slot pairs, an ordinary crossing whose square with
the reverse is the identity), Lemma 15.16 and its completion for lifts of one sort (reflection through the erased
exchanges), Section 13 (the slot action `α_g`).

At the cell of a support pair, for two words `U`, `V` with projections `e`, `f`, a crossing `x` of `U` through `V`
and a crossing `y` of `V` through `U`, the expression `FM(f ▷ U) · S FM(x) S* · FM(y) · S FM(V ◁ e) S* −
FM(f ▷ U) · S FM(V ◁ e) S*` of the full members, with the exchange `S` of a second slot pair with the cell, restricts
to two pairs of points as the same expression read on the pairs (`pairs_of_symmDiff`). Its **symmetry readings**
(`RNatCell.SymmReadings`) are its regular readings with the exchanges inserted together or alone and the erased
expression on all tuples; they hold when the compressions satisfy, for every slot permutation `g`, the equation of the
crossing followed by the slot conjugate of the reverse (`RNatCell.TwoPairSymm₂`, with `TwoPairSymm` the case of one
word) and the erased equation holds (`RNatCell.symmReadings_of_twoPairSymm₂`). For the codes of a cell realized on the
words of their lists, the symmetry readings of the crossings cut by the projections, with the frame readings of the
squares of the crossings with the ranges, give the symmetry of the crossings of the codes
(`RNatCell.cellCodes_symm_of_readings`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section Assoc

variable {I₁ I₂ I₃ I₄ : Type} [Fintype I₁] [Fintype I₂] [Fintype I₃] [Fintype I₄]

/-- A reassociation of a product of eight matrices. -/
theorem mul_reassoc_eight {a : Matrix I₁ I₁ ℂ} {d : Matrix I₁ I₁ ℂ} {x : Matrix I₁ I₂ ℂ} {e : Matrix I₂ I₂ ℂ}
    {u : Matrix I₂ I₂ ℂ} {y : Matrix I₂ I₁ ℂ} {a' : Matrix I₁ I₁ ℂ} {d' : Matrix I₁ I₁ ℂ} :
    a * (d * x * e) * (u * y * a') * d' = a * d * x * (e * u) * y * (a' * d') := by
  simp only [Matrix.mul_assoc]

end Assoc

section Bridge

variable {m : ℕ} {w : Fin (m + 2) → Bool} (Dp : Fine.SecondPair (F := S.outer) w) (ρ : S.outer.Tup w)
  (hlit : ∀ s t, s ≠ t → ∀ a b : S.outer.X s,
    passageBlock (S.outer.cross s t) a b = if a = b then 1 else 0)

open scoped Notation.C₀_C₁

include hlit in
/-- **The expression of a double crossing in the frame restricts to the same expression read on two pairs of
points**, the exchange of the second slot pair with the cell becoming the passage of the pins through the pins. -/
theorem pairs_of_symmDiff {Ya Yb Yb' Ya' Yc Ye : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    [Fintype Yb'] [DecidableEq Yb'] [Fintype Ya'] [DecidableEq Ya'] [Fintype Yc] [DecidableEq Yc] [Fintype Ye]
    [DecidableEq Ye]
    {A₁ : Matrix (S.outer.Tup w × Yc) (S.outer.Tup w × Yb) ℂ} {A₂ : Matrix (S.outer.Tup w × Yb) (S.outer.Tup w × Yb') ℂ}
    {A₃ : Matrix (S.outer.Tup w × Yb') (S.outer.Tup w × Ya') ℂ}
    {A₄ : Matrix (S.outer.Tup w × Ya') (S.outer.Tup w × Ya) ℂ}
    {A₅ : Matrix (S.outer.Tup w × Yc) (S.outer.Tup w × Ye) ℂ} {A₆ : Matrix (S.outer.Tup w × Ye) (S.outer.Tup w × Ya) ℂ}
    {g₁ : Matrix (oneSlotPt S × Yc) (oneSlotPt S × Yb) ℂ} {g₂ : Matrix (oneSlotPt S × Yb) (oneSlotPt S × Yb') ℂ}
    {g₃ : Matrix (oneSlotPt S × Yb') (oneSlotPt S × Ya') ℂ} {g₄ : Matrix (oneSlotPt S × Ya') (oneSlotPt S × Ya) ℂ}
    {g₅ : Matrix (oneSlotPt S × Yc) (oneSlotPt S × Ye) ℂ} {g₆ : Matrix (oneSlotPt S × Ye) (oneSlotPt S × Ya) ℂ}
    (h₁ : A₁ * Dp.frameEmb ρ Yb = Dp.frameEmb ρ Yc * Fine.SecondPair.pairLift g₁)
    (h₂ : A₂ * Dp.frameEmb ρ Yb' = Dp.frameEmb ρ Yb * Fine.SecondPair.pairLift g₂)
    (h₃ : A₃ * Dp.frameEmb ρ Ya' = Dp.frameEmb ρ Yb' * Fine.SecondPair.pairLift g₃)
    (h₄ : A₄ * Dp.frameEmb ρ Ya = Dp.frameEmb ρ Ya' * Fine.SecondPair.pairLift g₄)
    (h₅ : A₅ * Dp.frameEmb ρ Ye = Dp.frameEmb ρ Yc * Fine.SecondPair.pairLift g₅)
    (h₆ : A₆ * Dp.frameEmb ρ Ya = Dp.frameEmb ρ Ye * Fine.SecondPair.pairLift g₆)
    (hz : Fine.symmDiff (S.outer.swapExchange w Dp.P₀ C₀ * S.outer.swapExchange w Dp.P₁ C₁) A₁ A₂ A₃ A₄ A₅ A₆ = 0) :
    Fine.SecondPair.pairLift (F := S.outer) g₁ *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * Fine.SecondPair.pairLift (F := S.outer) g₂ *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Yb' Yb' ℂ))) * Fine.SecondPair.pairLift (F := S.outer) g₃ *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Ya' Ya' ℂ)) * Fine.SecondPair.pairLift (F := S.outer) g₄ *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Ya Ya ℂ))) -
      Fine.SecondPair.pairLift (F := S.outer) g₅ *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Ye Ye ℂ)) * Fine.SecondPair.pairLift (F := S.outer) g₆ *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Ya Ya ℂ))) = 0 := by
  have c : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      {M : Matrix (S.outer.Tup w × Y₂) (S.outer.Tup w × Y₁) ℂ} {g : Matrix (oneSlotPt S × Y₂) (oneSlotPt S × Y₁) ℂ},
      M * Dp.frameEmb ρ Y₁ = Dp.frameEmb ρ Y₂ * Fine.SecondPair.pairLift g →
      ((S.outer.swapExchange w Dp.P₀ C₀ * S.outer.swapExchange w Dp.P₁ C₁) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * M *
          ((S.outer.swapExchange w Dp.P₀ C₀ * S.outer.swapExchange w Dp.P₁ C₁)ᴴ ⊗ₖ (1 : Matrix Y₁ Y₁ ℂ)) *
          Dp.frameEmb ρ Y₁ =
        Dp.frameEmb ρ Y₂ * ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Fine.SecondPair.pairLift g *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Y₁ Y₁ ℂ))) := fun {Y₁ Y₂} _ _ _ _ {M g} hM =>
    Fine.intertwine_mul (Fine.intertwine_mul (exchange_frameEmb Dp ρ hlit Y₂) hM) (exchange_adj_frameEmb Dp ρ hlit Y₁)
  have t := Fine.intertwine_sub
    (Fine.intertwine_mul (Fine.intertwine_mul (Fine.intertwine_mul h₁ (c h₂)) h₃) (c h₄))
    (Fine.intertwine_mul h₅ (c h₆))
  exact Fine.eq_zero_of_intertwine (Dp.frameEmb_iso ρ Yc) t hz

end Bridge

namespace RNatCell

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The symmetry readings of a crossing and a reverse crossing** of the words of the cell, with projections `a` of
the output of the crossing and `d` at the second pair, at the second slot pair `Dp`: the regular readings of the
expression `FM(a) · S FM(x) S* · FM(y) · S FM(d) S* − FM(a) · S FM(d) S*` with the exchanges of the second slot pair
with the cell inserted together, with the first erased and with the second erased, and the vanishing of the
expression with both erased. -/
def SymmReadings (Dp : Fine.SecondPair (F := S.outer) Y.O.sort) {U V : (onePairRead Y).𝒜} (a : V ⊗ U ⟶ V ⊗ U)
    (x : U ⊗ V ⟶ V ⊗ U) (y : V ⊗ U ⟶ U ⊗ V) (d : V ⊗ U ⟶ V ⊗ U) : Prop :=
  (S.outer.regularProjectionOn Y.O.sort ⊗ₖ
      (1 : Matrix ((onePairRead Y).idx (V ⊗ U)) ((onePairRead Y).idx (V ⊗ U)) ℂ)) *
      Fine.symmDiff (S.outer.swapExchange Y.O.sort Dp.P₀ (Fin.natAdd _ 0) *
        S.outer.swapExchange Y.O.sort Dp.P₁ (Fin.natAdd _ 1)) (wireFM Y a) (wireFM Y x) (wireFM Y y) (wireFM Y d)
        (wireFM Y a) (wireFM Y d) = 0 ∧
    (S.outer.regularProjectionOn Y.O.sort ⊗ₖ
        (1 : Matrix ((onePairRead Y).idx (V ⊗ U)) ((onePairRead Y).idx (V ⊗ U)) ℂ)) *
      Fine.symmDiff (S.outer.swapExchange Y.O.sort Dp.P₁ (Fin.natAdd _ 1)) (wireFM Y a) (wireFM Y x) (wireFM Y y)
        (wireFM Y d) (wireFM Y a) (wireFM Y d) = 0 ∧
    (S.outer.regularProjectionOn Y.O.sort ⊗ₖ
        (1 : Matrix ((onePairRead Y).idx (V ⊗ U)) ((onePairRead Y).idx (V ⊗ U)) ℂ)) *
      Fine.symmDiff (S.outer.swapExchange Y.O.sort Dp.P₀ (Fin.natAdd _ 0)) (wireFM Y a) (wireFM Y x) (wireFM Y y)
        (wireFM Y d) (wireFM Y a) (wireFM Y d) = 0 ∧
    wireFM Y a * wireFM Y x * wireFM Y y * wireFM Y d - wireFM Y a * wireFM Y d = 0

/-- **A double crossing of the words of the cell from its symmetry readings, read on two pairs of points**: the
crossing, then the reverse at the second pair, cut by the projections, is the cut. -/
theorem pairs_of_symmReadings (Dp : Fine.SecondPair (F := S.outer) Y.O.sort) {U V : (onePairRead Y).𝒜}
    {a : V ⊗ U ⟶ V ⊗ U} {x : U ⊗ V ⟶ V ⊗ U} {y : V ⊗ U ⟶ U ⊗ V} {d : V ⊗ U ⟶ V ⊗ U} (ha : (onePairRead Y).act a)
    (hx : (onePairRead Y).act x) (hy : (onePairRead Y).act y) (hd : (onePairRead Y).act d)
    (hr : Y.SymmReadings Dp a x y d) :
    Fine.SecondPair.pairLift (F := S.outer) ((onePairRead Y).read a) *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix ((onePairRead Y).idx (V ⊗ U)) ((onePairRead Y).idx (V ⊗ U)) ℂ)) *
          Fine.SecondPair.pairLift (F := S.outer) ((onePairRead Y).read x) *
          (pairPassage (pinCarrier S) ⊗ₖ
            (1 : Matrix ((onePairRead Y).idx (U ⊗ V)) ((onePairRead Y).idx (U ⊗ V)) ℂ))) *
        Fine.SecondPair.pairLift (F := S.outer) ((onePairRead Y).read y) *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix ((onePairRead Y).idx (V ⊗ U)) ((onePairRead Y).idx (V ⊗ U)) ℂ)) *
          Fine.SecondPair.pairLift (F := S.outer) ((onePairRead Y).read d) *
          (pairPassage (pinCarrier S) ⊗ₖ
            (1 : Matrix ((onePairRead Y).idx (V ⊗ U)) ((onePairRead Y).idx (V ⊗ U)) ℂ))) =
      Fine.SecondPair.pairLift (F := S.outer) ((onePairRead Y).read a) *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix ((onePairRead Y).idx (V ⊗ U)) ((onePairRead Y).idx (V ⊗ U)) ℂ)) *
          Fine.SecondPair.pairLift (F := S.outer) ((onePairRead Y).read d) *
          (pairPassage (pinCarrier S) ⊗ₖ
            (1 : Matrix ((onePairRead Y).idx (V ⊗ U)) ((onePairRead Y).idx (V ⊗ U)) ℂ))) := by
  have z := Dp.symmDiff_eq_zero (fun s => (Y.O.full s).le) (cellLastTwo_ne Y) (Fine.pairOpened_lastPairOpen _ _)
    (Fine.pairOpened_lastPairOpen _ _) (Fine.pairOpened_lastPairOpen _ _) (Fine.pairOpened_lastPairOpen _ _)
    (Fine.pairOpened_lastPairOpen _ _) (Fine.pairOpened_lastPairOpen _ _) (wireFM_regular Y ha)
    (wireFM_regular Y hx) (wireFM_regular Y hy) (wireFM_regular Y hd) (wireFM_regular Y ha) (wireFM_regular Y hd)
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  have p := pairs_of_symmDiff Dp (Fine.SecondPair.baseTup Y.O.full)
    (fun s t hst a b => outer_cross_block (Ne.symm hst) a b)
    (wireFM_frameEmb Y Dp _ a) (wireFM_frameEmb Y Dp _ x) (wireFM_frameEmb Y Dp _ y) (wireFM_frameEmb Y Dp _ d)
    (wireFM_frameEmb Y Dp _ a) (wireFM_frameEmb Y Dp _ d) z
  exact sub_eq_zero.mp p

/-- **The full member of a composite of actual maps is the product of the full members.** -/
theorem wireFM_comp {U V W : (onePairRead Y).𝒜} {f : U ⟶ V} {g : V ⟶ W} (hf : (onePairRead Y).act f)
    (hg : (onePairRead Y).act g) : wireFM Y (f ≫ g) = wireFM Y g * wireFM Y f :=
  cellFullMember_comp Y hf hg

/-- The compression of the full member of a map of the words of the cell is the compression of its full member at the
cell. -/
theorem cmpFM_eq {U V : (onePairRead Y).𝒜} (g : U ⟶ V) : cmpFM Y g = FrameBank.cmp (R := Y.O.res) (wireFM Y g) :=
  rfl

/-- **The compression of a composite of actual maps is the product of the compressions.** -/
theorem cmp_wireFM_comp {U V W : (onePairRead Y).𝒜} {f : U ⟶ V} {g : V ⟶ W} (hf : (onePairRead Y).act f)
    (hg : (onePairRead Y).act g) : FrameBank.cmp (R := Y.O.res) (wireFM Y (f ≫ g)) =
      FrameBank.cmp (R := Y.O.res) (wireFM Y g) * FrameBank.cmp (R := Y.O.res) (wireFM Y f) := by
  rw [wireFM_comp Y hf hg, FrameBank.cmp_mul ((regularMat_iff_regular Y.O.res).1 (wireFM_regular Y hf))]

/-- **The two-pair symmetry of a crossing and a reverse crossing** (Lemma 15.17): for words `U`, `V` with projections
`e`, `f`, a crossing `x` of `U` through `V` and a crossing `y` of `V` through `U`, for every slot permutation `g`,
with `A = f ⊗ α_g(e)` and `B = α_g(e) ⊗ f` in the regular reading, the slot conjugate of `x` after `y`, between `A`,
`B` and `A`, is `A`. For one word it is `TwoPairSymm`. -/
def TwoPairSymm₂ {U V : (onePairRead Y).𝒜} (e : U ⟶ U) (f : V ⟶ V) (x : U ⊗ V ⟶ V ⊗ U) (y : V ⊗ U ⟶ U ⊗ V) :
    Prop :=
  ∀ g : SlotPerm (S.outer.slotCount Y.O.sort),
    (cmpFM Y (f ▷ U) * kronConj (Y.O.res.α g) (cmpFM Y (V ◁ e))) * kronConj (Y.O.res.α g) (cmpFM Y x) *
        (kronConj (Y.O.res.α g) (cmpFM Y (e ▷ V)) * cmpFM Y (U ◁ f)) * cmpFM Y y *
          (cmpFM Y (f ▷ U) * kronConj (Y.O.res.α g) (cmpFM Y (V ◁ e))) =
      cmpFM Y (f ▷ U) * kronConj (Y.O.res.α g) (cmpFM Y (V ◁ e))

/-- **The symmetry readings of a crossing and a reverse crossing, cut by projections, from their two-pair
symmetry** (Section 15): the exchanges of the second slot pair with the cell are slot exchanges, so the
regular readings with one or two exchanges are the two-pair symmetry at the slot permutations and at their product;
the reading with both erased is the equation of the double crossing at the cell. -/
theorem symmReadings_of_twoPairSymm₂ (Dp : Fine.SecondPair (F := S.outer) Y.O.sort) {U V : (onePairRead Y).𝒜}
    {e : U ⟶ U} {f : V ⟶ V} {x : U ⊗ V ⟶ V ⊗ U} {y : V ⊗ U ⟶ U ⊗ V} (he : (onePairRead Y).act e)
    (hf : (onePairRead Y).act f) (hx : (onePairRead Y).act x) (hy : (onePairRead Y).act y)
    (h : Y.TwoPairSymm₂ e f x y)
    (herased : (V ◁ e) ≫ ((f ▷ U) ≫ y ≫ (U ◁ f)) ≫ ((e ▷ V) ≫ x ≫ (V ◁ e)) ≫ (f ▷ U) = (V ◁ e) ≫ (f ▷ U)) :
    Y.SymmReadings Dp (f ▷ U) ((e ▷ V) ≫ x ≫ (V ◁ e)) ((f ▷ U) ≫ y ≫ (U ◁ f)) (V ◁ e) := by
  have aR := (onePairRead Y).act_whiskerRight hf U
  have aL := (onePairRead Y).act_whiskerLeft V he
  have aR' := (onePairRead Y).act_whiskerRight he V
  have aL' := (onePairRead Y).act_whiskerLeft U hf
  have ax : (onePairRead Y).act ((e ▷ V) ≫ x ≫ (V ◁ e)) :=
    (onePairRead Y).act_comp aR' ((onePairRead Y).act_comp hx aL)
  have ay : (onePairRead Y).act ((f ▷ U) ≫ y ≫ (U ◁ f)) :=
    (onePairRead Y).act_comp aR ((onePairRead Y).act_comp hy aL')
  have reg : ∀ {Z₁ Z₂ : (onePairRead Y).𝒜} {k : Z₁ ⟶ Z₂}, (onePairRead Y).act k →
      FrameBank.Regular (R := Y.O.res) (wireFM Y k) := fun hk =>
    (regularMat_iff_regular Y.O.res).1 (wireFM_regular Y hk)
  have hc : ∀ g : SlotPerm (S.outer.slotCount Y.O.sort),
      FrameBank.cmp (R := Y.O.res) (wireFM Y (f ▷ U)) *
          kronConj (Y.O.res.α g) (FrameBank.cmp (R := Y.O.res) (wireFM Y ((e ▷ V) ≫ x ≫ (V ◁ e)))) *
          FrameBank.cmp (R := Y.O.res) (wireFM Y ((f ▷ U) ≫ y ≫ (U ◁ f))) *
          kronConj (Y.O.res.α g) (FrameBank.cmp (R := Y.O.res) (wireFM Y (V ◁ e))) =
        FrameBank.cmp (R := Y.O.res) (wireFM Y (f ▷ U)) *
          kronConj (Y.O.res.α g) (FrameBank.cmp (R := Y.O.res) (wireFM Y (V ◁ e))) := by
    intro g
    have hu : (Y.O.res.α g)ᴴ * Y.O.res.α g = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (Y.O.res.α_unitary g)
    have hg := h g
    simp only [cmpFM_eq] at hg
    rw [cmp_wireFM_comp Y aR' ((onePairRead Y).act_comp hx aL), cmp_wireFM_comp Y hx aL,
      cmp_wireFM_comp Y aR ((onePairRead Y).act_comp hy aL'), cmp_wireFM_comp Y hy aL', kronConj_mul hu,
      kronConj_mul hu]
    rw [mul_reassoc_eight]
    exact hg
  obtain ⟨g₀, e₀⟩ := Fine.exists_slotExchange_eq_swapExchange (F := S.outer) (sort := Y.O.sort)
    (b := Dp.P₀) (a := Fin.natAdd _ 0) (Dp.hP₀.trans Dp.hC₀.symm)
  obtain ⟨g₁, e₁⟩ := Fine.exists_slotExchange_eq_swapExchange (F := S.outer) (sort := Y.O.sort)
    (b := Dp.P₁) (a := Fin.natAdd _ 1) (Dp.hP₁.trans Dp.hC₁.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have z := Fine.symmReading₂_eq_zero (reg aR) (reg ax) (reg ay) (reg aL) (reg aR) (reg aL) g₀ g₁ (hc (g₀ * g₁))
    rw [e₀, e₁] at z
    exact z
  · have z := Fine.symmReading_eq_zero (reg aR) (reg ax) (reg ay) (reg aL) (reg aR) (reg aL) g₁ (hc g₁)
    rw [e₁] at z
    exact z
  · have z := Fine.symmReading_eq_zero (reg aR) (reg ax) (reg ay) (reg aL) (reg aR) (reg aL) g₀ (hc g₀)
    rw [e₀] at z
    exact z
  · have l := congrArg (wireFM Y) herased
    rw [wireFM_comp Y aL ((onePairRead Y).act_comp ay ((onePairRead Y).act_comp ax aR)),
      wireFM_comp Y ay ((onePairRead Y).act_comp ax aR), wireFM_comp Y ax aR, wireFM_comp Y aL aR] at l
    rw [sub_eq_zero]
    simpa only [Matrix.mul_assoc] using l

variable (Lc : RNatSort → LeftOpenedCode S) (X : ∀ t, RealizedCode (onePairRead Y) (cellCodes Y Lc t))

/-- **(Section 15) for the codes of a cell from their readings** (Lemma 15.17): the frame readings of the squares of the
crossings, cut by the ranges, with the ranges, and the symmetry readings of the crossings cut by the projections, give
the symmetry of the crossings of the codes. -/
theorem cellCodes_symm_of_readings
    (hrE : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (X s).l) (X t).range
      ((X s).cutCab (WireTree.ofList (X t).l)) ((X s).cutCab (WireTree.ofList (X t).l)))
    (hsym : ∀ s t, Y.SymmReadings (secondPair Y) ((X t).proj ▷ (onePairRead Y).wire (X s).l)
      ((X s).projCut (WireTree.ofList (X t).l)) ((X t).projCut (WireTree.ofList (X s).l))
      ((onePairRead Y).wire (X t).l ◁ (X s).proj)) (s t : RNatSort) :
    newCross (cellCodes Y Lc t) (cellCodes Y Lc s) * ((cellCodes Y Lc t).code.P ⊗ₖ (cellCodes Y Lc s).code.P) =
      (newCross (cellCodes Y Lc s) (cellCodes Y Lc t))ᴴ *
        ((cellCodes Y Lc t).code.P ⊗ₖ (cellCodes Y Lc s).code.P) := by
  have nat : ∀ s t, ∀ b b' : (cellCodes Y Lc s).code.H,
      passageBlock ((cellCodes Y Lc s).cable (cellCodes Y Lc t).word) b b' *
          ((cellCodes Y Lc t).emb * (cellCodes Y Lc t).embᴴ) =
        ((cellCodes Y Lc t).emb * (cellCodes Y Lc t).embᴴ) *
          passageBlock ((cellCodes Y Lc s).cable (cellCodes Y Lc t).word) b b' := fun s t =>
    OpenedCode.cable_carrier_cut _ _ (range_intertwines_cut (kPairRead Y) (X s) (X t)
      (kPairRead_sqE_of_readings Y Lc X hrE s t)).eq
  have hp := Y.pairs_of_symmReadings (secondPair Y)
    ((onePairRead Y).act_whiskerRight (X t).proj_act _) ((X s).projCut_act _) ((X t).projCut_act _)
    ((onePairRead Y).act_whiskerLeft _ (X s).proj_act) (hsym s t)
  exact newCross_symm_of_cut _ _ (nat s t) (nat t s) (cutCable_symm_of_pairs (X s) (X t)
    (fun Z => ⟨cellPairPassMat_unitary' Y Z.obj, cellPairPassMat_unitary Y Z.obj⟩) hp)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
