module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellActDNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPassReturnNat
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The strands of the vacuum lifts are natural for the left chart actions of the blocks on `dᵛ` (Lemmas 15.16 and 15.17)

Lemma 15.16 (the anchor rule on the block of a position; the cancellation of a cut letter), Lemma 15.17 (the
`C`-actions are natural for the code passages).

The left action `cellActDv b : B_b ⊗ dᵛ → dᵛ` is cut by the position of the cell on the left of its output, not on the
right, so the anchor rule at the position does not apply to it directly; its tensor with the dual letter followed by
the right action of the position does, and the cut dual letter cancels (the Gram of the cut cup is invertible).

* `Chains.state_capActL_cut`: **the coevaluation cut by `e` on both sides beside a state of `W`, followed by the left
  action through the evaluation, is `e` times the state** (the snake identity of `W`);
* `Detectors.Alpha.Realized.natural_of_scaledCutCancel`: **the anchor rule at a position through the cancellation of a
  cut letter, for a map carrying the product state to a nonzero multiple of the cut state**;
* `RNatCell.cellActDv_state`: **the left `C`-action of a block on `dᵛ` carries the product state of `B_b ⊗ dᵛ` to the
  state of `dᵛ` cut by the position of the cell, times the scale of the chart**;
* `RNatCell.strand_natural_cellActDv`: **the strand of every vacuum lift passes the left `C`-action of every block on
  `dᵛ`**;
* `RNatCell.return_natural_cellActDv`: **the return of the strand over `dᵛ` is natural for the action**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The coevaluation cut by `e` on both sides beside a state of `W`, followed by the left action through the
evaluation, is `e` times the state** (the snake identity of the wire), read on `W ⊗ 1` and `(W ⊗ 1) ⊗ (Wᵛ ⊗ 1)`
through a map `R` reading as the left action between the unitors. -/
theorem state_capActL_cut {W Wd : C} (capd : 𝟙_ C ⟶ W ⊗ Wd) (ev : Wd ⊗ W ⟶ 𝟙_ C)
    (hsn : (λ_ W).inv ≫ (capd ▷ W) ≫ (α_ W Wd W).hom ≫ (W ◁ ev) ≫ (ρ_ W).hom = 𝟙 W)
    (e : 𝟙_ C ⟶ 𝟙_ C) (he : e ≫ e = e)
    (R : ((W ⊗ 𝟙_ C) ⊗ (Wd ⊗ 𝟙_ C)) ⊗ (W ⊗ 𝟙_ C) ⟶ W ⊗ 𝟙_ C)
    (hR : (((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) ▷ (W ⊗ 𝟙_ C)) ≫ R =
      ((W ⊗ Wd) ◁ (ρ_ W).hom) ≫ dualLeftAct ev ≫ (ρ_ W).inv) (t : 𝟙_ C ⟶ W ⊗ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (((capd ≫ lact e (W ⊗ Wd) ≫ ract e (W ⊗ Wd)) ≫ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) ⊗ₘ t) ≫ R =
      e ≫ t := by
  have h1 := state_lact_ract capd e he
  have h2 : ((capd ≫ lact e (W ⊗ Wd) ≫ ract e (W ⊗ Wd)) ≫ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) ⊗ₘ t =
      (𝟙_ C ◁ t) ≫ (e ▷ (W ⊗ 𝟙_ C)) ≫ (capd ▷ (W ⊗ 𝟙_ C)) ≫
        (((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) ▷ (W ⊗ 𝟙_ C)) := by
    rw [h1, MonoidalCategory.tensorHom_def']
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  have hsn' : (λ_ (W ⊗ 𝟙_ C)).inv ≫ (capd ▷ (W ⊗ 𝟙_ C)) ≫ ((W ⊗ Wd) ◁ (ρ_ W).hom) ≫ dualLeftAct ev ≫
      (ρ_ W).inv = 𝟙 _ := by
    have k := coev_leftAct_unitor capd ev hsn 1
    simp only [one_smul] at k
    unfold dualLeftAct
    simpa only [Category.assoc] using k
  calc (λ_ (𝟙_ C)).inv ≫ (((capd ≫ lact e (W ⊗ Wd) ≫ ract e (W ⊗ Wd)) ≫ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) ⊗ₘ t) ≫ R
      = ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ t) ≫ (e ▷ (W ⊗ 𝟙_ C))) ≫ (capd ▷ (W ⊗ 𝟙_ C)) ≫
          ((((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) ▷ (W ⊗ 𝟙_ C)) ≫ R) := by
        rw [h2]
        simp only [Category.assoc]
    _ = e ≫ t ≫ ((λ_ (W ⊗ 𝟙_ C)).inv ≫ (capd ▷ (W ⊗ 𝟙_ C)) ≫ ((W ⊗ Wd) ◁ (ρ_ W).hom) ≫ dualLeftAct ev ≫
          (ρ_ W).inv) := by
        rw [hR, scalar_state_leftUnitor]
        simp only [Category.assoc]
    _ = e ≫ t := by rw [hsn', Category.comp_id]

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Decision.Spaces.Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- **The anchor rule at a position through the cancellation of a cut letter, for a scaled cut state** (Lemma 15.16 on
the block of `e`): a map of words carrying the product state to `k • e` times the product state, `k ≠ 0`,
whose tensor with a letter `w` followed by the right action of `e` has actual realization, `w` carrying a cup with
invertible Gram cut by `e`, is natural for the compressed passages of every anchored `X` on which `e` acts equally on
both sides. No support of the map is assumed. -/
theorem natural_of_scaledCutCancel {D : ChainData d act} {L : Type} (A : Realized D L) {X : C}
    {q : ∀ b, Passage d X (D.letter b)} (law : AnchorLaw (D.cablePassage q)) (rule : A.Rule q)
    (states : A.StatesPass q) {U V : FreeMonoidalCategory L} {w : L} {W' : C} {cup : 𝟙_ C ⟶ A.obj w ⊗ W'}
    {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) (hgram : ∃ y : 𝟙_ C ⟶ 𝟙_ C, CutCancel.gram (d := d) cup e ≫ y = 𝟙 _)
    (hX : UnitCommutes e X) (c : aread A.obj U ⟶ aread A.obj V) (k : ℂ) (hk : k ≠ 0)
    (hunit : A.rstate U ≫ c = (k • e) ≫ A.rstate V)
    (actual : A.realize (U := .tensor U (.of w)) (V := .tensor V (.of w))
      ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor V (.of w)))) ∈ act.actual) :
    (X ◁ c) ≫ ((A.rLetters rule).word V).map = ((A.rLetters rule).word U).map ≫ (c ▷ X) := by
  have hs : A.rstate (.tensor U (.of w)) ≫ (c ▷ A.obj w) = (k • e) ≫ A.rstate (.tensor V (.of w)) := by
    show ((λ_ (𝟙_ C)).inv ≫ (A.rstate U ⊗ₘ A.σ w)) ≫ (c ▷ A.obj w) =
      (k • e) ≫ (λ_ (𝟙_ C)).inv ≫ (A.rstate V ⊗ₘ A.σ w)
    rw [Category.assoc, tensorHom_comp_whiskerRight, hunit]
    exact state_scalar_tensor (k • e) (A.rstate V) (A.σ w)
  have hg : A.rstate (.tensor U (.of w)) ≫ ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor V (.of w)))) =
      (k • e) ≫ A.rstate (.tensor V (.of w)) := by
    calc A.rstate (.tensor U (.of w)) ≫ ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor V (.of w))))
        = (A.rstate (.tensor U (.of w)) ≫ (c ▷ A.obj w)) ≫ ract e (aread A.obj (.tensor V (.of w))) :=
          (Category.assoc _ _ _).symm
      _ = ((k • e) ≫ A.rstate (.tensor V (.of w))) ≫ ract e (aread A.obj (.tensor V (.of w))) :=
          congrArg (· ≫ ract e (aread A.obj (.tensor V (.of w)))) hs
      _ = (k • e) ≫ (A.rstate (.tensor V (.of w)) ≫ ract e (aread A.obj (.tensor V (.of w)))) :=
          Category.assoc _ _ _
      _ = (k • e) ≫ (e ≫ A.rstate (.tensor V (.of w))) := congrArg ((k • e) ≫ ·) (CornerCross.state_ract e _)
      _ = (k • e) ≫ A.rstate (.tensor V (.of w)) := by
          rw [Linear.smul_comp, Linear.smul_comp, ← Category.assoc, he]
  have hgz : ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor V (.of w)))) ≫ ract e (aread A.obj (.tensor V (.of w))) =
      (c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor V (.of w))) :=
    (Category.assoc _ _ _).trans
      (congrArg (fun t => (c ▷ A.obj w) ≫ t) (CornerCross.ract_idem e he (aread A.obj (.tensor V (.of w)))))
  have H := natural_of_scaledCutState law rule states (U := .tensor U (.of w)) (V := .tensor V (.of w))
    ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor V (.of w)))) k hk hX hg hgz actual
  exact cable_cutCancel he hgram hX ((A.rLetters rule).word U) ((A.rLetters rule).word V) (A.rLetters rule w) c H

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

namespace SymPlGH.Evaluation.Odd.Record

section Generic

open CategoryTheory MonoidalCategory

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞]

/-- A map on the first factor of a product state, before a map out of the product, moves into the factor. -/
theorem state_tensor_whiskerRight_comp {A A' B T : 𝒞} (l : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞 ⊗ 𝟙_ 𝒞) (s : 𝟙_ 𝒞 ⟶ A) (f : A ⟶ A')
    (t : 𝟙_ 𝒞 ⟶ B) (R : A' ⊗ B ⟶ T) :
    (l ≫ (s ⊗ₘ t)) ≫ (f ▷ B) ≫ R = l ≫ ((s ≫ f) ⊗ₘ t) ≫ R := by
  simp only [Category.assoc, MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight]

/-- A scalar on the first factor of a product state, before a map out of the product, comes out. -/
theorem state_tensor_smul_comp_left {A A' B T : 𝒞} (l : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞 ⊗ 𝟙_ 𝒞) (c : ℂ) (Z : 𝟙_ 𝒞 ⟶ A) (P : A ⟶ A')
    (t : 𝟙_ 𝒞 ⟶ B) (R : A' ⊗ B ⟶ T) :
    l ≫ (((c • Z) ≫ P) ⊗ₘ t) ≫ R = c • (l ≫ ((Z ≫ P) ⊗ₘ t) ≫ R) := by
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalCategory.tensorHom_def', MonoidalLinear.smul_whiskerRight]

end Generic

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.FamY Notation.StrandY_2 Notation.EActY Notation.EDagCY Notation.PosEY Notation.cSY
  Notation.PosLY

/-- The product state of `B_b ⊗ dᵛ` is the product of the states of `B_b` and of `dᵛ`. -/
theorem rstate_block_wire (b : Bool) :
    (AlphY).rstate (blockWord Y b ⊗ wireListWord Y [false]) =
      (λ_ (𝟙_ _)).inv ≫ ((AlphY).rstate (blockWord Y b) ⊗ₘ (AlphY).rstate (wireListWord Y [false])) :=
  rfl

/-- The left `C`-action of a block on `dᵛ` read in the words: the chart on the block, then the cap of `d` with
`dᵛ`. -/
theorem cellActDv_chart_hom (b : Bool) :
    (cellActDv Y b).hom =
      ((cellChart Y b).hom ▷ Detectors.Alpha.aread (AlphY).obj (wireListWord Y [false])) ≫ (cellLeftActDv Y).hom :=
  rfl

/-- **The left `C`-action of a block on `dᵛ` carries the product state of `B_b ⊗ dᵛ` to the state of `dᵛ` cut by the
position of the cell, times the scale of the chart** (Lemmas 15.16 and 15.17): the chart carries the block state to the
scaled coevaluation of `W Wᵛ` cut by the position on both sides (`hostAnchor_ext`), and the cap of `d` with `dᵛ`
contracts it with the state of `dᵛ` by the snake identity of `W`. -/
theorem cellActDv_state (b : Bool) :
    (AlphY).rstate (blockWord Y b ⊗ wireListWord Y [false]) ≫ (cellActDv Y b).hom =
      ((cSY) • (PosEY)) ≫ (AlphY).rstate (wireListWord Y [false]) := by
  have hc := cellChart_state Y b
  have hA := hostAnchor_ext Y
  have hR := cellLeftActDv_read Y
  have hsn := ChainData.snake_W_adj (D := ExtCY)
  have k := Chains.state_capActL_cut ((EDagCY).adjoint (ExtCY).cap) ((EDagCY).adjoint (ExtCY).cup) hsn (PosEY)
    (posE_idem Y) (cellLeftActDv Y).hom hR ((AlphY).rstate (wireListWord Y [false]))
  have e1 : (AlphY).rstate (blockWord Y b ⊗ wireListWord Y [false]) ≫ (cellActDv Y b).hom =
      (λ_ (𝟙_ _)).inv ≫ (((AlphY).rstate (blockWord Y b) ≫ (cellChart Y b).hom) ⊗ₘ
        (AlphY).rstate (wireListWord Y [false])) ≫ (cellLeftActDv Y).hom :=
    (congrArg (· ≫ (cellActDv Y b).hom) (rstate_block_wire Y b)).trans
      ((congrArg (_ ≫ ·) (cellActDv_chart_hom Y b)).trans
        (state_tensor_whiskerRight_comp (λ_ (𝟙_ _)).inv ((AlphY).rstate (blockWord Y b)) (cellChart Y b).hom
          ((AlphY).rstate (wireListWord Y [false])) (cellLeftActDv Y).hom))
  have hcA := hc.trans (congrArg (· ≫ (cellPadUnitors Y).hom) hA)
  have g := state_tensor_smul_comp_left (λ_ (𝟙_ _)).inv (cSY)
    ((EDagCY).adjoint (ExtCY).cap ≫ lact (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true) ≫
      ract (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true)) (cellPadUnitors Y).hom
    ((AlphY).rstate (wireListWord Y [false])) (cellLeftActDv Y).hom
  exact e1.trans ((whisker_eq _ (eq_whisker (congrArg (· ⊗ₘ _) hcA) _)).trans
    (g.trans ((congrArg ((cSY) • ·) k).trans (Linear.smul_comp _ _ _ _ _ _).symm)))

/-- **The strand of every vacuum lift passes the left `C`-action of every block on `dᵛ`** (Lemma 15.16 on the block of
the position of the cell, Lemma 15.17): the action carries the product state to the scale of the
chart times the cut state of `dᵛ`, its tensor with the dual letter followed by the right action of the position is
actual, and the dual letter cut by the position cancels. -/
theorem strand_natural_cellActDv (x b : Bool) (hcup : cupWire Y ∈ (EActY).actual) :
    (cellLiftLetter Y x ◁ cellActDv Y b) ≫ (StrandY x).pass (wireListWord Y [false]) =
      (StrandY x).pass (blockWord Y b ⊗ wireListWord Y [false]) ≫ (cellActDv Y b ▷ cellLiftLetter Y x) := by
  have hg := cellActDv_state Y b
  have hz := PosLY x
  have hgram : ∃ y : 𝟙_ _ ⟶ 𝟙_ _, CutCancel.gram (d := EDagCY) (ExtCY).cup (PosEY) ≫ y = 𝟙 _ :=
    cellPosE_gram_inv (C := C) (finite := finite) Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have hact : (AlphY).realize
      (U := FreeMonoidalCategory.tensor (blockWord Y b ⊗ wireListWord Y [false])
        (FreeMonoidalCategory.of (Sum.inl true)))
      (V := FreeMonoidalCategory.tensor (wireListWord Y [false]) (FreeMonoidalCategory.of (Sum.inl true)))
      (((cellActDv Y b).hom ▷ (AlphY).obj (Sum.inl true)) ≫ ract (PosEY) _) ∈ (EActY).actual :=
    Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ (cellActDv_actual Y hcup b)) (ract_mem_of (posE_actual Y) _))
  have h := (AlphY).natural_of_scaledCutCancel ((FamY).law x) ((FamY).rule x) ((FamY).states x)
    (U := blockWord Y b ⊗ wireListWord Y [false]) (V := wireListWord Y [false]) (w := Sum.inl true)
    (cup := (ExtCY).cup) (posE_idem Y) hgram hz (cellActDv Y b).hom (cSY) (chartScale_ne Y) hg hact
  exact InducedCategory.hom_ext h

/-- **The return of the strand of every vacuum lift over `dᵛ` is natural for the left `C`-action of every block on
`dᵛ`** (Lemmas 15.16 and 15.17): the passage is natural for it and unitary. -/
theorem return_natural_cellActDv (x b : Bool) (hcup : cupWire Y ∈ (EActY).actual) :
    (cellActDv Y b ▷ cellLiftLetter Y x) ≫
        (Detectors.Alpha.AWords.dagger (EDagCY) (LObjY)).adjoint ((StrandY x).pass (wireListWord Y [false])) =
      (Detectors.Alpha.AWords.dagger (EDagCY) (LObjY)).adjoint
          ((StrandY x).pass (blockWord Y b ⊗ wireListWord Y [false])) ≫
        (cellLiftLetter Y x ◁ cellActDv Y b) :=
  Chains.return_natural (cellActDv Y b) ((StrandY x).pass (blockWord Y b ⊗ wireListWord Y [false]))
    ((StrandY x).pass (wireListWord Y [false]))
    ((Detectors.Alpha.AWords.dagger (EDagCY) (LObjY)).adjoint
      ((StrandY x).pass (blockWord Y b ⊗ wireListWord Y [false])))
    ((Detectors.Alpha.AWords.dagger (EDagCY) (LObjY)).adjoint ((StrandY x).pass (wireListWord Y [false])))
    ((StrandY x).unitary _) ((StrandY x).unitary' _) (strand_natural_cellActDv Y x b hcup)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
