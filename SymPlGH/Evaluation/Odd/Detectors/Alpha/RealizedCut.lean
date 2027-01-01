module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized
public import SymPlGH.Evaluation.Odd.Chains.CutCancel

/-!
# The anchor rule at a position and the crossings natural through the cut dual wire (Lemma 15.16 and Section 15)

Lemma 15.16 (the anchor rule on the block of a position: the assertions hold at every
position individually. An anchor supported only at one position gives the conclusion on that position) and
Lemma 15.16 (the realized probes), Section 15 (the identity through `Wᵛ`: the map read
through the passages on the right, cut by `e`; cancellation through the cut wire).

Over a chain datum, for an object `X` whose cabled passages through `W` and `Wᵛ` satisfy the anchor rule, and an
alphabet realized in words of `W` and `Wᵛ` (`Realized`):

* `transparent_scalar_comp`, `Realized.wordNatural_scalar_comp`: a state passed literally, multiplied by an
  endomorphism of the unit acting equally on both sides of `X`, is passed literally and satisfies the naturality
  equation;
* `Realized.natural_of_cutState`: **the anchor rule at a position `z`**: a map of words carrying the product state to
  `z` times the product state, fixed by the right action of `z` and with actual realization, is natural for the
  compressed passages of `X`, when `z` acts equally on both sides of `X`;
* `cable_cutCancel`: a map `c` such that `(c ⊗ 1_Z)` followed by the right action of `e` is natural for the cables of
  two passages with one passage through `Z` is natural for the two passages, when `Z` carries a cup whose Gram cut by
  `e` is invertible and `e` acts equally on both sides of the passing object (Section 15);
* `Realized.natural_of_cutCross`: **a crossing of two realized letters is natural for the compressed passages** of
  every anchored `X` on which `e` acts equally on both sides, when it carries the product of the two letter states to
  the reversed product and its tensor with a third letter `w`, followed by the right action of `e`, has actual
  realization, `w` carrying a cup with invertible cut Gram. At a joint corner it applies to the joint crossing `C`
  with `w = Wᵛ`: `(C ⊗ 1)` followed by the right action of `e` is the corner crossing read through the passages on
  the right (`ChainData.JointCorner.crossing_right`, Section 15), an actual map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- A state passed literally, multiplied by an endomorphism of the unit acting equally on both sides of the passing
object, is passed literally. -/
theorem transparent_scalar_comp {Y Z : C} {p : Passage d Y Z} {v : 𝟙_ C ⟶ Z} (h : p.Transparent v)
    {z : 𝟙_ C ⟶ 𝟙_ C} (hz : UnitCommutes z Y) : p.Transparent (z ≫ v) := by
  have hz' : lact z Y = ract z Y := hz
  have h1 : (ρ_ Y).inv ≫ (Y ◁ z) = ract z Y ≫ (ρ_ Y).inv := by
    unfold ract
    simp
  have h2 : (λ_ Y).inv ≫ (z ▷ Y) = lact z Y ≫ (λ_ Y).inv := by
    unfold lact
    simp
  unfold Passage.Transparent at h ⊢
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h1, h, reassoc_of% h2, hz']

/-- **Cancellation of a passage through a right-cut letter** (Section 15): if `(c ⊗ 1_Z)` followed by the right action
of `e` on `Y' ⊗ Z` is natural for the cables of two passages `r`, `r'` with one passage `p` through `Z`, `e` acting
equally on both sides of `X` and `Z` carrying a cup whose Gram cut by `e` is invertible, then `c` is natural for `r`
and `r'`. -/
theorem cable_cutCancel {X Y Y' Z W' : C} {cup : 𝟙_ C ⟶ Z ⊗ W'} {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e)
    (hgram : ∃ y : 𝟙_ C ⟶ 𝟙_ C, CutCancel.gram (d := d) cup e ≫ y = 𝟙 _) (hX : UnitCommutes e X)
    (r : Passage d X Y) (r' : Passage d X Y') (p : Passage d X Z) (c : Y ⟶ Y')
    (h : (X ◁ ((c ▷ Z) ≫ ract e (Y' ⊗ Z))) ≫ (r'.cable p).map =
      (r.cable p).map ≫ (((c ▷ Z) ≫ ract e (Y' ⊗ Z)) ▷ X)) :
    (X ◁ c) ≫ r'.map = r.map ≫ (c ▷ X) := by
  have hX' : lact e X = ract e X := hX
  obtain ⟨ΘY, hΘY⟩ : ∃ f : (Y ⊗ X) ⊗ Z ⟶ (Y ⊗ Z) ⊗ X,
      f = (α_ Y X Z).hom ≫ (Y ◁ p.map) ≫ (α_ Y Z X).inv := ⟨_, rfl⟩
  obtain ⟨ΘY', hΘY'⟩ : ∃ f : (Y' ⊗ X) ⊗ Z ⟶ (Y' ⊗ Z) ⊗ X,
      f = (α_ Y' X Z).hom ≫ (Y' ◁ p.map) ≫ (α_ Y' Z X).inv := ⟨_, rfl⟩
  have hcab : (r.cable p).map = (α_ X Y Z).inv ≫ (r.map ▷ Z) ≫ ΘY := by
    rw [hΘY]
    rfl
  have hcab' : (r'.cable p).map = (α_ X Y' Z).inv ≫ (r'.map ▷ Z) ≫ ΘY' := by
    rw [hΘY']
    rfl
  have hp : p.map ≫ (Z ◁ ract e X) = (X ◁ ract e Z) ≫ p.map := by
    rw [← ract_tensor e Z X, ← ract_tensor e X Z]
    exact (ract_natural e p.map).symm
  have hΘc : ΘY' ≫ ((Y' ⊗ Z) ◁ ract e X) = ((Y' ⊗ X) ◁ ract e Z) ≫ ΘY' := by
    rw [hΘY']
    simp only [Category.assoc]
    rw [← associator_inv_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc, hp,
      MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]
  have hΘn : ΘY ≫ ((c ▷ Z) ▷ X) = ((c ▷ X) ▷ Z) ≫ ΘY' := by
    rw [hΘY, hΘY']
    simp only [Category.assoc]
    rw [← associator_inv_naturality_left, whisker_exchange_assoc, ← associator_naturality_left_assoc]
  have hΘi : ΘY' ≫ ((α_ Y' Z X).hom ≫ (Y' ◁ d.adjoint p.map) ≫ (α_ Y' X Z).inv) = 𝟙 _ := by
    rw [hΘY']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, p.unitary_left, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id]
  have e1 := ract_natural e ((α_ X Y' Z).inv ≫ (r'.map ▷ Z) ≫ ΘY')
  rw [ract_tensor e X (Y' ⊗ Z), ract_tensor e (Y' ⊗ Z) X] at e1
  have hL : (X ◁ ((c ▷ Z) ≫ ract e (Y' ⊗ Z))) ≫ (r'.cable p).map =
      (α_ X Y Z).inv ≫ (((((X ◁ c) ≫ r'.map) ▷ Z) ≫ ((Y' ⊗ X) ◁ ract e Z)) ≫ ΘY') := by
    calc (X ◁ ((c ▷ Z) ≫ ract e (Y' ⊗ Z))) ≫ (r'.cable p).map
        = (X ◁ (c ▷ Z)) ≫ ((X ◁ ract e (Y' ⊗ Z)) ≫ (α_ X Y' Z).inv ≫ (r'.map ▷ Z) ≫ ΘY') := by
          rw [hcab', MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (X ◁ (c ▷ Z)) ≫ (α_ X Y' Z).inv ≫ (r'.map ▷ Z) ≫ (ΘY' ≫ ((Y' ⊗ Z) ◁ ract e X)) := by
          rw [e1]
          simp only [Category.assoc]
      _ = (X ◁ (c ▷ Z)) ≫ (α_ X Y' Z).inv ≫ (r'.map ▷ Z) ≫ ((Y' ⊗ X) ◁ ract e Z) ≫ ΘY' := by
          rw [hΘc]
      _ = _ := by
          rw [associator_inv_naturality_middle_assoc, comp_whiskerRight]
          simp only [Category.assoc]
  have hc : ract e (Y' ⊗ Z) ▷ X = (Y' ⊗ Z) ◁ ract e X := by
    rw [← whiskerLeft_lact, hX']
  have hR : (r.cable p).map ≫ (((c ▷ Z) ≫ ract e (Y' ⊗ Z)) ▷ X) =
      (α_ X Y Z).inv ≫ ((((r.map ≫ (c ▷ X)) ▷ Z) ≫ ((Y' ⊗ X) ◁ ract e Z)) ≫ ΘY') := by
    calc (r.cable p).map ≫ (((c ▷ Z) ≫ ract e (Y' ⊗ Z)) ▷ X)
        = (α_ X Y Z).inv ≫ (r.map ▷ Z) ≫ (ΘY ≫ ((c ▷ Z) ▷ X)) ≫ ((Y' ⊗ Z) ◁ ract e X) := by
          rw [hcab, comp_whiskerRight, hc]
          simp only [Category.assoc]
      _ = (α_ X Y Z).inv ≫ (r.map ▷ Z) ≫ ((c ▷ X) ▷ Z) ≫ (ΘY' ≫ ((Y' ⊗ Z) ◁ ract e X)) := by
          rw [hΘn]
          simp only [Category.assoc]
      _ = _ := by
          rw [hΘc, comp_whiskerRight]
          simp only [Category.assoc]
  rw [hL, hR] at h
  have h1 := (cancel_epi (α_ X Y Z).inv).mp h
  have h2 : (((X ◁ c) ≫ r'.map) ▷ Z) ≫ ((Y' ⊗ X) ◁ ract e Z) =
      ((r.map ≫ (c ▷ X)) ▷ Z) ≫ ((Y' ⊗ X) ◁ ract e Z) := by
    calc (((X ◁ c) ≫ r'.map) ▷ Z) ≫ ((Y' ⊗ X) ◁ ract e Z)
        = (((((X ◁ c) ≫ r'.map) ▷ Z) ≫ ((Y' ⊗ X) ◁ ract e Z)) ≫ ΘY') ≫
            ((α_ Y' Z X).hom ≫ (Y' ◁ d.adjoint p.map) ≫ (α_ Y' X Z).inv) := by
          rw [Category.assoc, hΘi, Category.comp_id]
      _ = ((((r.map ≫ (c ▷ X)) ▷ Z) ≫ ((Y' ⊗ X) ◁ ract e Z)) ≫ ΘY') ≫
            ((α_ Y' Z X).hom ≫ (Y' ◁ d.adjoint p.map) ≫ (α_ Y' X Z).inv) := by rw [h1]
      _ = _ := by rw [Category.assoc, hΘi, Category.comp_id]
  exact CutCancel.right_faithful hgram he h2

namespace Realized

variable {D : ChainData d act} {L : Type} {A : Realized D L} {X : C} {q : ∀ b, Passage d X (D.letter b)}

/-- A state satisfying the naturality equation, multiplied by an endomorphism of the unit acting equally on both sides
of `X`, satisfies the naturality equation. -/
theorem wordNatural_scalar_comp {T : List Bool} {y : D.wordObj [] ⟶ D.wordObj T}
    (h : WordNatural (D.cablePassage q) y) {z : 𝟙_ C ⟶ 𝟙_ C} (hz : UnitCommutes z X) :
    WordNatural (D.cablePassage q) (T := []) (z ≫ y) :=
  wordNatural_of_transparent q _ (transparent_scalar_comp (Passage.transparent_of_relates _ y h) hz)

/-- **The anchor rule at a position** (Lemma 15.16 on the block of the position `z`, with the anchor of Lemma 15.16): a
map of words carrying the product state to `z` times the product state, fixed by the right action of `z` and with
actual realization, is natural for the compressed passages, when `z` acts equally on both sides of `X`. The anchor
is the realized product state of the target, passed literally, whose left inverse reads it as `z`. -/
theorem natural_of_cutState (law : AnchorLaw (D.cablePassage q)) (rule : A.Rule q) (states : A.StatesPass q)
    {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V) {z : 𝟙_ C ⟶ 𝟙_ C}
    (hz : UnitCommutes z X) (hg : A.rstate U ≫ g = z ≫ A.rstate V)
    (hgz : g ≫ ract z (aread A.obj V) = g) (actual : A.realize g ∈ act.actual) :
    (X ◁ g) ≫ ((A.rLetters rule).word V).map = ((A.rLetters rule).word U).map ≫ (g ▷ X) := by
  have e1 : (A.rstate U ≫ A.rincl U) ≫ A.realize g = z ≫ A.rstate V ≫ A.rincl V := by
    unfold realize
    simp only [Category.assoc]
    rw [reassoc_of% (A.rincl_iso U), ← Category.assoc (A.rstate U), hg, Category.assoc]
  have e2 : (z ≫ A.rstate V ≫ A.rincl V) ≫ d.adjoint (A.rincl V) ≫ A.rretr V = z := by
    simp only [Category.assoc]
    rw [reassoc_of% (A.rincl_iso V), A.rstate_rretr, Category.comp_id]
  have e3 : A.realize g ≫ ract z (D.wordObj (A.rword V)) = A.realize g := by
    unfold realize
    simp only [Category.assoc]
    rw [← ract_natural, ← Category.assoc g, hgz]
  exact A.relates_of_realize rule g (law _ _ (A.realize g) actual (A.rstate U ≫ A.rincl U)
    (z ≫ A.rstate V ≫ A.rincl V) z (d.adjoint (A.rincl V) ≫ A.rretr V) e1
    (wordNatural_of_transparent q _ (A.transparent_realized rule states U))
    (wordNatural_scalar_comp (wordNatural_of_transparent q _ (A.transparent_realized rule states V)) hz) e2 e3)

/-- **A crossing of two realized letters is natural for the compressed passages** (Section 15, with the
anchor rule at the position `e` and the cancellation of Section 15): for letters `a`, `b`, `w`, a map `c : a b → b a`
carrying the product of the states of `a` and `b` to the product of the states of `b` and `a`, whose tensor with
`w` followed by the right action of `e` has actual realization, `w` carrying a cup with invertible Gram cut by `e`, and
an object `X` with the anchor rule on which `e` acts equally on both sides, the passages of `X` through `a b` and
`b a` are natural for `c`. -/
theorem natural_of_cutCross (law : AnchorLaw (D.cablePassage q)) (rule : A.Rule q) (states : A.StatesPass q)
    {a b w : L} {W' : C} {cup : 𝟙_ C ⟶ A.obj w ⊗ W'} {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e)
    (hgram : ∃ y : 𝟙_ C ⟶ 𝟙_ C, CutCancel.gram (d := d) cup e ≫ y = 𝟙 _) (hX : UnitCommutes e X)
    (c : aread A.obj (.tensor (.of a) (.of b)) ⟶ aread A.obj (.tensor (.of b) (.of a)))
    (hunit : A.rstate (.tensor (.of a) (.of b)) ≫ c = A.rstate (.tensor (.of b) (.of a)))
    (actual : A.realize (U := .tensor (.tensor (.of a) (.of b)) (.of w))
      (V := .tensor (.tensor (.of b) (.of a)) (.of w))
      ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w)))) ∈ act.actual) :
    (X ◁ c) ≫ ((A.rLetters rule).word (.tensor (.of b) (.of a))).map =
      ((A.rLetters rule).word (.tensor (.of a) (.of b))).map ≫ (c ▷ X) := by
  have hs : A.rstate (.tensor (.tensor (.of a) (.of b)) (.of w)) ≫ (c ▷ A.obj w) =
      A.rstate (.tensor (.tensor (.of b) (.of a)) (.of w)) := by
    show ((λ_ (𝟙_ C)).inv ≫ (A.rstate (.tensor (.of a) (.of b)) ⊗ₘ A.σ w)) ≫ (c ▷ A.obj w) =
      (λ_ (𝟙_ C)).inv ≫ (A.rstate (.tensor (.of b) (.of a)) ⊗ₘ A.σ w)
    rw [Category.assoc, tensorHom_comp_whiskerRight, hunit]
  have hg : A.rstate (.tensor (.tensor (.of a) (.of b)) (.of w)) ≫
      ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w)))) =
        e ≫ A.rstate (.tensor (.tensor (.of b) (.of a)) (.of w)) := by
    calc A.rstate (.tensor (.tensor (.of a) (.of b)) (.of w)) ≫
          ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w))))
        = (A.rstate (.tensor (.tensor (.of a) (.of b)) (.of w)) ≫ (c ▷ A.obj w)) ≫
            ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w))) := (Category.assoc _ _ _).symm
      _ = A.rstate (.tensor (.tensor (.of b) (.of a)) (.of w)) ≫
            ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w))) :=
          congrArg (· ≫ ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w)))) hs
      _ = e ≫ A.rstate (.tensor (.tensor (.of b) (.of a)) (.of w)) := CornerCross.state_ract e _
  have hgz : ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w)))) ≫
      ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w))) =
        (c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w))) := by
    calc ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w)))) ≫
          ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w)))
        = (c ▷ A.obj w) ≫ (ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w))) ≫
            ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w)))) := Category.assoc _ _ _
      _ = (c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w))) :=
          congrArg ((c ▷ A.obj w) ≫ ·) (CornerCross.ract_idem e he _)
  have H := natural_of_cutState law rule states (U := .tensor (.tensor (.of a) (.of b)) (.of w))
    (V := .tensor (.tensor (.of b) (.of a)) (.of w))
    ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w)))) hX hg hgz actual
  exact cable_cutCancel he hgram hX ((A.rLetters rule).word (.tensor (.of a) (.of b)))
    ((A.rLetters rule).word (.tensor (.of b) (.of a))) (A.rLetters rule w) c H

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
