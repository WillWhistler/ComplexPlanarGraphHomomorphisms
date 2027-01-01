module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyPairCross
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedFlips

/-!
# The realized crossing of a pair of lifts through a lift (Lemma 15.16 at independent positions)

Lemma 15.16 and Section 15 (at independent slots the crossing is the
restriction to the realization of the second object of the passage of the first through the physical word).

* `cross_whisker_of_rule`: the projection rule moves a split inclusion through a compressed passage,
  `l (1 ⊗ u) = (u ⊗ 1) c` with `c = (u* ⊗ 1) l (1 ⊗ u)`;
* `tensorCross_whisker_of_rule`, `realized_tensorCross`: the same for the cable of two passages, read between
  split inclusions;
* `liftFamily_realize_tensorCross`: **for a family of total-zero lifts, the crossing of the word `a b` of two lifts
  through a lift `x`, the cable of the crossings `liftCross a x`, `liftCross b x`, realized in the words, is the
  passage of the realized word `a b` through the realization word of `x`, on the range of the realization of the
  word and the range of the realization of `x`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- **The projection rule moves a split inclusion through a compressed passage** (the padded naturality
of a passage, with a unitary on the
range): when
the range `v ≫ u` of a split inclusion `u` passes `P`, the passage compressed by `u`, followed by
`u`, is `P` after
`u`. -/
theorem cross_whisker_of_rule {Y X T : 𝒞} (u : X ⟶ T) (v : T ⟶ X) (hu : u ≫ v = 𝟙 X) (P : Y ⊗ T ⟶ T ⊗ Y)
    (hr : (Y ◁ (v ≫ u)) ≫ P = P ≫ ((v ≫ u) ▷ Y)) :
    ((Y ◁ u) ≫ P ≫ (v ▷ Y)) ≫ (u ▷ Y) = (Y ◁ u) ≫ P := by
  have e : (Y ◁ u) ≫ (Y ◁ (v ≫ u)) = Y ◁ u := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hu, Category.id_comp]
  rw [Category.assoc, Category.assoc, ← comp_whiskerRight, ← hr, ← Category.assoc, e]

/-- **The projection rule for the cable of two compressed passages**: the cable of the passages of `A` and `B`
compressed by `u`, followed by `u`, is the cable of the passages after `u`. -/
theorem tensorCross_whisker_of_rule {A B X T : 𝒞} (u : X ⟶ T) (v : T ⟶ X) (hu : u ≫ v = 𝟙 X)
    (Pa : A ⊗ T ⟶ T ⊗ A) (Pb : B ⊗ T ⟶ T ⊗ B) (ra : (A ◁ (v ≫ u)) ≫ Pa = Pa ≫ ((v ≫ u) ▷ A))
    (rb : (B ◁ (v ≫ u)) ≫ Pb = Pb ≫ ((v ≫ u) ▷ B)) :
    ((α_ A B X).hom ≫ (A ◁ ((B ◁ u) ≫ Pb ≫ (v ▷ B))) ≫ (α_ A X B).inv ≫ (((A ◁ u) ≫ Pa ≫ (v ▷ A)) ▷ B) ≫
        (α_ X A B).hom) ≫ (u ▷ (A ⊗ B)) =
      ((A ⊗ B) ◁ u) ≫ ((α_ A B T).hom ≫ (A ◁ Pb) ≫ (α_ A T B).inv ≫ (Pa ▷ B) ≫ (α_ T A B).hom) := by
  have ka := cross_whisker_of_rule u v hu Pa ra
  have kb := cross_whisker_of_rule u v hu Pb rb
  simp only [Category.assoc]
  rw [← associator_naturality_left, ← comp_whiskerRight_assoc, ka, comp_whiskerRight_assoc,
    ← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, kb,
    MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]

/-- **The realized crossing of a pair through a realized object is the realized passage of the pair on the two
ranges** (the padded naturality of the passages on the range of the pair): for split inclusions `j`
of `A ⊗ B` and `u` of `X` whose range `v ≫ u`
passes the passages of `A` and `B`, the cable of the compressed passages read between `jt ⊗ v` and
`u ⊗ j` is the
passage of the pair read through `j`, after the ranges `jt ≫ j` and `v ≫ u`. -/
theorem realized_tensorCross {A B W X T : 𝒞} (j : A ⊗ B ⟶ W) (jt : W ⟶ A ⊗ B) (hj : j ≫ jt = 𝟙 _)
    (u : X ⟶ T) (v : T ⟶ X) (hu : u ≫ v = 𝟙 X) (Pa : A ⊗ T ⟶ T ⊗ A) (Pb : B ⊗ T ⟶ T ⊗ B)
    (ra : (A ◁ (v ≫ u)) ≫ Pa = Pa ≫ ((v ≫ u) ▷ A)) (rb : (B ◁ (v ≫ u)) ≫ Pb = Pb ≫ ((v ≫ u) ▷ B)) :
    (jt ⊗ₘ v) ≫ ((α_ A B X).hom ≫ (A ◁ ((B ◁ u) ≫ Pb ≫ (v ▷ B))) ≫ (α_ A X B).inv ≫
        (((A ◁ u) ≫ Pa ≫ (v ▷ A)) ▷ B) ≫ (α_ X A B).hom) ≫ (u ⊗ₘ j) =
      ((jt ≫ j) ⊗ₘ (v ≫ u)) ≫ (jt ▷ T) ≫
        ((α_ A B T).hom ≫ (A ◁ Pb) ≫ (α_ A T B).inv ≫ (Pa ▷ B) ≫ (α_ T A B).hom) ≫ (T ◁ j) := by
  have k := tensorCross_whisker_of_rule u v hu Pa Pb ra rb
  have e1 : (jt ⊗ₘ v) ≫ ((A ⊗ B) ◁ u) = jt ⊗ₘ (v ≫ u) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : ((jt ≫ j) ⊗ₘ (v ≫ u)) ≫ (jt ▷ T) = jt ⊗ₘ (v ≫ u) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc, hj, Category.comp_id]
  rw [MonoidalCategory.tensorHom_def u j, ← Category.assoc _ (u ▷ (A ⊗ B)), k, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    e1]
  simp only [Category.assoc]
  rw [reassoc_of% e2]

/-- `realized_tensorCross` followed by any map, right-associated. -/
theorem realized_tensorCross_assoc {A B W X T Z : 𝒞} (j : A ⊗ B ⟶ W) (jt : W ⟶ A ⊗ B) (hj : j ≫ jt = 𝟙 _)
    (u : X ⟶ T) (v : T ⟶ X) (hu : u ≫ v = 𝟙 X) (Pa : A ⊗ T ⟶ T ⊗ A) (Pb : B ⊗ T ⟶ T ⊗ B)
    (ra : (A ◁ (v ≫ u)) ≫ Pa = Pa ≫ ((v ≫ u) ▷ A)) (rb : (B ◁ (v ≫ u)) ≫ Pb = Pb ≫ ((v ≫ u) ▷ B))
    (h : T ⊗ W ⟶ Z) :
    (jt ⊗ₘ v) ≫ (((α_ A B X).hom ≫ (A ◁ ((B ◁ u) ≫ Pb ≫ (v ▷ B))) ≫ (α_ A X B).inv ≫
        (((A ◁ u) ≫ Pa ≫ (v ▷ A)) ▷ B) ≫ (α_ X A B).hom) ≫ ((u ⊗ₘ j) ≫ h)) =
      ((jt ≫ j) ⊗ₘ (v ≫ u)) ≫ (((jt ▷ T) ≫
        ((α_ A B T).hom ≫ (A ◁ Pb) ≫ (α_ A T B).inv ≫ (Pa ▷ B) ≫ (α_ T A B).hom) ≫ (T ◁ j)) ≫ h) := by
  have g := congrArg (· ≫ h) (realized_tensorCross j jt hj u v hu Pa Pb ra rb)
  simp only [Category.assoc] at g ⊢
  exact g

end Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)


/-- **The realized crossing of the word of two lifts through a lift** (Lemma 15.16 at independent positions):
the cable of the crossings `liftCross a x`, `liftCross b x` of the two lifts through `x`, realized in the words, is the
passage of the realized word `a b` through the realization word of `x` after the range of the realization of the
word and the range of the realization of `x`; the range projection of the realization of `x` passes the cabled
passages of `a` and `b` (the rule of the family). -/
theorem liftFamily_realize_tensorCross (a b x : Ξ) :
    d.adjoint ((liftAlphabet real ru X hru fix).rincl (FreeMonoidalCategory.tensor
        ((liftFamily real ru X hru fix hut law).pairW a b) (FreeMonoidalCategory.of (.inr (.inr x))))) ≫
      ((α_ (X a).range (X b).range (X x).range).hom ≫ ((X a).range ◁ liftCross real X b x) ≫
        (α_ (X a).range (X x).range (X b).range).inv ≫ (liftCross real X a x ▷ (X b).range) ≫
        (α_ (X x).range (X a).range (X b).range).hom) ≫
      (liftAlphabet real ru X hru fix).rincl (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (.inr (.inr x)))
        ((liftFamily real ru X hru fix hut law).pairW a b)) =
    (D.appendIso _ _).hom ≫
      ((liftFamily real ru X hru fix hut law).pairRange a b ⊗ₘ
        (d.adjoint (lincl real X (.inr (.inr x))) ≫ lincl real X (.inr (.inr x)))) ≫
      (liftFamily real ru X hru fix hut law).pairRealPass a b (lword real X (.inr (.inr x))) ≫
      (D.appendIso _ _).inv := by
  have ra := (liftFamily real ru X hru fix hut law).rule a (.inr (.inr x))
  have rb := (liftFamily real ru X hru fix hut law).rule b (.inr (.inr x))
  have hj := (liftAlphabet real ru X hru fix).rincl_iso ((liftFamily real ru X hru fix hut law).pairW a b)
  have hu := (liftAlphabet real ru X hru fix).rincl_iso (FreeMonoidalCategory.of (.inr (.inr x)))
  have g := realized_tensorCross_assoc _ _ hj _ _ hu _ _ ra rb (D.appendIso _ _).inv
  have hP := cablePassage_tensorLeft_map (D := D) ((liftFamily real ru X hru fix hut law).q a)
    ((liftFamily real ru X hru fix hut law).q b) (lword real X (.inr (.inr x)))
  have hA : d.adjoint ((liftAlphabet real ru X hru fix).rincl (FreeMonoidalCategory.tensor
      ((liftFamily real ru X hru fix hut law).pairW a b) (FreeMonoidalCategory.of (.inr (.inr x))))) =
      (D.appendIso _ _).hom ≫ (d.adjoint ((liftFamily real ru X hru fix hut law).pairIncl a b) ⊗ₘ
        d.adjoint (lincl real X (.inr (.inr x)))) :=
    (d.adjoint_comp _ _).trans (congrArg₂ (· ≫ ·) (D.appendIso_adjoint_inv _ _)
      (SymPlGH.Tensor.Symmetry.adjoint_tensorHom' _ _))
  rw [hA]
  unfold DetectorFamily.pairRealPass
  rw [hP]
  exact (Category.assoc _ _ _).trans (congrArg ((D.appendIso _ _).hom ≫ ·) g)

end SymPlGH.Evaluation.Odd.Detectors.Alpha
