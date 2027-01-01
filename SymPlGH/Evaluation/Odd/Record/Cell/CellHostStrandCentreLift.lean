module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPairCrossSymm
public import SymPlGH.Paper.Section15CutsTestCutStrand

/-!
# The realized crossing of the word of two lifts through a strand cut from a word (Lemma 15.16)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1`; at independent positions the crossing is the restriction of the passage through
the physical word), for a total-zero lift `Z` of the family that is not a letter of the alphabet, read in a word `w`
through an isometry `j` of its range (the strand `conjPass` of `Z` through the words).

For a family of total-zero lifts over a realized alphabet, lifts `a`, `b` of the family and `J = j ι_w`:

* `conjCross_eq_adjoint`: **the cable of the crossings of `a` and `b` through `J` is the adjoint of the passage of
  `Z` through the word `a b`**, when each crossing is a left inverse of the passage of `Z` through the lift;
* `conjPass_pair_realize`: **the realized adjoint of the strand of `Z` through the word `a b` is the passage of the
  realized word `a b` through the realization word of `w`, on the range of the realization of the word and on the
  range `J^* J`**, when the range `J^* J` passes the cabled passages of `a` and `b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Evaluation.Odd.Record

universe u v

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
  {s : Pk} (Z : TotalZeroLift (S s)) (lawZ : AnchorLaw Z.wordPassage)
  {w : AWords (lobj X)} (j : Z.range ⟶ aread (lobj X) w)

/-- The crossing of the lift `a` through the range of `Z` read in the realization word of `w` by `J = j ι_w`:
`(1 ⊗ J) r_a (J^* ⊗ 1)`. -/
def conjCross (a : Ξ) : (X a).range ⊗ Z.range ⟶ Z.range ⊗ (X a).range :=
  ((X a).range ◁ (j ≫ (liftAlphabet real ru X hru fix).rincl w)) ≫
    (D.cablePassage (X a).letterPassage ((liftAlphabet real ru X hru fix).rword w)).map ≫
    (d.adjoint (j ≫ (liftAlphabet real ru X hru fix).rincl w) ▷ (X a).range)

include fix in
/-- **The cable of the crossings of `a` and `b` through the strand of `Z` is the adjoint of the passage of `Z`
through the word `a b`**, when each crossing is a left inverse of the passage of `Z` through the lift. -/
theorem conjCross_eq_adjoint (a b : Ξ)
    (ha : conjCross real ru X hru fix Z j a ≫ (liftLettersOf real ru X hru fix hut Z lawZ (.inr (.inr a))).map = 𝟙 _)
    (hb : conjCross real ru X hru fix Z j b ≫ (liftLettersOf real ru X hru fix hut Z lawZ (.inr (.inr b))).map = 𝟙 _) :
    (α_ (X a).range (X b).range Z.range).hom ≫ ((X a).range ◁ conjCross real ru X hru fix Z j b) ≫
        (α_ (X a).range Z.range (X b).range).inv ≫ (conjCross real ru X hru fix Z j a ▷ (X b).range) ≫
        (α_ Z.range (X a).range (X b).range).hom =
      d.adjoint ((liftLettersOf real ru X hru fix hut Z lawZ).word
        ((liftFamily real ru X hru fix hut law).pairW a b)).map := by
  have hinv := cable_left_inv ((liftLettersOf real ru X hru fix hut Z lawZ).word
      (FreeMonoidalCategory.of (.inr (.inr a)))).map
    ((liftLettersOf real ru X hru fix hut Z lawZ).word (FreeMonoidalCategory.of (.inr (.inr b)))).map
    (conjCross real ru X hru fix Z j a) (conjCross real ru X hru fix Z j b) ha hb
  have hu := ((liftLettersOf real ru X hru fix hut Z lawZ).word
    ((liftFamily real ru X hru fix hut law).pairW a b)).unitary_left
  exact (Category.comp_id _).symm.trans ((congrArg (fun t => _ ≫ t) hu).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) hinv).trans (Category.id_comp _))))

include fix in
/-- **The realized adjoint of the strand of `Z` through the word of two lifts** (Lemma 15.16): when the crossings of
`a` and `b` through the strand are left inverses of the passages of `Z` through them, and the range `J^* J` of
`J = j ι_w` passes the cabled passages of `a` and `b`, the realization of the adjoint of the strand of `Z` through
the word `a b` is the passage of the realized word `a b` through the realization word of `w`, after the range of the
realization of the word beside `J^* J`. -/
theorem conjPass_pair_realize (hj : j ≫ d.adjoint j = 𝟙 _) (a b : Ξ)
    (ha : conjCross real ru X hru fix Z j a ≫ (liftLettersOf real ru X hru fix hut Z lawZ (.inr (.inr a))).map = 𝟙 _)
    (hb : conjCross real ru X hru fix Z j b ≫ (liftLettersOf real ru X hru fix hut Z lawZ (.inr (.inr b))).map = 𝟙 _)
    (ra : ((X a).range ◁ (d.adjoint (j ≫ (liftAlphabet real ru X hru fix).rincl w) ≫
        (j ≫ (liftAlphabet real ru X hru fix).rincl w))) ≫
        (D.cablePassage (X a).letterPassage ((liftAlphabet real ru X hru fix).rword w)).map =
      (D.cablePassage (X a).letterPassage ((liftAlphabet real ru X hru fix).rword w)).map ≫
        ((d.adjoint (j ≫ (liftAlphabet real ru X hru fix).rincl w) ≫
          (j ≫ (liftAlphabet real ru X hru fix).rincl w)) ▷ (X a).range))
    (rb : ((X b).range ◁ (d.adjoint (j ≫ (liftAlphabet real ru X hru fix).rincl w) ≫
        (j ≫ (liftAlphabet real ru X hru fix).rincl w))) ≫
        (D.cablePassage (X b).letterPassage ((liftAlphabet real ru X hru fix).rword w)).map =
      (D.cablePassage (X b).letterPassage ((liftAlphabet real ru X hru fix).rword w)).map ≫
        ((d.adjoint (j ≫ (liftAlphabet real ru X hru fix).rincl w) ≫
          (j ≫ (liftAlphabet real ru X hru fix).rincl w)) ▷ (X b).range)) :
    (liftAlphabet real ru X hru fix).realize
        (U := FreeMonoidalCategory.tensor ((liftFamily real ru X hru fix hut law).pairW a b) w)
        (V := FreeMonoidalCategory.tensor w ((liftFamily real ru X hru fix hut law).pairW a b))
        (d.adjoint (conjPass (liftLettersOf real ru X hru fix hut Z lawZ) j
          ((liftFamily real ru X hru fix hut law).pairW a b)).hom) =
      (D.appendIso _ _).hom ≫
        ((liftFamily real ru X hru fix hut law).pairRange a b ⊗ₘ
          (d.adjoint (j ≫ (liftAlphabet real ru X hru fix).rincl w) ≫ (j ≫ (liftAlphabet real ru X hru fix).rincl w))) ≫
        (liftFamily real ru X hru fix hut law).pairRealPass a b ((liftAlphabet real ru X hru fix).rword w) ≫
        (D.appendIso _ _).inv := by
  have hJ : (j ≫ (liftAlphabet real ru X hru fix).rincl w) ≫ d.adjoint (j ≫ (liftAlphabet real ru X hru fix).rincl w)
      = 𝟙 _ := by
    have hw := (liftAlphabet real ru X hru fix).rincl_iso w
    have h2 : (liftAlphabet real ru X hru fix).rincl w ≫ d.adjoint ((liftAlphabet real ru X hru fix).rincl w) ≫
        d.adjoint j = d.adjoint j :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d.adjoint j) hw).trans (Category.id_comp _))
    rw [d.adjoint_comp, Category.assoc]
    exact (congrArg (j ≫ ·) h2).trans hj
  have hP := (liftAlphabet real ru X hru fix).rincl_iso ((liftFamily real ru X hru fix hut law).pairW a b)
  have g := realized_tensorCross_assoc _ _ hP _ _ hJ _ _ ra rb (D.appendIso _ _).inv
  have hT := cablePassage_tensorLeft_map (D := D) ((liftFamily real ru X hru fix hut law).q a)
    ((liftFamily real ru X hru fix hut law).q b) ((liftAlphabet real ru X hru fix).rword w)
  have hc := conjCross_eq_adjoint real ru X hru fix hut law Z lawZ j a b ha hb
  -- the realized adjoint strand, as the cable of the crossings read between the realizations
  have e : (liftAlphabet real ru X hru fix).realize
        (U := FreeMonoidalCategory.tensor ((liftFamily real ru X hru fix hut law).pairW a b) w)
        (V := FreeMonoidalCategory.tensor w ((liftFamily real ru X hru fix hut law).pairW a b))
        (d.adjoint (conjPass (liftLettersOf real ru X hru fix hut Z lawZ) j
          ((liftFamily real ru X hru fix hut law).pairW a b)).hom) =
      (D.appendIso _ _).hom ≫ ((d.adjoint ((liftFamily real ru X hru fix hut law).pairIncl a b) ⊗ₘ
        d.adjoint (j ≫ (liftAlphabet real ru X hru fix).rincl w)) ≫
        ((α_ (X a).range (X b).range Z.range).hom ≫ ((X a).range ◁ conjCross real ru X hru fix Z j b) ≫
          (α_ (X a).range Z.range (X b).range).inv ≫ (conjCross real ru X hru fix Z j a ▷ (X b).range) ≫
          (α_ Z.range (X a).range (X b).range).hom) ≫
        (((j ≫ (liftAlphabet real ru X hru fix).rincl w) ⊗ₘ (liftFamily real ru X hru fix hut law).pairIncl a b) ≫
          (D.appendIso _ _).inv)) := by
    rw [hc]
    unfold Realized.realize
    change d.adjoint (((liftAlphabet real ru X hru fix).rincl ((liftFamily real ru X hru fix hut law).pairW a b) ⊗ₘ
        (liftAlphabet real ru X hru fix).rincl w) ≫ (D.appendIso _ _).inv) ≫
      d.adjoint ((d.adjoint j ▷ _) ≫ ((liftLettersOf real ru X hru fix hut Z lawZ).word
        ((liftFamily real ru X hru fix hut law).pairW a b)).map ≫ (_ ◁ j)) ≫
      (((liftAlphabet real ru X hru fix).rincl w ⊗ₘ
        (liftAlphabet real ru X hru fix).rincl ((liftFamily real ru X hru fix hut law).pairW a b)) ≫
        (D.appendIso _ _).inv) = _
    simp only [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom',
      adjoint_whiskerRight', d.adjoint_adjoint, Category.assoc]
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    simp only [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', adjoint_id', tensorHom_comp_tensorHom_assoc,
      Category.comp_id, adjoint_comp', Category.assoc]
    erw [adjoint_id', Category.comp_id]
    rfl
  rw [e]
  unfold DetectorFamily.pairRealPass
  rw [hT]
  exact congrArg ((D.appendIso _ _).hom ≫ ·) g

end SymPlGH.Evaluation.Odd.Detectors.Alpha
