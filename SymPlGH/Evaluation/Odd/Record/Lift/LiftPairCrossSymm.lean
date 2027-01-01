module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCentreCross

/-!
# The realized passage of a pair of lifts through a lift as the adjoint of the realized passage of the lift through the
pair (Section 15)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1`; at independent positions the crossing is the restriction of
the passage through the physical word).

For a family of total-zero lifts whose crossings are symmetric (`LiftSymm`), and lifts `a`, `b`, `x`:

* `tensorCross_eq_adjoint`: **the cable of the crossings of `a` and `b` through `x` is the adjoint of the passage of `x`
  through the word `a b`** (the passages are unitary, and the cable of the crossings is a left inverse,
  `cable_left_inv`);
* `liftFamily_pairRealPass_symm`: **the passage of the realized word `a b` through the realization word of `x`, on the
  range of the realization of the word and of `x`, is the adjoint of the realization of the passage of `x` through the
  word `a b`** (`liftFamily_realize_tensorCross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- The adjoint of a map conjugated by `Aᴴ` and `B`. -/
theorem adjoint_conj_eq {X₁ Y₁ Z₁ W₁ : C} (A : X₁ ⟶ Y₁) (c : X₁ ⟶ Z₁) (B : Z₁ ⟶ W₁) :
    d.adjoint (d.adjoint A ≫ c ≫ B) = d.adjoint B ≫ d.adjoint c ≫ A := by
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]

include fix in
/-- **The cable of the crossings of `a` and `b` through `x` is the adjoint of the passage of `x` through the word
`a b`**, for symmetric crossings. -/
theorem tensorCross_eq_adjoint (symm : LiftSymm real X) (a b x : Ξ) :
    (α_ (X a).range (X b).range (X x).range).hom ≫ ((X a).range ◁ liftCross real X b x) ≫
        (α_ (X a).range (X x).range (X b).range).inv ≫ (liftCross real X a x ▷ (X b).range) ≫
        (α_ (X x).range (X a).range (X b).range).hom =
      d.adjoint (((liftFamily real ru X hru fix hut law).letters x).word
        ((liftFamily real ru X hru fix hut law).pairW a b)).map := by
  have hinv := cable_left_inv (((liftFamily real ru X hru fix hut law).letters x).word
      (FreeMonoidalCategory.of (.inr (.inr a)))).map
    (((liftFamily real ru X hru fix hut law).letters x).word (FreeMonoidalCategory.of (.inr (.inr b)))).map
    (liftCross real X a x) (liftCross real X b x) (symm a x) (symm b x)
  have hu := (((liftFamily real ru X hru fix hut law).letters x).word
    ((liftFamily real ru X hru fix hut law).pairW a b)).unitary_left
  exact (Category.comp_id _).symm.trans ((congrArg (fun t => _ ≫ t) hu).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) hinv).trans (Category.id_comp _))))

include fix in
/-- **The passage of the realized word `a b` through the realization word of `x`, on the ranges of the realizations
of the word and of `x`, is the adjoint of the realized passage of `x` through the word `a b`** (Section 15), for
symmetric crossings. -/
theorem liftFamily_pairRealPass_symm (symm : LiftSymm real X) (a b x : Ξ) :
    (D.appendIso _ _).hom ≫
      ((liftFamily real ru X hru fix hut law).pairRange a b ⊗ₘ
        (d.adjoint (lincl real X (.inr (.inr x))) ≫ lincl real X (.inr (.inr x)))) ≫
      (liftFamily real ru X hru fix hut law).pairRealPass a b (lword real X (.inr (.inr x))) ≫
      (D.appendIso _ _).inv =
    d.adjoint ((liftAlphabet real ru X hru fix).realize
      (U := FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (.inr (.inr x)))
        ((liftFamily real ru X hru fix hut law).pairW a b))
      (V := FreeMonoidalCategory.tensor ((liftFamily real ru X hru fix hut law).pairW a b)
        (FreeMonoidalCategory.of (.inr (.inr x))))
      (((liftFamily real ru X hru fix hut law).letters x).word
        ((liftFamily real ru X hru fix hut law).pairW a b)).map) := by
  have h1 := liftFamily_realize_tensorCross real ru X hru fix hut law a b x
  have h2 := congrArg (fun t => d.adjoint ((liftAlphabet real ru X hru fix).rincl (FreeMonoidalCategory.tensor
      ((liftFamily real ru X hru fix hut law).pairW a b) (FreeMonoidalCategory.of (.inr (.inr x))))) ≫ t ≫
      (liftAlphabet real ru X hru fix).rincl (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (.inr (.inr x)))
        ((liftFamily real ru X hru fix hut law).pairW a b)))
    (tensorCross_eq_adjoint real ru X hru fix hut law symm a b x)
  refine h1.symm.trans (h2.trans ?_)
  unfold Realized.realize
  exact (adjoint_conj_eq _ _ _).symm

end SymPlGH.Evaluation.Odd.Detectors.Alpha
