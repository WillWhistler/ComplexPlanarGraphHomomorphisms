module

public import SymPlGH.Paper.OddMomentStandardBalance
public import SymPlGH.Tensor.Symmetry.DirectSum

@[expose] public section

attribute [local simp] Function.swap

/-!
# Spherical pairs on ranges and on orthogonal sums

* **Ranges.** Let `P` be a conjugate pair of `X`, `ι : Y ⟶ X` an isometry with projection `e = ι^* ι`, and
  `κ : Ȳ ⟶ X̄` an isometry whose projection `κ^* κ` is the bending of `e` (for a spherical pair the bending of a
  projection is a projection, by `rmate_eq_lmate`). Then the cups restricted by `ι^*` and `κ^*` form a pair of `Y`
  (`restrict`), whose functionals are those of `P` at `ι^* W ι` (`lfun_restrict`, `rfun_restrict`); so the
  restriction of a spherical pair is spherical.
* **Sums.** For an orthogonal sum `X` of objects `A_j` with pairs `P_j`, and an orthogonal sum `X̄` of their
  conjugates, the sums of the cups form a pair of `X` (`sumPair`), whose functionals are the sums of those of the
  `P_j` at the blocks; so the sum of spherical pairs is spherical.
* **Standard facts.** For spherical pairs the bending commutes with the adjoint, `(g^∨)^* = (g^*)^∨`
  (`adjoint_rmate_sph`), the bending of a unitary is unitary (`rmate_unitary`), and two spherical pairs of one
  object differ by a unitary (`sph_unique`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace Sph

section Restrict

variable {X Y Yb : C} (P : ConjugatePair d X) (ι : Y ⟶ X) (κ : Yb ⟶ P.dual)
  (hι : ι ≫ d.adjoint ι = 𝟙 Y) (hκ : κ ≫ d.adjoint κ = 𝟙 Yb)
  (hr : d.adjoint κ ≫ κ = rmate P P (d.adjoint ι ≫ ι))

/-- **The restriction of a conjugate pair to a range**, along isometries `ι : Y ⟶ X` and `κ : Ȳ ⟶ X̄` whose
projections are bent into each other. -/
def restrict : ConjugatePair d Y where
  dual := Yb
  s := P.s ≫ d.adjoint ι ▷ P.dual ≫ Y ◁ d.adjoint κ
  r := P.r ≫ d.adjoint κ ▷ X ≫ Yb ◁ d.adjoint ι
  zig := by
    have adjr : d.adjoint (P.r ≫ d.adjoint κ ▷ X ≫ Yb ◁ d.adjoint ι) =
        Yb ◁ ι ≫ κ ▷ X ≫ d.adjoint P.r := by
      simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
        Category.assoc]
    rw [adjr]
    have cup := cup_rmate P P (d.adjoint ι ≫ ι)
    calc Yb ◁ (P.s ≫ d.adjoint ι ▷ P.dual ≫ Y ◁ d.adjoint κ) ≫ (α_ _ _ _).inv ≫
          (Yb ◁ ι ≫ κ ▷ X ≫ d.adjoint P.r) ▷ Yb
        = Yb ◁ P.s ⊗≫ Yb ◁ (d.adjoint ι ▷ P.dual) ⊗≫
            ((Yb ⊗ Y) ◁ d.adjoint κ ≫ (Yb ◁ ι) ▷ Yb) ⊗≫ (κ ▷ X) ▷ Yb ⊗≫ d.adjoint P.r ▷ Yb := by
          monoidal
      _ = Yb ◁ P.s ⊗≫ Yb ◁ (d.adjoint ι ▷ P.dual) ⊗≫ (Yb ◁ ι) ▷ P.dual ⊗≫
            ((Yb ⊗ X) ◁ d.adjoint κ ≫ (κ ▷ X) ▷ Yb) ⊗≫ d.adjoint P.r ▷ Yb := by
          rw [whisker_exchange]; monoidal
      _ = Yb ◁ P.s ⊗≫ Yb ◁ (d.adjoint ι ▷ P.dual) ⊗≫ (Yb ◁ ι) ▷ P.dual ⊗≫ (κ ▷ X) ▷ P.dual ⊗≫
            ((P.dual ⊗ X) ◁ d.adjoint κ ≫ d.adjoint P.r ▷ Yb) := by
          rw [whisker_exchange]; monoidal
      _ = Yb ◁ (P.s ≫ (d.adjoint ι ≫ ι) ▷ P.dual) ⊗≫ (κ ▷ X) ▷ P.dual ⊗≫
            d.adjoint P.r ▷ P.dual ⊗≫ 𝟙_ C ◁ d.adjoint κ := by
          rw [whisker_exchange]; monoidal
      _ = Yb ◁ (P.s ≫ X ◁ (d.adjoint κ ≫ κ)) ⊗≫ (κ ▷ X) ▷ P.dual ⊗≫
            d.adjoint P.r ▷ P.dual ⊗≫ 𝟙_ C ◁ d.adjoint κ := by rw [hr, cup]
      _ = Yb ◁ P.s ⊗≫ ((Yb ⊗ X) ◁ (d.adjoint κ ≫ κ) ≫ (κ ▷ X) ▷ P.dual) ⊗≫
            d.adjoint P.r ▷ P.dual ⊗≫ 𝟙_ C ◁ d.adjoint κ := by monoidal
      _ = Yb ◁ P.s ⊗≫ (κ ▷ X) ▷ P.dual ⊗≫
            ((P.dual ⊗ X) ◁ (d.adjoint κ ≫ κ) ≫ d.adjoint P.r ▷ P.dual) ⊗≫ 𝟙_ C ◁ d.adjoint κ := by
          rw [whisker_exchange]; monoidal
      _ = (Yb ◁ P.s ≫ κ ▷ (X ⊗ P.dual)) ⊗≫ d.adjoint P.r ▷ P.dual ⊗≫
            𝟙_ C ◁ (d.adjoint κ ≫ κ ≫ d.adjoint κ) := by
          rw [whisker_exchange]; monoidal
      _ = (κ ▷ 𝟙_ C ≫ P.dual ◁ P.s) ⊗≫ d.adjoint P.r ▷ P.dual ⊗≫ 𝟙_ C ◁ d.adjoint κ := by
          rw [whisker_exchange, hκ, Category.comp_id]
      _ = (ρ_ Yb).hom ≫ (κ ⊗≫ (P.dual ◁ P.s ≫ (α_ _ _ _).inv ≫ d.adjoint P.r ▷ P.dual) ⊗≫
            d.adjoint κ) ≫ (λ_ Yb).inv := by
          monoidal
      _ = (ρ_ Yb).hom ≫ (κ ≫ d.adjoint κ) ≫ (λ_ Yb).inv := by rw [P.zig]; monoidal
      _ = _ := by rw [hκ, Category.id_comp]
  zag := by
    have adjr : d.adjoint (P.r ≫ d.adjoint κ ▷ X ≫ Yb ◁ d.adjoint ι) =
        Yb ◁ ι ≫ κ ▷ X ≫ d.adjoint P.r := by
      simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
        Category.assoc]
    rw [adjr]
    have cap := cap_rmate P P (d.adjoint ι ≫ ι)
    calc (P.s ≫ d.adjoint ι ▷ P.dual ≫ Y ◁ d.adjoint κ) ▷ Y ≫ (α_ _ _ _).hom ≫
          Y ◁ (Yb ◁ ι ≫ κ ▷ X ≫ d.adjoint P.r)
        = P.s ▷ Y ⊗≫ (d.adjoint ι ▷ P.dual) ▷ Y ⊗≫ Y ◁ (d.adjoint κ ▷ Y ≫ Yb ◁ ι) ⊗≫
            Y ◁ (κ ▷ X ≫ d.adjoint P.r) := by monoidal
      _ = P.s ▷ Y ⊗≫ (d.adjoint ι ▷ P.dual) ▷ Y ⊗≫ Y ◁ (P.dual ◁ ι) ⊗≫
            Y ◁ ((d.adjoint κ ≫ κ) ▷ X ≫ d.adjoint P.r) := by
          rw [← whisker_exchange]; monoidal
      _ = P.s ▷ Y ⊗≫ (d.adjoint ι ▷ P.dual) ▷ Y ⊗≫ Y ◁ (P.dual ◁ ι) ⊗≫
            Y ◁ (P.dual ◁ (d.adjoint ι ≫ ι) ≫ d.adjoint P.r) := by rw [hr, cap]
      _ = P.s ▷ Y ⊗≫ ((d.adjoint ι ▷ P.dual) ▷ Y ≫ (Y ⊗ P.dual) ◁ (ι ≫ d.adjoint ι ≫ ι)) ⊗≫
            Y ◁ d.adjoint P.r := by monoidal
      _ = P.s ▷ Y ⊗≫ ((d.adjoint ι ▷ P.dual) ▷ Y ≫ (Y ⊗ P.dual) ◁ ι) ⊗≫ Y ◁ d.adjoint P.r := by
          rw [reassoc_of% hι]
      _ = P.s ▷ Y ⊗≫ ((X ⊗ P.dual) ◁ ι ≫ (d.adjoint ι ▷ P.dual) ▷ X) ⊗≫ Y ◁ d.adjoint P.r := by
          rw [← whisker_exchange]
      _ = (P.s ▷ Y ≫ (X ⊗ P.dual) ◁ ι) ⊗≫ (d.adjoint ι ▷ (P.dual ⊗ X) ≫ Y ◁ d.adjoint P.r) := by
          monoidal
      _ = (𝟙_ C ◁ ι ≫ P.s ▷ X) ⊗≫ (X ◁ d.adjoint P.r ≫ d.adjoint ι ▷ 𝟙_ C) := by
          rw [← whisker_exchange, ← whisker_exchange]
      _ = 𝟙_ C ◁ ι ⊗≫ (P.s ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ d.adjoint P.r) ⊗≫ d.adjoint ι ▷ 𝟙_ C := by
          monoidal
      _ = (λ_ Y).hom ≫ (ι ≫ d.adjoint ι) ≫ (ρ_ Y).inv := by rw [P.zag]; monoidal
      _ = _ := by rw [hι, Category.id_comp]

theorem restrict_s : (restrict P ι κ hι hκ hr).s = P.s ≫ d.adjoint ι ▷ P.dual ≫ Y ◁ d.adjoint κ := rfl

theorem restrict_r : (restrict P ι κ hι hκ hr).r = P.r ≫ d.adjoint κ ▷ X ≫ Yb ◁ d.adjoint ι := rfl

theorem lfun_restrict (W : Y ⟶ Y) :
    lfun (restrict P ι κ hι hκ hr) W = lfun P (d.adjoint ι ≫ W ≫ ι) := by
  have cup := cup_rmate P P (d.adjoint ι ≫ ι)
  have e1 : (d.adjoint ι ≫ ι) ≫ d.adjoint ι = d.adjoint ι := by rw [Category.assoc, hι, Category.comp_id]
  calc lfun (restrict P ι κ hι hκ hr) W
      = P.s ≫ d.adjoint ι ▷ P.dual ≫ (Y ◁ d.adjoint κ ≫ W ▷ Yb) ≫ Y ◁ κ ≫ ι ▷ P.dual ≫
          d.adjoint P.s := by
        change (P.s ≫ d.adjoint ι ▷ P.dual ≫ Y ◁ d.adjoint κ) ≫ W ▷ Yb ≫
          d.adjoint (P.s ≫ d.adjoint ι ▷ P.dual ≫ Y ◁ d.adjoint κ) = _
        simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
          d.adjoint_adjoint, Category.assoc]
    _ = P.s ≫ d.adjoint ι ▷ P.dual ≫ W ▷ P.dual ≫ (Y ◁ (d.adjoint κ ≫ κ) ≫ ι ▷ P.dual) ≫
          d.adjoint P.s := by
        rw [whisker_exchange]; simp only [whiskerLeft_comp, Category.assoc]
    _ = (P.s ≫ X ◁ (d.adjoint κ ≫ κ)) ≫ (d.adjoint ι ≫ W ≫ ι) ▷ P.dual ≫ d.adjoint P.s := by
        rw [whisker_exchange]
        simp only [comp_whiskerRight, Category.assoc]
        rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
    _ = lfun P (d.adjoint ι ≫ W ≫ ι) := by
        rw [hr, cup, Category.assoc, ← comp_whiskerRight_assoc, ← Category.assoc (d.adjoint ι ≫ ι), e1, lfun]

theorem rfun_restrict (W : Y ⟶ Y) :
    rfun (restrict P ι κ hι hκ hr) W = rfun P (d.adjoint ι ≫ W ≫ ι) := by
  have cap := cap_rmate P P (d.adjoint ι ≫ ι)
  have e1 : (d.adjoint ι ≫ W ≫ ι) ≫ d.adjoint ι ≫ ι = d.adjoint ι ≫ W ≫ ι := by
    simp only [Category.assoc, reassoc_of% hι]
  calc rfun (restrict P ι κ hι hκ hr) W
      = P.r ≫ (d.adjoint κ ▷ X ≫ Yb ◁ (d.adjoint ι ≫ W ≫ ι)) ≫ κ ▷ X ≫ d.adjoint P.r := by
        change (P.r ≫ d.adjoint κ ▷ X ≫ Yb ◁ d.adjoint ι) ≫ Yb ◁ W ≫
          d.adjoint (P.r ≫ d.adjoint κ ▷ X ≫ Yb ◁ d.adjoint ι) = _
        simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
          d.adjoint_adjoint, Category.assoc, whiskerLeft_comp]
    _ = P.r ≫ P.dual ◁ (d.adjoint ι ≫ W ≫ ι) ≫ (d.adjoint κ ≫ κ) ▷ X ≫ d.adjoint P.r := by
        rw [← whisker_exchange]; simp only [comp_whiskerRight, Category.assoc]
    _ = rfun P (d.adjoint ι ≫ W ≫ ι) := by
        rw [hr, cap, ← whiskerLeft_comp_assoc, e1, rfun]

theorem spherical_restrict (hP : Spherical P) : Spherical (restrict P ι κ hι hκ hr) := fun W => by
  rw [lfun_restrict, rfun_restrict, hP]

end Restrict

section Sum

variable {X Xb : C} {n : ℕ} {A : Fin n → C} (P : ∀ j, ConjugatePair d (A j)) (D : OrthDecomp d X n A)
  (D' : OrthDecomp d Xb n (fun j => (P j).dual))

theorem lfun_directSum (W : X ⟶ X) :
    lfun (ConjugatePair.directSum P D D') W = ∑ j, lfun (P j) (D.ι j ≫ W ≫ d.adjoint (D.ι j)) := by
  have h1 : ∀ m, X ◁ D'.ι m ≫ d.adjoint (ConjugatePair.sumS P D D') =
      d.adjoint (D.ι m) ▷ (P m).dual ≫ d.adjoint (P m).s := by
    intro m
    have := congrArg d.adjoint (ConjugatePair.sumS_whisker P D D' m)
    simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
      Category.assoc] using this
  calc lfun (ConjugatePair.directSum P D D') W
      = ConjugatePair.sumS P D D' ≫ (W ▷ Xb ≫ X ◁ (∑ j, d.adjoint (D'.ι j) ≫ D'.ι j)) ≫
          d.adjoint (ConjugatePair.sumS P D D') := by
        rw [D'.total, whiskerLeft_id, Category.comp_id]; rfl
    _ = ∑ j, (ConjugatePair.sumS P D D' ≫ X ◁ d.adjoint (D'.ι j)) ≫ W ▷ (P j).dual ≫
          (X ◁ D'.ι j ≫ d.adjoint (ConjugatePair.sumS P D D')) := by
        simp only [whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp,
          whiskerLeft_comp, Category.assoc]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← whisker_exchange_assoc]
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ConjugatePair.sumS_whisker, h1, lfun]
        simp only [comp_whiskerRight, Category.assoc, Category.comp_id]

theorem rfun_directSum (W : X ⟶ X) :
    rfun (ConjugatePair.directSum P D D') W = ∑ j, rfun (P j) (D.ι j ≫ W ≫ d.adjoint (D.ι j)) := by
  have h1 : ∀ m, ConjugatePair.sumR P D D' ≫ d.adjoint (D'.ι m) ▷ X =
      (P m).r ≫ (P m).dual ◁ D.ι m := by
    intro m
    have := congrArg d.adjoint (ConjugatePair.whisker'_adjoint_sumR P D D' m)
    simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint]
      using this
  calc rfun (ConjugatePair.directSum P D D') W
      = ConjugatePair.sumR P D D' ≫ ((∑ j, d.adjoint (D'.ι j) ≫ D'.ι j) ▷ X ≫ Xb ◁ W) ≫
          d.adjoint (ConjugatePair.sumR P D D') := by
        rw [D'.total, id_whiskerRight, Category.id_comp]; rfl
    _ = ∑ j, (ConjugatePair.sumR P D D' ≫ d.adjoint (D'.ι j) ▷ X) ≫ (P j).dual ◁ W ≫
          (D'.ι j ▷ X ≫ d.adjoint (ConjugatePair.sumR P D D')) := by
        simp only [sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp,
          comp_whiskerRight, Category.assoc]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [whisker_exchange_assoc]
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h1, ConjugatePair.whisker'_adjoint_sumR, rfun]
        simp only [whiskerLeft_comp, Category.assoc]

/-- **The direct sum of spherical pairs is spherical.** -/
theorem spherical_directSum (hP : ∀ j, Spherical (P j)) :
    Spherical (ConjugatePair.directSum P D D') := fun W => by
  rw [lfun_directSum, rfun_directSum]
  exact Finset.sum_congr rfl fun j _ => hP j _

end Sum

section Exists

theorem adjoint_rmate {X X' : C} (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    d.adjoint (rmate P P' T) = lmate P' P (d.adjoint T) := by
  simp only [rmate, lmate, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    MonoidalDagger.adjoint_associator_inv, MonoidalDagger.adjoint_rightUnitor_inv, d.adjoint_leftUnitor,
    d.adjoint_adjoint, d.adjoint_associator, Category.assoc]
  monoidal

theorem rmate_comp {X : C} (P : ConjugatePair d X) (e e' : X ⟶ X) :
    rmate P P (e ≫ e') = rmate P P e' ≫ rmate P P e :=
  @comp_rightAdjointMate C _ _ X X X P.hasRightDual P.hasRightDual P.hasRightDual e e'

variable [∀ A B : C, FiniteDimensional ℂ (A ⟶ B)]

/-- **A range of an object with a spherical pair has a spherical pair**, in a category in which the projections
have ranges. -/
theorem exists_spherical_of_isometry (τ : d.toComplexDagger.RowState (𝟙_ C))
    (rng : ∀ (Z : C) (q : Z ⟶ Z), q ≫ q = q → d.adjoint q = q →
      ∃ (W : C) (κ : W ⟶ Z), κ ≫ d.adjoint κ = 𝟙 W ∧ d.adjoint κ ≫ κ = q)
    {X Y : C} (P : ConjugatePair d X) (hP : Spherical P) (ι : Y ⟶ X) (hι : ι ≫ d.adjoint ι = 𝟙 Y) :
    ∃ Q : ConjugatePair d Y, Spherical Q := by
  have he : (d.adjoint ι ≫ ι) ≫ (d.adjoint ι ≫ ι) = d.adjoint ι ≫ ι := by
    rw [Category.assoc, reassoc_of% hι]
  have hes : d.adjoint (d.adjoint ι ≫ ι) = d.adjoint ι ≫ ι := by
    rw [d.adjoint_comp, d.adjoint_adjoint]
  have hq : rmate P P (d.adjoint ι ≫ ι) ≫ rmate P P (d.adjoint ι ≫ ι) = rmate P P (d.adjoint ι ≫ ι) := by
    rw [← rmate_comp, he]
  have hqs : d.adjoint (rmate P P (d.adjoint ι ≫ ι)) = rmate P P (d.adjoint ι ≫ ι) := by
    rw [adjoint_rmate, hes, ← rmate_eq_lmate P P τ hP (spherical_dual hP) hP]
  obtain ⟨W, κ, hκ, hr⟩ := rng _ _ hq hqs
  exact ⟨restrict P ι κ hι hκ hr, spherical_restrict P ι κ hι hκ hr hP⟩

/-- **An orthogonal sum of objects with spherical pairs has a spherical pair**, in a category with orthogonal
sums. -/
theorem exists_spherical_of_decomp (sums : SymPlGH.Decision.Spaces.Pair.HasOrthSums d) {X : C} {n : ℕ}
    {A : Fin n → C} (D : OrthDecomp d X n A) (hA : ∀ j, ∃ P : ConjugatePair d (A j), Spherical P) :
    ∃ Q : ConjugatePair d X, Spherical Q := by
  choose P hP using hA
  obtain ⟨Xb, ⟨D'⟩⟩ := sums n (fun j => (P j).dual)
  exact ⟨ConjugatePair.directSum P D D', spherical_directSum P D D' hP⟩

end Exists

section Standard

variable [∀ A B : C, FiniteDimensional ℂ (A ⟶ B)]

/-- **The bending through spherical pairs commutes with the adjoint**: `(T^∨)^* = (T^*)^∨`. -/
theorem adjoint_rmate_sph (τ : d.toComplexDagger.RowState (𝟙_ C)) {X X' : C} {P : ConjugatePair d X} {P' : ConjugatePair d X'} (hP : Spherical P)
    (hP' : Spherical P') (T : X ⟶ X') : d.adjoint (rmate P P' T) = rmate P' P (d.adjoint T) := by
  rw [adjoint_rmate, rmate_eq_lmate P' P τ hP' (spherical_dual hP') hP]

theorem rmate_comp' {X X' X'' : C} (P : ConjugatePair d X) (P' : ConjugatePair d X')
    (P'' : ConjugatePair d X'') (f : X ⟶ X') (g : X' ⟶ X'') :
    rmate P P'' (f ≫ g) = rmate P' P'' g ≫ rmate P P' f :=
  @comp_rightAdjointMate C _ _ X X' X'' P.hasRightDual P'.hasRightDual P''.hasRightDual f g

theorem rmate_id {X : C} (P : ConjugatePair d X) : rmate P P (𝟙 X) = 𝟙 _ :=
  @rightAdjointMate_id C _ _ X P.hasRightDual

/-- **The bending of a unitary through spherical pairs is unitary.** -/
theorem rmate_unitary (τ : d.toComplexDagger.RowState (𝟙_ C)) {X X' : C} {P : ConjugatePair d X} {P' : ConjugatePair d X'} (hP : Spherical P)
    (hP' : Spherical P') {T : X ⟶ X'} (h1 : T ≫ d.adjoint T = 𝟙 X) (h2 : d.adjoint T ≫ T = 𝟙 X') :
    rmate P P' T ≫ d.adjoint (rmate P P' T) = 𝟙 _ ∧ d.adjoint (rmate P P' T) ≫ rmate P P' T = 𝟙 _ := by
  rw [adjoint_rmate_sph τ hP hP', ← rmate_comp', ← rmate_comp', h1, h2, rmate_id, rmate_id]
  exact ⟨rfl, rfl⟩

/-- **Spherical pairs are unique up to a unitary**: two spherical pairs of `X` differ by the unitary
`u : X̄ ⟶ X̄'`, the bending of the identity, with `s' = (1 u) s` and `r' = (u 1) r`. -/
theorem sph_unique (τ : d.toComplexDagger.RowState (𝟙_ C)) {X : C} {P P' : ConjugatePair d X} (hP : Spherical P) (hP' : Spherical P') :
    ∃ u : P.dual ⟶ P'.dual, u ≫ d.adjoint u = 𝟙 _ ∧ d.adjoint u ≫ u = 𝟙 _ ∧
      P'.s = P.s ≫ X ◁ u ∧ P'.r = P.r ≫ u ▷ X := by
  have uv : rmate P' P (𝟙 X) ≫ rmate P P' (𝟙 X) = 𝟙 _ := by rw [← rmate_comp', Category.id_comp, rmate_id]
  have vu : rmate P P' (𝟙 X) ≫ rmate P' P (𝟙 X) = 𝟙 _ := by rw [← rmate_comp', Category.id_comp, rmate_id]
  have adj : d.adjoint (rmate P' P (𝟙 X)) = rmate P P' (𝟙 X) := by
    rw [adjoint_rmate_sph τ hP' hP, d.adjoint_id]
  refine ⟨rmate P' P (𝟙 X), by rw [adj, uv], by rw [adj, vu], ?_, ?_⟩
  · have h := cup_rmate P P' (𝟙 X)
    rw [id_whiskerRight, Category.comp_id] at h
    rw [← h, Category.assoc, ← whiskerLeft_comp, vu, whiskerLeft_id, Category.comp_id]
  · have h := cup_lmate P P' (𝟙 X)
    rw [whiskerLeft_id, Category.comp_id, ← rmate_eq_lmate P P' τ hP (spherical_dual hP) hP'] at h
    rw [← h, Category.assoc, ← comp_whiskerRight, vu, id_whiskerRight, Category.comp_id]

end Standard

end Sph

end Generic

end SymPlGH.Paper.OddMoment
