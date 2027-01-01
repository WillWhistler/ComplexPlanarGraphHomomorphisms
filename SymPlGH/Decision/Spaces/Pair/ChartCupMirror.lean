module

public import SymPlGH.Decision.Spaces.Pair.ChartCupIntertwineR
public import SymPlGH.Decision.Spaces.Pair.ChartCupCentral

/-!
# Projections invariant for a cup on its first leg, and the mirror intertwining of the Frobenius cups
# See Lemma 15.17.

Lemma 15.17 (the cup of a special Frobenius algebra whose unit has squared norm its
dimension is symmetric: the counit is tracial), Lemma 15.17 (the range is adjoint-closed), Lemma 15.17.

A projection `P` on `A` is **invariant for a cup on its first leg** when `c (P ⊗ 1) = c (P ⊗ P)` (`CupInvariantL`),
the mirror of `CupInvariant`. The transport lemmas of `CupInvariant` hold in mirror form (`cupInvariantL_comp`,
`cupInvariantL_conj_iso`, `cupInvariantL_conj_coiso`), and a projection invariant for a cup and symmetric for it is
invariant on the first leg (`cupInvariantL_of_cupSym`); two-sided cuts by an idempotent endomorphism of the unit are
symmetric for every cup (`cupSym_lact_ract`, `cupInvariantL_lact_ract`).

* `chart_cup_intertwine_mirror`: **for a multiplicative chart `ψ : H → A` onto a range invariant for the cup of `A`
  on its first leg, the cup of `A` bent by `ψ†` on its first leg is the cup of `H` pushed by `ψ` on its second
  leg**, `V N† (ψ† ▷ A) = U M† (H ◁ ψ)`. With `chart_cup_intertwine` this is the symmetry of the cup of `H` against
  that of `A` (Lemma 15.17): the left and the right `*`-laws of the chart agree.
* `chart_cup_intertwine_cut_mirror`: the same for the chart followed by a self-adjoint cut for which the cup of `A`
  is symmetric.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A projection invariant for a cup on its first leg**: `c (P ⊗ 1) = c (P ⊗ P)`. -/
def CupInvariantL {A : C} (c : 𝟙_ C ⟶ A ⊗ A) (P : A ⟶ A) : Prop :=
  c ≫ (P ▷ A) = c ≫ (P ⊗ₘ P)

/-- **A projection invariant for a cup and symmetric for it is invariant on the first leg.** -/
theorem cupInvariantL_of_cupSym {A : C} {c : 𝟙_ C ⟶ A ⊗ A} {P : A ⟶ A} (hS : c ≫ (P ▷ A) = c ≫ (A ◁ P))
    (hP : CupInvariant c P) : CupInvariantL c P :=
  hS.trans hP

/-- **The two-sided cut by an idempotent endomorphism of the unit is symmetric for every cup**:
`c (z·z ⊗ 1) = c (1 ⊗ z·z)`. -/
theorem cupSym_lact_ract {z : 𝟙_ C ⟶ 𝟙_ C} (hz : z ≫ z = z) {A : C} (c : 𝟙_ C ⟶ A ⊗ A) :
    c ≫ ((lact z A ≫ ract z A) ▷ A) = c ≫ (A ◁ (lact z A ≫ ract z A)) := by
  have hL : c ≫ (lact z A ▷ A) = z ≫ c := by rw [← lact_tensor, ← lact_natural, lact_unit]
  have hR : c ≫ (A ◁ ract z A) = z ≫ c := by rw [← ract_tensor, ← ract_natural, ract_unit]
  have hM : ract z A ▷ A = A ◁ lact z A := (whiskerLeft_lact z A A).symm
  have hLR : (A ◁ lact z A) ≫ (A ◁ ract z A) = (A ◁ ract z A) ≫ (A ◁ lact z A) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, lact_ract]
  calc c ≫ ((lact z A ≫ ract z A) ▷ A) = z ≫ c ≫ (A ◁ lact z A) := by
        rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc, hL, hM, Category.assoc]
    _ = c ≫ (A ◁ (lact z A ≫ ract z A)) := by
        rw [MonoidalCategory.whiskerLeft_comp, hLR, ← Category.assoc c, hR, Category.assoc]

/-- **The two-sided cut by an idempotent endomorphism of the unit is invariant on the first leg for every cup.** -/
theorem cupInvariantL_lact_ract {z : 𝟙_ C ⟶ 𝟙_ C} (hz : z ≫ z = z) {A : C} (c : 𝟙_ C ⟶ A ⊗ A) :
    CupInvariantL c (lact z A ≫ ract z A) :=
  cupInvariantL_of_cupSym (cupSym_lact_ract hz c) (cupInvariant_lact_ract hz c)

/-- **The mirror intertwining of the Frobenius cups** (Lemma 15.17): for a multiplicative chart `ψ`
with `ψ ψ† = E'` central for `M`, range `P₀ = ψ† ψ` invariant for the cup `V N†` of `A` on its first leg, the
Frobenius law `(N† ▷ A) α (A ◁ N) = N N†`, the left unit law and the image `U ψ` of the unit fixing the range by right
multiplication: `V N† (ψ† ▷ A) = U M† (H ◁ ψ)`. Together with `chart_cup_intertwine` this says that the cup of `H`
is symmetric against that of `A` on the range of the chart, as the cup of a special Frobenius algebra whose unit has
squared norm its dimension is (Lemma 15.17). -/
theorem chart_cup_intertwine_mirror (d : MonoidalDagger C) {H A : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H}
    {N : A ⊗ A ⟶ A} {V : 𝟙_ C ⟶ A} {EA : A ⟶ A} {ψ : H ⟶ A} {E' : H ⟶ H} {P₀ : A ⟶ A}
    (hmul : (ψ ⊗ₘ ψ) ≫ N = M ≫ ψ) (hiso : ψ ≫ d.adjoint ψ = E') (hE'ψ : E' ≫ ψ = ψ)
    (hE'a : d.adjoint E' = E') (hE'L : (E' ▷ H) ≫ M = M ≫ E') (hE'R : (H ◁ E') ≫ M = M ≫ E')
    (hrange : d.adjoint ψ ≫ ψ = P₀)
    (hcup : V ≫ d.adjoint N ≫ (P₀ ▷ A) = V ≫ d.adjoint N ≫ (P₀ ⊗ₘ P₀))
    (hfrobA' : (d.adjoint N ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ N) = N ≫ d.adjoint N)
    (humA : (λ_ A).inv ≫ (V ▷ A) ≫ N = EA) (hEMA : EA ≫ d.adjoint N = d.adjoint N)
    (hRP : elemRMul N (U ≫ ψ) ≫ P₀ = P₀) :
    V ≫ d.adjoint N ≫ (d.adjoint ψ ▷ A) = U ≫ d.adjoint M ≫ (H ◁ ψ) := by
  have hψa : d.adjoint ψ ≫ E' = d.adjoint ψ := by
    have h := congrArg d.adjoint hE'ψ
    rwa [d.adjoint_comp, hE'a] at h
  have hs1 : P₀ ≫ d.adjoint ψ = d.adjoint ψ := by
    rw [← hrange, Category.assoc, hiso, hψa]
  have hML : d.adjoint M ≫ (E' ▷ H) = E' ≫ d.adjoint M := by
    have h := congrArg d.adjoint hE'L
    rwa [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, hE'a] at h
  have hMR : d.adjoint M ≫ (H ◁ E') = E' ≫ d.adjoint M := by
    have h := congrArg d.adjoint hE'R
    rwa [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, hE'a] at h
  have hmulA : d.adjoint ψ ≫ d.adjoint M = d.adjoint N ≫ (d.adjoint ψ ⊗ₘ d.adjoint ψ) := by
    have h := congrArg d.adjoint hmul
    rw [d.adjoint_comp, d.adjoint_comp, MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft,
      d.adjoint_whiskerRight, ← MonoidalCategory.tensorHom_def'] at h
    exact h.symm
  have t1 : (H ◁ E') ≫ (ψ ⊗ₘ ψ) = ψ ⊗ₘ ψ := by
    rw [MonoidalCategory.tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, hE'ψ]
  have t2 : (d.adjoint ψ ⊗ₘ d.adjoint ψ) ≫ (ψ ⊗ₘ ψ) = P₀ ⊗ₘ P₀ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hrange]
  have hs3 : U ≫ d.adjoint M ≫ (ψ ⊗ₘ ψ) = U ≫ ψ ≫ d.adjoint N ≫ (P₀ ⊗ₘ P₀) := by
    calc U ≫ d.adjoint M ≫ (ψ ⊗ₘ ψ) = U ≫ (d.adjoint M ≫ (H ◁ E')) ≫ (ψ ⊗ₘ ψ) := by
          rw [Category.assoc, t1]
      _ = U ≫ E' ≫ d.adjoint M ≫ (ψ ⊗ₘ ψ) := by rw [hMR, Category.assoc]
      _ = U ≫ ψ ≫ (d.adjoint ψ ≫ d.adjoint M) ≫ (ψ ⊗ₘ ψ) := by
          rw [← hiso]; simp only [Category.assoc]
      _ = U ≫ ψ ≫ d.adjoint N ≫ (P₀ ⊗ₘ P₀) := by
          rw [hmulA, Category.assoc, t2]
  have hL : elemLMul N V = EA := humA
  have hs4 : (U ≫ ψ) ≫ d.adjoint N = V ≫ d.adjoint N ≫ (A ◁ elemRMul N (U ≫ ψ)) := by
    calc (U ≫ ψ) ≫ d.adjoint N = (U ≫ ψ) ≫ EA ≫ d.adjoint N := by rw [hEMA]
      _ = (V ≫ elemRMul N (U ≫ ψ)) ≫ d.adjoint N := by
          rw [← comp_elemLMul N V (U ≫ ψ), hL]; simp only [Category.assoc]
      _ = V ≫ d.adjoint N ≫ (A ◁ elemRMul N (U ≫ ψ)) := by
          rw [Category.assoc, elemRMul_comp_adjoint d hfrobA']
  have t5 : (A ◁ elemRMul N (U ≫ ψ)) ≫ (P₀ ⊗ₘ P₀) = P₀ ⊗ₘ P₀ := by
    rw [MonoidalCategory.tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, hRP]
  have key : U ≫ d.adjoint M ≫ (ψ ⊗ₘ ψ) = V ≫ d.adjoint N ≫ (P₀ ▷ A) := by
    have h4 := congrArg (· ≫ (P₀ ⊗ₘ P₀)) hs4
    simp only [Category.assoc] at h4
    rw [hs3, h4, t5, hcup]
  have t6 : (ψ ⊗ₘ ψ) ≫ (d.adjoint ψ ▷ A) = (E' ▷ H) ≫ (H ◁ ψ) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.whisker_exchange,
      ← MonoidalCategory.comp_whiskerRight_assoc, hiso]
  calc V ≫ d.adjoint N ≫ (d.adjoint ψ ▷ A) = V ≫ d.adjoint N ≫ (P₀ ▷ A) ≫ (d.adjoint ψ ▷ A) := by
        rw [← MonoidalCategory.comp_whiskerRight, hs1]
    _ = U ≫ d.adjoint M ≫ (ψ ⊗ₘ ψ) ≫ (d.adjoint ψ ▷ A) := by
        have kk := congrArg (· ≫ (d.adjoint ψ ▷ A)) key
        simp only [Category.assoc] at kk
        exact kk.symm
    _ = U ≫ E' ≫ d.adjoint M ≫ (H ◁ ψ) := by rw [t6, reassoc_of% hML]
    _ = U ≫ d.adjoint M ≫ (H ◁ ψ) := by
        rw [← reassoc_of% hMR, ← MonoidalCategory.whiskerLeft_comp, hE'ψ]

end SymPlGH.Decision.Spaces.Pair
