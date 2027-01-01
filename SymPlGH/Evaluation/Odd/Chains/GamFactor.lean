module

public import SymPlGH.Evaluation.Odd.Chains.MoritaWire

/-!
# The compressed left action factors through the corner (Theorem 15.11 and Lemma 15.16)

See Theorem 15.11 and Lemma 15.16, (e) (`W = Np ⊗_A M`).

In a monoidal dagger category, let `N` act on `W` by `λ`, let `ι : M → W` be an isometry onto the range
of the left action of `p`, let `J : calA → N` be a map such that `J^* J` followed by the left action of
`p` on `N` is the two-sided action `n ↦ p n p` (the projection of `N` onto `calA` cut by `p`), and let
`k : E → calA` be an isometry onto the range of `p` on `calA`. Then the compressed left action
`Γ(n ⊗ m) = p n m` of `N` on `M` factors through the corner:
`Γ = ((k J)^* ▷ M) ≫ (k ▷ M) ≫ (calA ◁ ι) ≫ λ_A ≫ ι^*` with `λ_A = (J ▷ W) ≫ λ` (`gam_factor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace MoritaWire

/-- **Theorem 15.11: the compressed left action factors through `pNp = p calA`.** -/
theorem gam_factor (N : FrobeniusAlgebra d) {W M A E : C} (lam : N.obj ⊗ W ⟶ W) (ι : M ⟶ W)
    (p : 𝟙_ C ⟶ 𝟙_ C) (J : A ⟶ N.obj) (k : E ⟶ A) (lamA : A ⊗ W ⟶ W)
    (hlam : (J ▷ W) ≫ lam = lamA) (krange : d.adjoint k ≫ k = unitLeft p A)
    (iso : ι ≫ d.adjoint ι = 𝟙 M) (range : d.adjoint ι ≫ ι = unitLeft p W)
    (hP : d.adjoint J ≫ J ≫ unitLeft p N.obj = unitLeft p N.obj ≫ unitRight p N.obj) :
    gam N lam ι = (d.adjoint (k ≫ J) ▷ M) ≫ (k ▷ M) ≫ (A ◁ ι) ≫ lamA ≫ d.adjoint ι := by
  have hιp : ι ≫ unitLeft p W = ι := by
    rw [← range, ← Category.assoc, iso, Category.id_comp]
  have hpM : unitLeft p M = 𝟙 M := by
    have e := unitLeft_natural p ι
    rw [hιp] at e
    calc unitLeft p M = unitLeft p M ≫ ι ≫ d.adjoint ι := by rw [iso, Category.comp_id]
      _ = ι ≫ d.adjoint ι := by rw [← Category.assoc, e]
      _ = 𝟙 M := iso
  have hmid : d.adjoint (k ≫ J) ≫ k ≫ J = unitLeft p N.obj ≫ unitRight p N.obj := by
    rw [d.adjoint_comp, Category.assoc, ← Category.assoc (d.adjoint k), krange, unitLeft_natural, hP]
  have e1 : (N.obj ◁ ι) ≫ (N.obj ◁ unitLeft p W) = N.obj ◁ ι := by
    rw [← MonoidalCategory.whiskerLeft_comp, hιp]
  calc gam N lam ι
      = (unitLeft p N.obj ▷ M) ≫ (N.obj ◁ ι) ≫ lam ≫ d.adjoint ι := by
        rw [← unitLeft_tensor, unitLeft_natural, hpM, Category.comp_id]
        unfold gam act
        simp only [Category.assoc]
    _ = (N.obj ◁ ι) ≫ ((unitLeft p N.obj ≫ unitRight p N.obj) ▷ W) ≫ lam ≫ d.adjoint ι := by
        rw [MonoidalCategory.comp_whiskerRight, unitRight_whisker, Category.assoc,
          whisker_exchange_assoc, reassoc_of% e1]
    _ = _ := by
        rw [← hmid, ← hlam]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]

end MoritaWire

end SymPlGH.Evaluation.Odd.Chains
