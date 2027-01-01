module

public import SymPlGH.Evaluation.Odd.Chains.MoritaWire
public import SymPlGH.Evaluation.Odd.Chains.CutWireAction

/-!
# The seed through the splitting of the wire (in the proof of Lemma 15.16)

The proof of Lemma 15.16 (the map `f : N → W`, `n ↦ n v`, is an `N`-bimodule map with `n v = v n`, by opening
the two coordinate actions on the old-natural seed). With the splitting
`act^*` of `W = Np ⊗_A M` (`MoritaWire`), a seed `v` central for the two actions of `N` reads as
`Σ c₁ ⊗ (ι^* v) c₂` over the coproduct of the unit, with the right action of `N` cut to `M`
(`MoritaWire.seed_act`): the field `seed_rel` of the chain squares.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace MoritaWire

variable {N : FrobeniusAlgebra d} {W M : C} {lam : N.obj ⊗ W ⟶ W} {ι : M ⟶ W} {p : 𝟙_ C ⟶ 𝟙_ C}

/-- **The seed through the splitting** (in the proof of Lemma 15.16): when the seed `v` of `W` is central for
the two actions of `N` (`n v = v n`), `v act^* = Σ c₁ ⊗ (ι^* v) c₂` over the coproduct of the unit,
with the right action of `N` cut to `M`. -/
theorem seed_act (rW : W ⊗ N.obj ⟶ W) (ld : LeftDagger N lam) (iso : ι ≫ d.adjoint ι = 𝟙 M)
    (range : d.adjoint ι ≫ ι = unitLeft p W) (v : 𝟙_ C ⟶ W)
    (hcent : (ρ_ N.obj).inv ≫ (N.obj ◁ v) ≫ lam = (λ_ N.obj).inv ≫ (v ▷ N.obj) ≫ rW) :
    v ≫ d.adjoint (act N lam ι) = (N.unit ≫ d.adjoint N.mul) ≫
      (N.obj ◁ ((λ_ N.obj).inv ≫ ((v ≫ d.adjoint ι) ▷ N.obj) ≫ cutAct (d := d) ι rW)) := by
  unfold LeftDagger at ld
  have hcent' : (N.obj ◁ v) ≫ lam = (ρ_ N.obj).hom ≫ (λ_ N.obj).inv ≫ (v ▷ N.obj) ≫ rW := by
    rw [← hcent]; simp
  have hproj : (unitLeft p W ▷ N.obj) ≫ rW ≫ d.adjoint ι = rW ≫ d.adjoint ι := by
    rw [← Category.assoc, unitLeft_comm_right, Category.assoc, ← range, Category.assoc, iso,
      Category.comp_id]
  have rhs : (λ_ N.obj).inv ≫ ((v ≫ d.adjoint ι) ▷ N.obj) ≫ cutAct (d := d) ι rW =
      (λ_ N.obj).inv ≫ (v ▷ N.obj) ≫ rW ≫ d.adjoint ι := by
    unfold cutAct
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc (d.adjoint ι) ι, range, hproj]
  rw [rhs]
  unfold act
  rw [d.adjoint_comp, d.adjoint_whiskerLeft, ld]
  calc v ≫ ((λ_ W).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ W) ≫ (α_ N.obj N.obj W).hom ≫
        (N.obj ◁ lam)) ≫ (N.obj ◁ d.adjoint ι)
      = (N.unit ≫ d.adjoint N.mul) ≫ (ρ_ (N.obj ⊗ N.obj)).inv ≫ (α_ N.obj N.obj (𝟙_ C)).hom ≫
          (N.obj ◁ ((N.obj ◁ v) ≫ lam)) ≫ (N.obj ◁ d.adjoint ι) := by
        simp only [Category.assoc]
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc]
        monoidal
    _ = _ := by rw [hcent']; monoidal


end MoritaWire

end SymPlGH.Evaluation.Odd.Chains
