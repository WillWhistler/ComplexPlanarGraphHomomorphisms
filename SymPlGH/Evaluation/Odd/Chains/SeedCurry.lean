module

public import SymPlGH.Evaluation.Odd.Chains.SeedGauge

/-!
# The curry of the seed projection (Section 15)

Section 15: the S-host fixes the seed line of the corner, that is, `c` fixes `|w⟩⟨w|`. For a seed
`v : 1 → M` of the cut wire, the state of `E = M Mᵛ`
representing the rank-one map `|v⟩⟨v|` is `v ⊗ ⟨v|`, with the bra `⟨v| = (v^* ⊗ 1) u : 1 → Mᵛ`
bent by the unit `u` of `E` (`EndAlgebra.bra`, `EndAlgebra.seedState`). By the snake identity:

* `bra_ev`: contracting the bra with `M` by `d` is `v^*`;
* `stateAct_seedState`: the state acts on the wire as `v^* v` (the `sv_act` field of `SeedData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : SymPlGH.MonoidalDagger C}

namespace EndAlgebra

variable (A : EndAlgebra d) (w : 𝟙_ C ⟶ A.M)

/-- **The bra of a state of the wire**: `(w^* ⊗ 1) u : 1 → Mᵛ`. -/
def bra : 𝟙_ C ⟶ A.Md := A.unit ≫ (d.adjoint w ▷ A.Md) ≫ (λ_ A.Md).hom

/-- **The state of `E` of the rank-one map** `|w⟩⟨w|`: `w ⊗ ⟨w|`. -/
def seedState : 𝟙_ C ⟶ A.M ⊗ A.Md := w ≫ (ρ_ A.M).inv ≫ (A.M ◁ A.bra w)

variable {A}

/-- **The bra contracted with the wire is the adjoint of the state.** -/
theorem bra_ev (hs : A.Snake) : (λ_ A.M).inv ≫ (A.bra w ▷ A.M) ≫ A.ev = d.adjoint w := by
  have h : A.Snake := hs
  unfold Snake at h
  calc (λ_ A.M).inv ≫ (A.bra w ▷ A.M) ≫ A.ev
      = (λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ (d.adjoint w ▷ (A.Md ⊗ A.M)) ≫
          (𝟙_ C ◁ A.ev) ≫ (ρ_ (𝟙_ C)).hom := by
        unfold bra; monoidal
    _ = (λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ ((A.M ◁ A.ev) ≫
          (d.adjoint w ▷ 𝟙_ C)) ≫ (ρ_ (𝟙_ C)).hom := by
        rw [MonoidalCategory.whisker_exchange]; simp only [Category.assoc]
    _ = ((λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) ≫
          (ρ_ A.M).hom) ≫ d.adjoint w := by
        rw [Category.assoc, MonoidalCategory.rightUnitor_naturality]; simp only [Category.assoc]
    _ = d.adjoint w := by rw [h, Category.id_comp]

/-- **The seed state acts on the wire as `w^* w`.** -/
theorem stateAct_seedState (hs : A.Snake) : A.stateAct (A.seedState w) = d.adjoint w ≫ w := by
  calc A.stateAct (A.seedState w)
      = (λ_ A.M).inv ≫ (w ▷ A.M) ≫ (A.M ◁ ((λ_ A.M).inv ≫ (A.bra w ▷ A.M) ≫ A.ev)) ≫
          (ρ_ A.M).hom := by
        unfold stateAct seedState wireAct; monoidal
    _ = (λ_ A.M).inv ≫ ((w ▷ A.M) ≫ (A.M ◁ d.adjoint w)) ≫ (ρ_ A.M).hom := by
        rw [bra_ev w hs]; simp only [Category.assoc]
    _ = d.adjoint w ≫ w := by
        rw [← MonoidalCategory.whisker_exchange, Category.assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
        monoidal

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
