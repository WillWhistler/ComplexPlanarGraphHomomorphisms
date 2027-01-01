module

public import SymPlGH.Paper.OddMomentWholeCut
public import SymPlGH.Paper.OddMomentBalancedCups
public import SymPlGH.Decision.Spaces.Pair.FrobeniusDual

/-!
# Lemma 43.6: the duals of the wires `Z`, summed over the central components

Section 43, step *Balanced cups*: cups of a wire are balanced if they are the sums of balanced cups of its parts.
The balanced pairs of the corners (`Sph.SphericalAt` for the functional of the scalars) stay balanced in the ranges
of the identities (`sphericalAt_inclPair`) and when flattened into the symmetric ranges of the sum
(`sphericalAt_flatSPair`), and their orthogonal sums are balanced (`Sph.sphericalAt_directSum`). Two orthogonal sums
with the same summands carry the summed cups into each other by the map given summand by summand
(`directSum_s_bdMap`, `directSum_r_bdMap`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-! ### Summed cups along maps given summand by summand -/

section Block

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dd : MonoidalDagger K}
variable {n : ℕ} {X Y Xb : K} {A : Fin n → K}

/-- **The summed cup `s` along the map between two sums with the same summands.** -/
theorem directSum_s_bdMap (P : ∀ j, ConjugatePair dd (A j)) (D₁ : OrthDecomp dd X n A) (D₂ : OrthDecomp dd Y n A)
    (D' : OrthDecomp dd Xb n (fun j => (P j).dual)) :
    (ConjugatePair.directSum P D₁ D').s ≫ (bdMap D₁ D₂ (fun j => 𝟙 (A j)) ⊗ₘ 𝟙 Xb) =
      (ConjugatePair.directSum P D₂ D').s := by
  change ConjugatePair.sumS P D₁ D' ≫ _ = ConjugatePair.sumS P D₂ D'
  simp only [ConjugatePair.sumS, Preadditive.sum_comp, Category.assoc, tensorHom_comp_tensorHom, ι_bdMap,
    Category.id_comp, Category.comp_id]

/-- **The summed cup `r` along the map between two sums with the same summands.** -/
theorem directSum_r_bdMap (P : ∀ j, ConjugatePair dd (A j)) (D₁ : OrthDecomp dd X n A) (D₂ : OrthDecomp dd Y n A)
    (D' : OrthDecomp dd Xb n (fun j => (P j).dual)) :
    (ConjugatePair.directSum P D₁ D').r ≫ (𝟙 Xb ⊗ₘ bdMap D₁ D₂ (fun j => 𝟙 (A j))) =
      (ConjugatePair.directSum P D₂ D').r := by
  change ConjugatePair.sumR P D₁ D' ≫ _ = ConjugatePair.sumR P D₂ D'
  simp only [ConjugatePair.sumR, Preadditive.sum_comp, Category.assoc, tensorHom_comp_tensorHom, ι_bdMap,
    Category.id_comp, Category.comp_id]

/-- **Balanced cups in the ranges of the identities**: a pair balanced for a functional of the scalars stays balanced
for the functional of the range of the unit. -/
theorem sphericalAt_inclPair (τ : dd.toComplexDagger.RowState (𝟙_ K)) {Z : K} (P : ConjugatePair dd Z)
    (hP : Sph.SphericalAt τ P) :
    Sph.SphericalAt (d := DaggerKaroubi.monoidalDagger dd) (rangeRowState (𝟙_ (TargetRanges dd)) τ)
      (inclPair P) := fun W => by
  have hl : (Sph.lfun (inclPair P) W).hom.f = Sph.lfun P W.hom.f := by
    change P.s ≫ (W.hom.f ⊗ₘ 𝟙 P.dual) ≫ dd.adjoint P.s = _
    rw [tensorHom_id]; rfl
  have hr : (Sph.rfun (inclPair P) W).hom.f = Sph.rfun P W.hom.f := by
    change P.r ≫ (𝟙 P.dual ⊗ₘ W.hom.f) ≫ dd.adjoint P.r = _
    rw [id_tensorHom]; rfl
  change τ.functional (Sph.lfun (inclPair P) W).hom.f = τ.functional (Sph.rfun (inclPair P) W).hom.f
  rw [hl, hr]
  exact hP _

end Block

/-! ### Balanced cups of a corner, flattened -/

section Flat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

attribute [local instance] Corner.monoidal

variable {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]

local notation "dS" => DaggerKaroubi.monoidalDagger (symDagger d (oSum o))

local notation "dC" κ => DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))

/-- A scalar of the corner of `o_κ` is cut down by `o_κ` on both sides. -/
theorem corner_scalar_sandwich (κ : ι) (f : 𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o κ))) ⟶
    𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o κ)))) :
    d.adjoint (o κ) ≫ f.hom.f.hom.hom.f ≫ d.adjoint (d.adjoint (o κ)) = f.hom.f.hom.hom.f := by
  rw [d.adjoint_adjoint, (Fact.out : UnitProj d (o κ)).sa]
  have h1 : o κ ≫ f.hom.f.hom.hom.f = f.hom.f.hom.hom.f := Karoubi.p_comp f.hom.f.hom.hom
  have h2 : f.hom.f.hom.hom.f ≫ o κ = f.hom.f.hom.hom.f := Karoubi.comp_p f.hom.f.hom.hom
  rw [h2, h1]

/-- **A balanced pair of a corner, flattened into the symmetric ranges of the sum, is balanced** for the functional
of the scalars of the sum. -/
theorem sphericalAt_flatSPair (rows : ∀ A : C, d.toComplexDagger.RowState A) (hsep : CornerSep o) (κ : ι)
    {X : TargetRanges (Corner.dagger (d := d) (o := o κ))} (P : ConjugatePair (dC κ) X)
    (hP : Sph.SphericalAt
      (rangeRowState (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o κ))))
        (Corner.rowState rows (𝟙_ (Corner d (o κ))))) P) :
    Sph.SphericalAt
      (rangeRowState (𝟙_ (TargetRanges (symDagger d (oSum o)))) (symRowState rows (𝟙_ (SymRanges d (oSum o)))))
      (flatSPair hsep κ P) := fun W => by
  let W₁ : X ⟶ X := unflat (o κ) (symRetagM (symRange_retag hsep κ) W)
  have e1 : (flatSPair hsep κ P).s.hom.f.hom.hom.f = d.adjoint (o κ) ≫ P.s.hom.f.hom.hom.f := rfl
  have e1r : (flatSPair hsep κ P).r.hom.f.hom.hom.f = d.adjoint (o κ) ≫ P.r.hom.f.hom.hom.f := rfl
  have e2 : ∀ {A B : TargetRanges (symDagger d (oSum o))} (g : A ⟶ B),
      ((dS).adjoint g).hom.f.hom.hom.f = d.adjoint g.hom.f.hom.hom.f := fun _ => rfl
  have e3 : (W ▷ (flatSPair hsep κ P).dual).hom.f.hom.hom.f = (W₁ ▷ P.dual).hom.f.hom.hom.f := rfl
  have e3r : ((flatSPair hsep κ P).dual ◁ W).hom.f.hom.hom.f = (P.dual ◁ W₁).hom.f.hom.hom.f := rfl
  have e4 : ∀ {A B E : TargetRanges (symDagger d (oSum o))} (g : A ⟶ B) (h : B ⟶ E),
      (g ≫ h).hom.f.hom.hom.f = g.hom.f.hom.hom.f ≫ h.hom.f.hom.hom.f := fun _ _ => rfl
  have e5 : ∀ {A B E : TargetRanges (Corner.dagger (d := d) (o := o κ))} (g : A ⟶ B) (h : B ⟶ E),
      (g ≫ h).hom.f.hom.hom.f = g.hom.f.hom.hom.f ≫ h.hom.f.hom.hom.f := fun _ _ => rfl
  have e6 : ∀ {A B : TargetRanges (Corner.dagger (d := d) (o := o κ))} (g : A ⟶ B),
      ((dC κ).adjoint g).hom.f.hom.hom.f = d.adjoint g.hom.f.hom.hom.f := fun _ => rfl
  have hl : (Sph.lfun (flatSPair hsep κ P) W).hom.f.hom.hom.f =
      d.adjoint (o κ) ≫ (Sph.lfun P W₁).hom.f.hom.hom.f ≫ d.adjoint (d.adjoint (o κ)) := by
    simp only [Sph.lfun, e4, e2, e1, e3, e5, e6, d.adjoint_comp, Category.assoc]
    rfl
  have hr : (Sph.rfun (flatSPair hsep κ P) W).hom.f.hom.hom.f =
      d.adjoint (o κ) ≫ (Sph.rfun P W₁).hom.f.hom.hom.f ≫ d.adjoint (d.adjoint (o κ)) := by
    simp only [Sph.rfun, e4, e2, e1r, e3r, e5, e6, d.adjoint_comp, Category.assoc]
    rfl
  have key := hP W₁
  change (rows (𝟙_ C)).functional (Sph.lfun (flatSPair hsep κ P) W).hom.f.hom.hom.f =
    (rows (𝟙_ C)).functional (Sph.rfun (flatSPair hsep κ P) W).hom.f.hom.hom.f
  change (rows (𝟙_ C)).functional (Sph.lfun P W₁).hom.f.hom.hom.f =
    (rows (𝟙_ C)).functional (Sph.rfun P W₁).hom.f.hom.hom.f at key
  rw [hl, hr, corner_scalar_sandwich, corner_scalar_sandwich]
  exact key

end Flat

end SymPlGH.Paper.OddMoment
