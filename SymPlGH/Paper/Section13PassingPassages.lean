module

public import SymPlGH.Paper.Section13PassingRealization

/-!
# Passages of a scalar calculus through a calculus

The definition before Lemma 13.33. The small calculus, the words of a range alphabet `A` realized
by a monoidal functor `Φ` into a monoidal category `C` (the large calculus, which need not be
symmetric), *passes* the large calculus when every word `U` and every object `X` of `C` have a
passage `P_{U X} : Φ U ⊗ X ≅ X ⊗ Φ U` (`Passes`) that

* passes a string one wire after the other, in either argument (`string_small`, `string_large`);
* commutes with the maps of the small calculus and of the large one (`natural_small`,
  `natural_large`);
* is the symmetry of the small calculus at a word (`symmetry`).

The passage of the empty string through a wire is then the identity (`Passes.unit_central`): by the
first property it is invertible and equal to its square. The passages make the realization a
braided functor into the centre of `C` (`Passes.toCenter`), and with unitary passages, a realization
commuting with the adjoint and unitary tensor comparisons they form a realization that passes `C`
(`PassingRealization.ofPassages`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.OneSided

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

universe u v

/-! ## A unit with an idempotent passage passes trivially -/

section Unit

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]

omit [MonoidalCategory E] in
theorem whiskerRight_cancel_aux {P Q Z : E} [MonoidalCategory E] (e : 𝟙_ E ≅ Z) {f g : P ⟶ Q}
    (h : f ▷ Z = g ▷ Z) : f = g := by
  have h1 : f ▷ 𝟙_ E = g ▷ 𝟙_ E := by
    have hf : f ▷ 𝟙_ E = (P ◁ e.hom) ≫ (f ▷ Z) ≫ (Q ◁ e.inv) := by
      rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
    have hg : g ▷ 𝟙_ E = (P ◁ e.hom) ≫ (g ▷ Z) ≫ (Q ◁ e.inv) := by
      rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [hf, hg, h]
  have := congrArg (fun k => (ρ_ P).inv ≫ k ≫ (ρ_ Q).hom) h1
  simpa only [rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id,
    whiskerRight_id, Category.assoc, Iso.inv_hom_id_assoc] using this

/-- **A unit with an idempotent passage passes trivially.** Let a central object `Z` have a central
isomorphism `m : Z ⊗ Z ≅ Z`, and let `e : 𝟙 ≅ Z` be an isomorphism with `(e ▷ Z) ≫ m = λ_Z`. Then
`e` is central: the passage of `Z` is the trivial passage of the unit, carried by `e`. -/
theorem unit_central_of_idempotent (Z : Center E) (m : Z ⊗ Z ≅ Z) (e : 𝟙_ E ≅ Z.1)
    (he : (e.hom ▷ Z.1) ≫ m.hom.f = (λ_ Z.1).hom) (X : E) :
    (e.hom ▷ X) ≫ (Z.2.β X).hom = ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (X ◁ e.hom) := by
  let g : 𝟙_ (Center E) ⊗ Z ⟶ Z ⊗ Z := (λ_ Z).hom ≫ m.inv
  have hg : g.f = e.hom ▷ Z.1 := by
    change (λ_ Z.1).hom ≫ m.inv.f = _
    rw [← he, Category.assoc, ← Center.comp_f, m.hom_inv_id, Center.id_f]
    erw [Category.comp_id]
  have c := g.comm X
  rw [hg, Center.tensor_β, Center.tensor_β] at c
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, Center.tensorUnit_β,
    Category.assoc] at c
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← associator_naturality_middle] at c
  apply whiskerRight_cancel_aux e (Z := Z.1)
  apply (cancel_mono (α_ X Z.1 Z.1).hom).mp
  apply (cancel_epi ((α_ (𝟙_ E) Z.1 X).hom ≫ (𝟙_ E ◁ (Z.2.β X).hom) ≫ (α_ (𝟙_ E) X Z.1).inv)).mp
  simp only [comp_whiskerRight, Category.assoc] at c ⊢
  exact c

end Unit

/-! ## Passages -/

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable (A) in
/-- **The small calculus passes the large one.** The words of `A`, realized in `C` by the monoidal
functor `Φ`, have a passage `P U X : Φ U ⊗ X ≅ X ⊗ Φ U` through every object `X` of `C`, which
passes a string one wire after the other in either argument, commutes with the maps of the small
calculus and with those of the large one, and is the symmetry of the small calculus at a word. Two
objects of `C` need have no passage through each other, and an object of `C` none through a word. -/
structure Passes (Φ : Obj A.F ⥤ C) [Φ.Monoidal] where
  /-- The passage of a word through an object of the large calculus. -/
  P : ∀ (U : Obj A.F) (X : C), Φ.obj U ⊗ X ≅ X ⊗ Φ.obj U
  /-- The passage of a string of two words is the passage of the second followed by that of the first. -/
  string_small : ∀ (U U' : Obj A.F) (X : C), (μ Φ U U' ▷ X) ≫ (P (U ⊗ U') X).hom =
    ((α_ _ _ _).hom ≫ (Φ.obj U ◁ (P U' X).hom) ≫ (α_ _ _ _).inv ≫ ((P U X).hom ▷ Φ.obj U') ≫
      (α_ _ _ _).hom) ≫ (X ◁ μ Φ U U')
  /-- The passage through a string of two objects is the passage through the first followed by that
  through the second. -/
  string_large : ∀ (U : Obj A.F) (X X' : C), (P U (X ⊗ X')).hom =
    (α_ _ _ _).inv ≫ ((P U X).hom ▷ X') ≫ (α_ _ _ _).hom ≫ (X ◁ (P U X').hom) ≫ (α_ _ _ _).inv
  /-- The passages commute with the maps of the small calculus. -/
  natural_small : ∀ {U U' : Obj A.F} (a : U ⟶ U') (X : C),
    (Φ.map a ▷ X) ≫ (P U' X).hom = (P U X).hom ≫ (X ◁ Φ.map a)
  /-- The passages commute with the maps of the large calculus. -/
  natural_large : ∀ (U : Obj A.F) {X X' : C} (t : X ⟶ X'),
    (Φ.obj U ◁ t) ≫ (P U X').hom = (P U X).hom ≫ (t ▷ Φ.obj U)
  /-- At a word the passage is the symmetry of the small calculus. -/
  symmetry : ∀ U W : Obj A.F, (P U (Φ.obj W)).hom ≫ μ Φ W U = μ Φ U W ≫ Φ.map (β_ U W).hom

namespace Passes

variable {Φ : Obj A.F ⥤ C} [Φ.Monoidal] (T : Passes A Φ)

/-- The passages of a word, as a half-braiding. -/
def halfBraiding (U : Obj A.F) : HalfBraiding (Φ.obj U) where
  β := T.P U
  monoidal := T.string_large U
  naturality := fun t => T.natural_large U t

/-- The words with their passages, as central objects. -/
def toCenter : Obj A.F ⥤ Center C where
  obj U := ⟨Φ.obj U, T.halfBraiding U⟩
  map a := ⟨Φ.map a, T.natural_small a⟩
  map_id U := Center.ext _ _ (Φ.map_id U)
  map_comp a b := Center.ext _ _ (Φ.map_comp a b)

/-- The tensor comparison of two words is central. -/
def tensorIso (U U' : Obj A.F) : T.toCenter.obj U ⊗ T.toCenter.obj U' ≅ T.toCenter.obj (U ⊗ U') :=
  centralIso ⟨μ Φ U U', T.string_small U U'⟩ (δ Φ U U') (Functor.Monoidal.μ_δ _ _ _)
    (Functor.Monoidal.δ_μ _ _ _)

/-- **The passage of the empty string is the identity**: the unit comparison is central. -/
theorem unit_central (X : C) :
    (ε Φ ▷ X) ≫ (T.P (𝟙_ (Obj A.F)) X).hom = ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (X ◁ ε Φ) :=
  unit_central_of_idempotent (T.toCenter.obj (𝟙_ (Obj A.F)))
    (T.tensorIso (𝟙_ _) (𝟙_ _) ≪≫ T.toCenter.mapIso (λ_ (𝟙_ (Obj A.F))))
    (Functor.Monoidal.εIso Φ) (Functor.LaxMonoidal.left_unitality Φ (𝟙_ (Obj A.F))).symm X

/-- The unit comparison, as a central isomorphism. -/
def unitIso : 𝟙_ (Center C) ≅ T.toCenter.obj (𝟙_ (Obj A.F)) :=
  centralIso ⟨ε Φ, T.unit_central⟩ (η Φ) (Functor.Monoidal.ε_η _) (Functor.Monoidal.η_ε _)

/-- The passages make the realization monoidal into the centre. -/
def coreMonoidal : T.toCenter.CoreMonoidal where
  εIso := T.unitIso
  μIso := T.tensorIso
  μIso_hom_natural_left f X' := Center.ext _ _ (Functor.LaxMonoidal.μ_natural_left Φ f X')
  μIso_hom_natural_right X' f := Center.ext _ _ (Functor.LaxMonoidal.μ_natural_right Φ X' f)
  associativity X Y Z := Center.ext _ _ (Functor.LaxMonoidal.associativity Φ X Y Z)
  left_unitality X := Center.ext _ _ (Functor.LaxMonoidal.left_unitality Φ X)
  right_unitality X := Center.ext _ _ (Functor.LaxMonoidal.right_unitality Φ X)

instance toCenterMonoidal : T.toCenter.Monoidal := T.coreMonoidal.toMonoidal

instance toCenterBraided : T.toCenter.Braided where
  braided U W := Center.ext _ _ (T.symmetry U W).symm

end Passes

variable {d : MonoidalDagger C}

/-- **A realization that passes a calculus, from its passages**: a linear monoidal realization `Φ`
of the words commuting with the adjoint, with unitary tensor comparisons, and unitary passages
through the objects of `C`. -/
def PassingRealization.ofPassages (Φ : Obj A.F ⥤ C) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
    (T : Passes A Φ)
    (adjoint : ∀ {X Y : Obj A.F} (f : X ⟶ Y),
      Φ.map ((Obj.monoidalDagger A.F).adjoint f) = d.adjoint (Φ.map f))
    (δ_unitary : ∀ X Y : Obj A.F, d.adjoint (δ Φ X Y) = μ Φ X Y)
    (ε_unitary : d.adjoint (ε Φ) = η Φ)
    (passage_unitary : ∀ (U : Obj A.F) (X : C), d.adjoint (T.P U X).hom = (T.P U X).inv) :
    PassingRealization A d where
  Ψ := T.toCenter
  additive := inferInstanceAs Φ.Additive
  linear := inferInstanceAs (Φ.Linear ℂ)
  adjoint f := adjoint f
  δ_unitary X Y := δ_unitary X Y
  ε_unitary := ε_unitary
  passage_unitary U X := passage_unitary U X

end SymPlGH.Paper.OneSided
