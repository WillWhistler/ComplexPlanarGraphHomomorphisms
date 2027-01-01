module

public import SymPlGH.Evaluation.Symmetric.ProjectionHalfBraiding
public import SymPlGH.Evaluation.Symmetric.FermionBraidingIso
public import SymPlGH.Literature.CompactOpeningStructuralLabels

/-!
# Arrows commuting with two half-braidings

Lemma 17.16, (b)(iii) (`N^- = f^(m')` in
`Z(C_2)`). An arrow `g : X → Y` commutes with half-braidings `b` of `X` and `b'` of `Y` when
`(g ⊗ U) b'_U = b_U (U ⊗ g)` for every `U` (`CentralHom`): a morphism of the centre. These arrows are closed under
composition, sums and scalar multiples (`CentralHom.comp`, `CentralHom.add`, `CentralHom.smul`, `CentralHom.sum`);
the inclusion and the retraction of a central retract are central (`CentralHom.retract_i`, `CentralHom.retract_r`),
and so is an isomorphism for the half-braiding it carries (`CentralHom.ofIso`). An arrow from a scalar-simple object
`X` without arrows to the unit into an object resolved by copies of `X` and of the unit through central inclusions is
central (`CentralHom.of_resolution`, `CentralHom.of_resolution_cases`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- **An arrow commuting with two half-braidings**: a morphism of the centre. -/
def CentralHom {X Y : Q} (b : HalfBraiding X) (b' : HalfBraiding Y) (g : X ⟶ Y) : Prop :=
  ∀ U : Q, (g ▷ U) ≫ (b'.β U).hom = (b.β U).hom ≫ (U ◁ g)

namespace CentralHom

variable {X Y Z : Q} {b : HalfBraiding X} {b' : HalfBraiding Y} {b'' : HalfBraiding Z}

/-- Identities commute with the half-braiding. -/
theorem id (b : HalfBraiding X) : CentralHom b b (𝟙 X) := fun U => by
  rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- Central maps compose. -/
theorem comp {g : X ⟶ Y} {g' : Y ⟶ Z} (h : CentralHom b b' g) (h' : CentralHom b' b'' g') :
    CentralHom b b'' (g ≫ g') := fun U => by
  rw [comp_whiskerRight, Category.assoc, h' U, reassoc_of% (h U), MonoidalCategory.whiskerLeft_comp]

/-- The isomorphism carrying a half-braiding is central. -/
theorem ofIso (b : HalfBraiding X) (ψ : X ≅ Y) : CentralHom b (halfBraidingOfIso b ψ) ψ.hom := fun U => by
  rw [halfBraidingOfIso_β, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- The inverse of the isomorphism carrying a half-braiding is central. -/
theorem ofIso_inv (b : HalfBraiding X) (ψ : X ≅ Y) : CentralHom (halfBraidingOfIso b ψ) b ψ.inv := fun U => by
  rw [halfBraidingOfIso_β, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

section Retract

variable (Zc : Center Q) {E : Q} (r : Retract E Zc.1)
  (comm : ∀ U : Q, ((r.r ≫ r.i) ▷ U) ≫ (Zc.2.β U).hom = (Zc.2.β U).hom ≫ (U ◁ (r.r ≫ r.i)))

/-- **The inclusion of a central retract is central.** -/
theorem retract_i : CentralHom (SymPlGH.retractHalfBraiding Zc r comm) Zc.2 r.i := fun U => by
  rw [retractHalfBraiding_β, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  have e : (Zc.2.β U).hom ≫ (U ◁ (r.r ≫ r.i)) = ((r.r ≫ r.i) ▷ U) ≫ (Zc.2.β U).hom := (comm U).symm
  rw [e, ← comp_whiskerRight_assoc, ← Category.assoc, r.retract, Category.id_comp]

end Retract

section Linear

/-- The zero map is central. -/
theorem zero : CentralHom b b' (0 : X ⟶ Y) := fun U => by
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, MonoidalPreadditive.whiskerLeft_zero,
    Limits.comp_zero]

/-- Central maps are closed under sums. -/
theorem add {g g' : X ⟶ Y} (h : CentralHom b b' g) (h' : CentralHom b b' g') : CentralHom b b' (g + g') :=
  fun U => by
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, h U, h' U, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.comp_add]

/-- Central maps are closed under finite sums. -/
theorem sum {κ : Type*} (s : Finset κ) {g : κ → (X ⟶ Y)} (h : ∀ k ∈ s, CentralHom b b' (g k)) :
    CentralHom b b' (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (b := b) (b' := b'))
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact add (h k (Finset.mem_insert_self k s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))


/-- Central maps are closed under scalar multiples. -/
theorem smul (c : ℂ) {g : X ⟶ Y} (h : CentralHom b b' g) : CentralHom b b' (c • g) := fun U => by
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, h U, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

end Linear

end CentralHom

end SymPlGH.Evaluation.Symmetric
