module

public import SymPlGH.Literature.CompactOpeningDagger

/-!
# Polar decomposition for the dagger fibre realization

The positive factor of an isomorphism is taken on its codomain. The
intertwining law for positive square roots applies to rectangular arrows.
-/

@[expose] public section

namespace SymPlGH.NeutralReconstruction

open CategoryTheory MonoidalCategory CategoryTheory.IsIso

universe u v uC vC

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]

/-- A positive arrow is an adjoint square in its endomorphism algebra. -/
def Positive (d : ComplexDagger D) {X : D} (a : X ⟶ X) : Prop :=
  ∃ b : X ⟶ X, a = d.adjoint b ≫ b

namespace Positive

variable {d : ComplexDagger D} {X Y : D} {a : X ⟶ X}

/-- A positive endomorphism is self-adjoint. -/
theorem selfAdjoint (ha : Positive d a) : d.adjoint a = a := by
  obtain ⟨b, rfl⟩ := ha
  rw [d.adjoint_comp, d.adjoint_adjoint]

/-- Identities are positive. -/
theorem id (d : ComplexDagger D) (X : D) : Positive d (𝟙 X) :=
  ⟨𝟙 X, by rw [d.adjoint_id, Category.id_comp]⟩

end Positive

/-- Positive functional calculus at exponent one half, including rectangular intertwining. -/
structure SquareRootCalculus (d : ComplexDagger D) where
  gram : ∀ {X Y : D} (f : X ⟶ Y), Positive d (d.adjoint f ≫ f)
  root : ∀ {X : D} {a : X ⟶ X}, Positive d a → (X ⟶ X)
  positive : ∀ {X : D} {a : X ⟶ X} (ha : Positive d a), Positive d (root ha)
  square : ∀ {X : D} {a : X ⟶ X} (ha : Positive d a), root ha ≫ root ha = a
  unique : ∀ {X : D} {a b : X ⟶ X} (ha : Positive d a),
    Positive d b → b ≫ b = a → root ha = b
  intertwine : ∀ {X Y : D} {a : X ⟶ X} {b : Y ⟶ Y}
    (ha : Positive d a) (hb : Positive d b) (f : X ⟶ Y),
    a ≫ f = f ≫ b → root ha ≫ f = f ≫ root hb

/-- Conjugating a positive endomorphism by `f` gives a positive endomorphism. -/
theorem SquareRootCalculus.conjugate {d : ComplexDagger D} (r : SquareRootCalculus d)
    {X Y : D} {a : X ⟶ X} (ha : Positive d a) (f : X ⟶ Y) :
    Positive d (d.adjoint f ≫ a ≫ f) := by
  obtain ⟨b, rfl⟩ := ha
  simpa only [d.adjoint_comp, Category.assoc] using r.gram (b ≫ f)

/-- Unitary isomorphisms for an explicitly chosen adjoint. -/
def IsUnitary (d : ComplexDagger D) {X Y : D} (i : X ≅ Y) : Prop :=
  d.adjoint i.hom = i.inv

namespace IsUnitary

variable {d : ComplexDagger D} {X Y Z : D} {i : X ≅ Y} {j : Y ≅ Z}

/-- The composite of unitary isomorphisms is unitary. -/
theorem trans (hi : IsUnitary d i) (hj : IsUnitary d j) : IsUnitary d (i ≪≫ j) := by
  change d.adjoint (i.hom ≫ j.hom) = j.inv ≫ i.inv
  rw [d.adjoint_comp, hi, hj]

/-- The inverse of a unitary isomorphism is unitary. -/
theorem symm (hi : IsUnitary d i) : IsUnitary d i.symm := by
  change d.adjoint i.inv = i.hom
  rw [← hi, d.adjoint_adjoint]

/-- Left whiskering a unitary isomorphism gives a unitary isomorphism. -/
theorem whiskerLeft [MonoidalCategory D] (m : MonoidalDagger D) (X' : D)
    (hi : IsUnitary m.toComplexDagger i) : IsUnitary m.toComplexDagger (whiskerLeftIso X' i) := by
  change m.adjoint (X' ◁ i.hom) = X' ◁ i.inv
  rw [m.adjoint_whiskerLeft, hi]

/-- Right whiskering a unitary isomorphism gives a unitary isomorphism. -/
theorem whiskerRight [MonoidalCategory D] (m : MonoidalDagger D) (X' : D)
    (hi : IsUnitary m.toComplexDagger i) : IsUnitary m.toComplexDagger (whiskerRightIso i X') := by
  change m.adjoint (i.hom ▷ X') = i.inv ▷ X'
  rw [m.adjoint_whiskerRight, hi]

end IsUnitary

namespace SquareRootCalculus

variable {d : ComplexDagger D} (r : SquareRootCalculus d) {X Y X' Y' : D}

/-- The positive factor of an isomorphism, acting on its codomain. -/
def factor (i : X ≅ Y) : Y ⟶ Y := r.root (r.gram i.hom)

/-- The positive factor of the polar decomposition of an isomorphism is positive. -/
theorem factor_positive (i : X ≅ Y) : Positive d (r.factor i) := r.positive _

/-- The positive factor squares to `i† i`. -/
theorem factor_square (i : X ≅ Y) : r.factor i ≫ r.factor i = d.adjoint i.hom ≫ i.hom :=
  r.square _

theorem adjoint_isIso (i : X ≅ Y) : IsIso (d.adjoint i.hom) := by
  refine ⟨⟨d.adjoint i.inv, ?_, ?_⟩⟩
  · rw [← d.adjoint_comp, Iso.inv_hom_id, d.adjoint_id]
  · rw [← d.adjoint_comp, Iso.hom_inv_id, d.adjoint_id]

omit [Preadditive D] [Linear ℂ D] in
theorem isIso_of_square {p : Y ⟶ Y} [IsIso (p ≫ p)] : IsIso p := by
  let q := inv (p ≫ p)
  have left : (q ≫ p) ≫ p = 𝟙 Y := by rw [Category.assoc]; exact inv_hom_id _
  have right : p ≫ (p ≫ q) = 𝟙 Y := by rw [← Category.assoc]; exact hom_inv_id _
  have eq : q ≫ p = p ≫ q := by
    calc
      _ = (q ≫ p) ≫ p ≫ (p ≫ q) := by rw [right, Category.comp_id]
      _ = _ := by rw [← Category.assoc (q ≫ p), left, Category.id_comp]
  exact ⟨⟨q ≫ p, by rw [eq, right], left⟩⟩

/-- `r.factor i` is an isomorphism. -/
instance factor_isIso (i : X ≅ Y) : IsIso (r.factor i) := by
  have := adjoint_isIso (d := d) i
  have : IsIso (r.factor i ≫ r.factor i) := by rw [r.factor_square]; infer_instance
  exact isIso_of_square

/-- The unitary factor of an isomorphism. -/
noncomputable def unitary (i : X ≅ Y) : X ≅ Y := i ≪≫ (asIso (r.factor i)).symm

/-- The polar decomposition recovers the isomorphism. -/
@[reassoc]
theorem unitary_factor (i : X ≅ Y) : (r.unitary i).hom ≫ r.factor i = i.hom := by
  change (i.hom ≫ inv (r.factor i)) ≫ r.factor i = _
  rw [Category.assoc, inv_hom_id, Category.comp_id]

end SquareRootCalculus

end SymPlGH.NeutralReconstruction
