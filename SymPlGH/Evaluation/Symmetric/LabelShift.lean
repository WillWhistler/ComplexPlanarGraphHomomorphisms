module

public import SymPlGH.Evaluation.Symmetric.LabelStates

/-!
# Labels moved by an object with a unitary square

See Lemma 17.16. Let `f` be an object of a pointed dagger category with an isomorphism `ε : f ⊗ f ≅ 𝟙`. Right
whiskering by `f` has a left inverse through `ε` (`unwhiskerSquare_whiskerRight`), so it is faithful, and for a
label `a` every endomorphism of `a ⊗ f` is a scalar (`labelShift_scalar`). An orthonormal resolution of `a ⊗ f`
through labels then has a unitary leg: `a ⊗ f` is unitarily isomorphic to a label (`exists_labelShift`), and to
exactly one (`labelShift_unique`). This defines the label `labelShift a` with the unitary `labelShiftIso a`, and
moving twice returns the label (`labelShift_labelShift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

section Square

variable {f : Q} (ε : f ⊗ f ≅ 𝟙_ Q)

/-- Removing a right factor `f` through `ε`: a left inverse of right whiskering by `f`. -/
def unwhiskerSquare {X Y : Q} (h : X ⊗ f ⟶ Y ⊗ f) : X ⟶ Y :=
  (ρ_ X).inv ≫ (X ◁ ε.inv) ≫ (α_ X f f).inv ≫ (h ▷ f) ≫ (α_ Y f f).hom ≫ (Y ◁ ε.hom) ≫ (ρ_ Y).hom

/-- Unwhiskering a right whiskered arrow by the unitary square gives the arrow. -/
theorem unwhiskerSquare_whiskerRight {X Y : Q} (g : X ⟶ Y) : unwhiskerSquare ε (g ▷ f) = g := by
  unfold unwhiskerSquare
  calc (ρ_ X).inv ≫ (X ◁ ε.inv) ≫ (α_ X f f).inv ≫ (g ▷ f ▷ f) ≫ (α_ Y f f).hom ≫ (Y ◁ ε.hom) ≫ (ρ_ Y).hom
      = (ρ_ X).inv ≫ (X ◁ ε.inv) ≫ (g ▷ (f ⊗ f)) ≫ (Y ◁ ε.hom) ≫ (ρ_ Y).hom := by
        rw [whiskerRight_tensor]
        simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ (g ▷ 𝟙_ Q) ≫ (Y ◁ ε.inv) ≫ (Y ◁ ε.hom) ≫ (ρ_ Y).hom := by
        rw [whisker_exchange_assoc]
    _ = g := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

include ε in
/-- Right whiskering by an object with a unitary square is injective. -/
theorem whiskerRight_square_injective {X Y : Q} {g g' : X ⟶ Y} (h : g ▷ f = g' ▷ f) : g = g' := by
  rw [← unwhiskerSquare_whiskerRight ε g, ← unwhiskerSquare_whiskerRight ε g', h]

/-- Unwhiskering by a unitary square is injective. -/
theorem unwhiskerSquare_injective {X Y : Q} {h h' : X ⊗ f ⟶ Y ⊗ f}
    (e : unwhiskerSquare ε h = unwhiskerSquare ε h') : h = h' := by
  apply whiskerRight_square_injective ε
  have e' := congrArg (fun k => (X ◁ ε.hom) ≫ (ρ_ X).hom ≫ k ≫ (ρ_ Y).inv ≫ (Y ◁ ε.inv)) e
  simp only [unwhiskerSquare, Category.assoc, Iso.hom_inv_id_assoc] at e'
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id] at e'
  have e'' := congrArg (fun k => (α_ X f f).hom ≫ k ≫ (α_ Y f f).inv) e'
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using e''

/-- Unwhiskering the identity gives the identity. -/
theorem unwhiskerSquare_id (X : Q) : unwhiskerSquare ε (𝟙 (X ⊗ f)) = 𝟙 X := by
  rw [← id_whiskerRight, unwhiskerSquare_whiskerRight]

/-- Unwhiskering commutes with scalar multiplication. -/
theorem unwhiskerSquare_smul {X Y : Q} (c : ℂ) (h : X ⊗ f ⟶ Y ⊗ f) :
    unwhiskerSquare ε (c • h) = c • unwhiskerSquare ε h := by
  simp only [unwhiskerSquare, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end Square

namespace PointedLabels

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab) {f : Q} (ε : f ⊗ f ≅ 𝟙_ Q)

include ε in
/-- **Every endomorphism of a label moved by `f` is a scalar.** -/
theorem labelShift_scalar (a : Lab) (h : P.obj a ⊗ f ⟶ P.obj a ⊗ f) : ∃ c : ℂ, h = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := P.scalar a (unwhiskerSquare ε h)
  refine ⟨c, unwhiskerSquare_injective ε ?_⟩
  rw [hc, unwhiskerSquare_smul, unwhiskerSquare_id]

include ε in
/-- The identity of a label shifted by the object is nonzero. -/
theorem labelShift_id_ne (a : Lab) : 𝟙 (P.obj a ⊗ f) ≠ 0 := by
  intro h
  apply P.id_ne a
  rw [← unwhiskerSquare_id ε (P.obj a), h]
  simp [unwhiskerSquare]

include ε in
/-- **A label moved by `f` is unitarily isomorphic to a label**: some leg of an orthonormal resolution is
unitary. -/
theorem exists_labelShift (a : Lab) :
    ∃ (b : Lab) (w : P.obj b ⟶ P.obj a ⊗ f), w ≫ d.adjoint w = 𝟙 _ ∧ d.adjoint w ≫ w = 𝟙 _ := by
  obtain ⟨n, l, w, iso, total⟩ := P.resolve (P.obj a ⊗ f)
  have pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact absurd (by rw [← total, Finset.univ_eq_empty, Finset.sum_empty]) (P.labelShift_id_ne ε a)
    · exact h0
  let i : Fin n := ⟨0, pos⟩
  refine ⟨l i, w i, iso i, ?_⟩
  obtain ⟨c, hc⟩ := P.labelShift_scalar ε a (d.adjoint (w i) ≫ w i)
  have idem : (d.adjoint (w i) ≫ w i) ≫ (d.adjoint (w i) ≫ w i) = d.adjoint (w i) ≫ w i := by
    rw [Category.assoc, ← Category.assoc (w i), iso i, Category.id_comp]
  have ne : d.adjoint (w i) ≫ w i ≠ 0 := by
    intro h0
    apply P.id_ne (l i)
    calc 𝟙 (P.obj (l i)) = (w i ≫ d.adjoint (w i)) ≫ (w i ≫ d.adjoint (w i)) := by
          rw [iso i, Category.id_comp]
      _ = w i ≫ (d.adjoint (w i) ≫ w i) ≫ d.adjoint (w i) := by simp only [Category.assoc]
      _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]
  rw [hc] at idem ne
  have c0 : c ≠ 0 := fun h => ne (by rw [h, zero_smul])
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at idem
  have cc : c * c = c := smul_left_injective ℂ (P.labelShift_id_ne ε a) idem
  have c1 : c = 1 := by
    have := mul_left_cancel₀ c0 (cc.trans (mul_one c).symm)
    exact this
  rw [hc, c1, one_smul]

/-- **A label moved by `f` is isomorphic to at most one label.** -/
theorem labelShift_unique {X : Q} {b b' : Lab} (e : P.obj b ≅ X) (e' : P.obj b' ≅ X) : b = b' := by
  by_contra hne
  apply P.id_ne b
  have h0 := P.off hne (e.hom ≫ e'.inv)
  calc 𝟙 (P.obj b) = (e.hom ≫ e'.inv) ≫ (e'.hom ≫ e.inv) := by simp
    _ = 0 := by rw [h0, Limits.zero_comp]

/-- **The label of `a ⊗ f`.** -/
def labelShift (a : Lab) : Lab := (P.exists_labelShift ε a).choose

/-- **The unitary isomorphism of the label of `a ⊗ f` with `a ⊗ f`.** -/
def labelShiftIso (a : Lab) : P.obj (P.labelShift ε a) ≅ P.obj a ⊗ f where
  hom := (P.exists_labelShift ε a).choose_spec.choose
  inv := d.adjoint (P.exists_labelShift ε a).choose_spec.choose
  hom_inv_id := (P.exists_labelShift ε a).choose_spec.choose_spec.1
  inv_hom_id := (P.exists_labelShift ε a).choose_spec.choose_spec.2

/-- The label shift isomorphisms are unitary. -/
theorem labelShiftIso_unitary (a : Lab) : d.adjoint (P.labelShiftIso ε a).hom = (P.labelShiftIso ε a).inv :=
  rfl

/-- **Moving twice returns the label.** -/
theorem labelShift_labelShift (a : Lab) : P.labelShift ε (P.labelShift ε a) = a := by
  refine P.labelShift_unique (X := P.obj a) ?_ (Iso.refl _)
  exact P.labelShiftIso ε (P.labelShift ε a) ≪≫ whiskerRightIso (P.labelShiftIso ε a) f ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (P.obj a) ε ≪≫ ρ_ _

end PointedLabels

end SymPlGH.Evaluation.Symmetric
