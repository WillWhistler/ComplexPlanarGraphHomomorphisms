module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import SymPlGH.Literature.CompactOpeningDagger

/-!
# Maps passed by a projected object

See Lemma 17.16 (the grade-preserving maps satisfy both passage identities) and Section 17. An object `X` passes a map
`f : P ⟶ Q` along arrows `bP : X ⊗ P ⟶ P ⊗ X`, `bQ : X ⊗ Q ⟶ Q ⊗ X` when
`(X ◁ f) ≫ bQ = bP ≫ (f ▷ X)` (`PassesHom`). The passages need not be invertible: for an
idempotent `e` of `X` they are the compressions `(e ▷ P) ≫ bP` of invertible passages commuting
with `e` (`projPassage`). Passed maps are closed under composition, sums, scalars, tensor
products for the hexagon passages (`passesHom_tensor`), and, for unitary passages and a
self-adjoint `e`, adjoints (`passesHom_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A map is passed by `X` for the given passage arrows of its source and target. -/
def PassesHom (X : C) {P Q : C} (bP : X ⊗ P ⟶ P ⊗ X) (bQ : X ⊗ Q ⟶ Q ⊗ X) (f : P ⟶ Q) : Prop :=
  (X ◁ f) ≫ bQ = bP ≫ (f ▷ X)

/-- The passage arrow past a tensor product by the hexagon. -/
def tensorPassageHom (X : C) {P Q : C} (bP : X ⊗ P ⟶ P ⊗ X) (bQ : X ⊗ Q ⟶ Q ⊗ X) :
    X ⊗ (P ⊗ Q) ⟶ (P ⊗ Q) ⊗ X :=
  (α_ X P Q).inv ≫ (bP ▷ Q) ≫ (α_ P X Q).hom ≫ (P ◁ bQ) ≫ (α_ P Q X).inv

/-- The passage arrow of a tensor product of two objects by the hexagon. -/
def leftTensorPassageHom {X X' P : C} (bP : X ⊗ P ⟶ P ⊗ X) (bP' : X' ⊗ P ⟶ P ⊗ X') :
    (X ⊗ X') ⊗ P ⟶ P ⊗ (X ⊗ X') :=
  (α_ X X' P).hom ≫ (X ◁ bP') ≫ (α_ X P X').inv ≫ (bP ▷ X') ≫ (α_ P X X').hom

/-- The compression of a passage by an endomorphism of the passing object. -/
def projPassage {X P : C} (e : X ⟶ X) (b : X ⊗ P ⟶ P ⊗ X) : X ⊗ P ⟶ P ⊗ X := (e ▷ P) ≫ b

section Closure

variable {X : C}

/-- Passing is invariant under equality of maps. -/
theorem PassesHom.of_eq {P Q : C} {bP : X ⊗ P ⟶ P ⊗ X} {bQ : X ⊗ Q ⟶ Q ⊗ X} {f f' : P ⟶ Q}
    (h : PassesHom X bP bQ f) (e : f = f') : PassesHom X bP bQ f' := e ▸ h

/-- Passing is invariant under equality of the passages. -/
theorem PassesHom.congr {P Q : C} {bP bP' : X ⊗ P ⟶ P ⊗ X} {bQ bQ' : X ⊗ Q ⟶ Q ⊗ X} {f : P ⟶ Q}
    (h : PassesHom X bP bQ f) (hP : bP = bP') (hQ : bQ = bQ') : PassesHom X bP' bQ' f := by
  subst hP hQ
  exact h

/-- Passed maps compose. -/
theorem passesHom_comp {P Q R : C} {bP : X ⊗ P ⟶ P ⊗ X} {bQ : X ⊗ Q ⟶ Q ⊗ X}
    {bR : X ⊗ R ⟶ R ⊗ X} {f : P ⟶ Q} {g : Q ⟶ R} (hf : PassesHom X bP bQ f)
    (hg : PassesHom X bQ bR g) : PassesHom X bP bR (f ≫ g) := by
  unfold PassesHom at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, reassoc_of% hf, comp_whiskerRight]

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {P Q : C} {bP : X ⊗ P ⟶ P ⊗ X}
  {bQ : X ⊗ Q ⟶ Q ⊗ X}

/-- Passed maps are closed under sums. -/
theorem passesHom_add {f g : P ⟶ Q} (hf : PassesHom X bP bQ f) (hg : PassesHom X bP bQ g) :
    PassesHom X bP bQ (f + g) := by
  unfold PassesHom at *
  rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, hf, hg,
    MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]

/-- The zero map is passed. -/
theorem passesHom_zero : PassesHom X bP bQ (0 : P ⟶ Q) := by
  unfold PassesHom
  rw [MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight,
    Limits.zero_comp, Limits.comp_zero]

/-- Passed maps are closed under scalar multiples. -/
theorem passesHom_smul [Linear ℂ C] [MonoidalLinear ℂ C] (c : ℂ) {f : P ⟶ Q}
    (hf : PassesHom X bP bQ f) : PassesHom X bP bQ (c • f) := by
  unfold PassesHom at *
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul]

end Linear

/-- **Tensor products of passed maps are passed** by the hexagon passages. -/
theorem passesHom_tensor {P Q P' Q' : C} {bP : X ⊗ P ⟶ P ⊗ X} {bQ : X ⊗ Q ⟶ Q ⊗ X}
    {bP' : X ⊗ P' ⟶ P' ⊗ X} {bQ' : X ⊗ Q' ⟶ Q' ⊗ X} {f : P ⟶ Q} {g : P' ⟶ Q'}
    (hf : PassesHom X bP bQ f) (hg : PassesHom X bP' bQ' g) :
    PassesHom X (tensorPassageHom X bP bP') (tensorPassageHom X bQ bQ') (f ⊗ₘ g) := by
  unfold PassesHom at hf hg ⊢
  simp only [tensorPassageHom]
  have s1 : (X ◁ (f ⊗ₘ g)) ≫ (α_ X Q Q').inv = (α_ X P P').inv ≫ ((X ◁ f) ⊗ₘ g) := by
    rw [← id_tensorHom, associator_inv_naturality, id_tensorHom]
  have s2 : ((X ◁ f) ⊗ₘ g) ≫ (bQ ▷ Q') = (bP ▷ P') ≫ ((f ▷ X) ⊗ₘ g) := by
    calc ((X ◁ f) ⊗ₘ g) ≫ (bQ ▷ Q') = ((X ◁ f ≫ bQ) ⊗ₘ g) := by
          rw [← tensorHom_id bQ Q', tensorHom_comp_tensorHom, Category.comp_id]
      _ = ((bP ≫ f ▷ X) ⊗ₘ g) := by rw [hf]
      _ = (bP ▷ P') ≫ ((f ▷ X) ⊗ₘ g) := by
          rw [← tensorHom_id bP P', tensorHom_comp_tensorHom, Category.id_comp]
  have s3 : ((f ▷ X) ⊗ₘ g) ≫ (α_ Q X Q').hom = (α_ P X P').hom ≫ (f ⊗ₘ (X ◁ g)) := by
    rw [← tensorHom_id, ← id_tensorHom, associator_naturality]
  have s4 : (f ⊗ₘ (X ◁ g)) ≫ (Q ◁ bQ') = (P ◁ bP') ≫ (f ⊗ₘ (g ▷ X)) := by
    calc (f ⊗ₘ (X ◁ g)) ≫ (Q ◁ bQ') = (f ⊗ₘ (X ◁ g ≫ bQ')) := by
          rw [← id_tensorHom Q bQ', tensorHom_comp_tensorHom, Category.comp_id]
      _ = (f ⊗ₘ (bP' ≫ g ▷ X)) := by rw [hg]
      _ = (P ◁ bP') ≫ (f ⊗ₘ (g ▷ X)) := by
          rw [← id_tensorHom P bP', tensorHom_comp_tensorHom, Category.id_comp]
  have s5 : (f ⊗ₘ (g ▷ X)) ≫ (α_ Q Q' X).inv = (α_ P P' X).inv ≫ ((f ⊗ₘ g) ▷ X) := by
    rw [← tensorHom_id, associator_inv_naturality, tensorHom_id]
  simp only [Category.assoc]
  rw [reassoc_of% s1, reassoc_of% s2, reassoc_of% s3, reassoc_of% s4, s5]

/-- **Adjoints of passed maps are passed** when the passages are partial isometries onto the
compressions by a self-adjoint idempotent `e` of the passing object. -/
theorem passesHom_adjoint [Preadditive C] [Linear ℂ C] (d : SymPlGH.MonoidalDagger C) (e : X ⟶ X)
    {P Q : C} {bP : X ⊗ P ⟶ P ⊗ X} {bQ : X ⊗ Q ⟶ Q ⊗ X}
    (heP : (e ▷ P) ≫ bP = bP) (hP : d.adjoint bP ≫ bP = P ◁ e)
    (hQ : bQ ≫ d.adjoint bQ = e ▷ Q) (hQe : bQ ≫ (Q ◁ e) = bQ) {f : P ⟶ Q}
    (hf : PassesHom X bP bQ f) : PassesHom X bQ bP (d.adjoint f) := by
  unfold PassesHom at *
  have h := congrArg d.adjoint hf
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at h
  calc X ◁ d.adjoint f ≫ bP = X ◁ d.adjoint f ≫ (e ▷ P) ≫ bP := by rw [heP]
    _ = (e ▷ Q) ≫ X ◁ d.adjoint f ≫ bP := by rw [whisker_exchange_assoc]
    _ = bQ ≫ (d.adjoint bQ ≫ X ◁ d.adjoint f) ≫ bP := by rw [← hQ]; simp only [Category.assoc]
    _ = bQ ≫ d.adjoint f ▷ X ≫ d.adjoint bP ≫ bP := by rw [h]; simp only [Category.assoc]
    _ = bQ ≫ (Q ◁ e) ≫ d.adjoint f ▷ X := by rw [hP, whisker_exchange]
    _ = bQ ≫ d.adjoint f ▷ X := by rw [reassoc_of% hQe]

end Closure

section Passers

variable {X X' P Q : C}

/-- **A tensor product of two passing objects passes** by the hexagon passages. -/
theorem passesHom_leftTensor {bP : X ⊗ P ⟶ P ⊗ X} {bQ : X ⊗ Q ⟶ Q ⊗ X} {bP' : X' ⊗ P ⟶ P ⊗ X'}
    {bQ' : X' ⊗ Q ⟶ Q ⊗ X'} {f : P ⟶ Q} (hf : PassesHom X bP bQ f) (hf' : PassesHom X' bP' bQ' f) :
    PassesHom (X ⊗ X') (leftTensorPassageHom bP bP') (leftTensorPassageHom bQ bQ') f := by
  unfold PassesHom at *
  simp only [leftTensorPassageHom]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hf',
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, hf, comp_whiskerRight_assoc, associator_naturality_left]
  simp only [Category.assoc]

/-- The unit passes every map through the unitors. -/
theorem passesHom_unit (f : P ⟶ Q) :
    PassesHom (𝟙_ C) ((λ_ P).hom ≫ (ρ_ P).inv) ((λ_ Q).hom ≫ (ρ_ Q).inv) f := by
  unfold PassesHom
  simp

/-- The hexagon passage of compressions is the compression by the tensor product. -/
theorem leftTensorPassageHom_proj (e : X ⟶ X) (e' : X' ⟶ X') (b : X ⊗ P ⟶ P ⊗ X)
    (b' : X' ⊗ P ⟶ P ⊗ X') :
    leftTensorPassageHom (projPassage e b) (projPassage e' b') =
      projPassage (e ⊗ₘ e') (leftTensorPassageHom b b') := by
  unfold leftTensorPassageHom projPassage
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← associator_naturality_middle_assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← tensorHom_def']

end Passers

section Projection

variable {X : C} (e : X ⟶ X) (he : e ≫ e = e)

include he in
/-- The compression of a passage absorbs the idempotent on the left. -/
theorem projPassage_absorb_left {P : C} (b : X ⊗ P ⟶ P ⊗ X) :
    (e ▷ P) ≫ projPassage e b = projPassage e b := by
  rw [projPassage, ← comp_whiskerRight_assoc, he]

include he in
/-- The compression of a passage commuting with the idempotent absorbs it on the right. -/
theorem projPassage_absorb_right {P : C} {b : X ⊗ P ⟶ P ⊗ X}
    (hb : (e ▷ P) ≫ b = b ≫ (P ◁ e)) : projPassage e b ≫ (P ◁ e) = projPassage e b := by
  rw [projPassage, Category.assoc, ← hb, ← comp_whiskerRight_assoc, he, hb]

/-- **Passage of a compression**: `X` passes `f` for the compressed passages exactly when
`(e ⊗ f) ≫ bQ = (e ▷ P) ≫ bP ≫ (f ▷ X)`. -/
theorem passesHom_proj_iff {P Q : C} (bP : X ⊗ P ⟶ P ⊗ X) (bQ : X ⊗ Q ⟶ Q ⊗ X) (f : P ⟶ Q) :
    PassesHom X (projPassage e bP) (projPassage e bQ) f ↔
      (e ⊗ₘ f) ≫ bQ = (e ▷ P) ≫ bP ≫ (f ▷ X) := by
  unfold PassesHom projPassage
  rw [tensorHom_def', Category.assoc, Category.assoc]

/-- The compressed passage equation transported along equalities of its data. -/
theorem passesHom_proj_congr {P Q : C} {e' : X ⟶ X} {bP bP' : X ⊗ P ⟶ P ⊗ X}
    {bQ bQ' : X ⊗ Q ⟶ Q ⊗ X} {f : P ⟶ Q} (hE : e = e') (hP : bP = bP') (hQ : bQ = bQ')
    (h : (e' ⊗ₘ f) ≫ bQ' = (e' ▷ P) ≫ bP' ≫ (f ▷ X)) :
    PassesHom X (projPassage e bP) (projPassage e bQ) f := by
  subst hE hP hQ
  exact (passesHom_proj_iff e _ _ _).mpr h

include he in
/-- The hexagon passage of compressions is the compression of the hexagon passage. -/
theorem tensorPassageHom_proj {P Q : C} {bP : X ⊗ P ⟶ P ⊗ X} {bQ : X ⊗ Q ⟶ Q ⊗ X}
    (hbP : (e ▷ P) ≫ bP = bP ≫ (P ◁ e)) :
    tensorPassageHom X (projPassage e bP) (projPassage e bQ) =
      projPassage e (tensorPassageHom X bP bQ) := by
  have hP := projPassage_absorb_right e he hbP
  have key : (projPassage e bP ▷ Q) ≫ (α_ P X Q).hom =
      (projPassage e bP ▷ Q) ≫ (α_ P X Q).hom ≫ (P ◁ (e ▷ Q)) := by
    conv_lhs => rw [← hP]
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle]
  unfold tensorPassageHom
  rw [show projPassage e bQ = (e ▷ Q) ≫ bQ from rfl, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← reassoc_of% key]
  simp only [projPassage, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_left_assoc]

/-- **A retract of a passing object passes**: if `V` compressed by `π` passes `f`, and
`e = e s π r` for maps `s : X ⟶ V`, `r : V ⟶ X` along which the passages are natural, then `X`
compressed by `e` passes `f`. -/
theorem passesHom_proj_retract {V P Q : C} {π : V ⟶ V} {s : X ⟶ V} {r : V ⟶ X}
    (hs : e = e ≫ s ≫ π ≫ r) {bXP : X ⊗ P ⟶ P ⊗ X} {bXQ : X ⊗ Q ⟶ Q ⊗ X}
    {bVP : V ⊗ P ⟶ P ⊗ V} {bVQ : V ⊗ Q ⟶ Q ⊗ V} (hr_p : (r ▷ P) ≫ bXP = bVP ≫ (P ◁ r))
    (hrQ : (r ▷ Q) ≫ bXQ = bVQ ≫ (Q ◁ r)) {f : P ⟶ Q}
    (hf : PassesHom V (projPassage π bVP) (projPassage π bVQ) f) :
    PassesHom X (projPassage e bXP) (projPassage e bXQ) f := by
  unfold PassesHom projPassage at *
  have hQ' : (e ▷ Q) ≫ bXQ = ((e ≫ s) ▷ Q) ≫ (π ▷ Q) ≫ bVQ ≫ (Q ◁ r) := by
    conv_lhs => rw [hs]
    simp only [comp_whiskerRight, Category.assoc]
    rw [hrQ]
  have hP' : (e ▷ P) ≫ bXP = ((e ≫ s) ▷ P) ≫ (π ▷ P) ≫ bVP ≫ (P ◁ r) := by
    conv_lhs => rw [hs]
    simp only [comp_whiskerRight, Category.assoc]
    rw [hr_p]
  rw [hQ', hP', whisker_exchange_assoc, reassoc_of% hf]
  simp only [Category.assoc]
  rw [whisker_exchange]

end Projection

section Corner

/-! ### Corners of passages at projections

For an idempotent `e` of the passing object, an idempotent `q` of the passed object, and a
passage `c` absorbing `e` on both sides and passing `q`, the corner `(X ◁ q) ≫ c` is a map of
projections `(X, e) ⊗ (Z, q) ⟶ (Z, q) ⊗ (X, e)`, natural, monoidal, and unitary when `c` is a
partial isometry onto the compressions. -/

variable {X Z Z' : C} {e : X ⟶ X} {q : Z ⟶ Z} {q' : Z' ⟶ Z'} {c : X ⊗ Z ⟶ Z ⊗ X}
  {c' : X ⊗ Z' ⟶ Z' ⊗ X}

/-- The corner passage absorbs the projection on the left. -/
theorem corner_absorb_left (hq : q ≫ q = q) (hA : (e ▷ Z) ≫ c = c) :
    (e ⊗ₘ q) ≫ (X ◁ q) ≫ c = (X ◁ q) ≫ c := by
  rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hq,
    ← whisker_exchange_assoc, hA]

/-- The corner passage absorbs the projection on the right. -/
theorem corner_absorb_right (hq : q ≫ q = q) (hB : c ≫ (Z ◁ e) = c)
    (hC : PassesHom X c c q) : ((X ◁ q) ≫ c) ≫ (q ⊗ₘ e) = (X ◁ q) ≫ c := by
  unfold PassesHom at hC
  rw [tensorHom_def, Category.assoc, ← reassoc_of% hC, ← MonoidalCategory.whiskerLeft_comp_assoc, hq,
    hB]

/-- The corner passage commutes with the projection. -/
theorem corner_comm (hq : q ≫ q = q) (hA : (e ▷ Z) ≫ c = c)
    (hB : c ≫ (Z ◁ e) = c) (hC : PassesHom X c c q) :
    (e ⊗ₘ q) ≫ ((X ◁ q) ≫ c) ≫ (q ⊗ₘ e) = (X ◁ q) ≫ c := by
  rw [corner_absorb_right hq hB hC, corner_absorb_left hq hA]

/-- The corner passage is natural. -/
theorem corner_natural (hA : (e ▷ Z) ≫ c = c) (hB : c ≫ (Z ◁ e) = c)
    (hC : PassesHom X c c q) {f : Z ⟶ Z'} (hf : f ≫ q' = f) (hf' : q ≫ f = f)
    (hpass : PassesHom X c c' f) :
    (e ⊗ₘ f) ≫ (X ◁ q') ≫ c' = ((X ◁ q) ≫ c) ≫ (f ⊗ₘ e) := by
  unfold PassesHom at hC hpass
  rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hf, hpass,
    ← Category.assoc, hA, tensorHom_def, Category.assoc, ← whisker_exchange, reassoc_of% hB, reassoc_of% hC, ← comp_whiskerRight, hf']

/-- The hexagon of the corners. -/
theorem corner_monoidal (hq : q ≫ q = q) (hq' : q' ≫ q' = q') (hC : PassesHom X c c q) :
    (X ◁ (q ⊗ₘ q')) ≫ tensorPassageHom X c c' =
      (α_ X Z Z').inv ≫ (((X ◁ q) ≫ c) ⊗ₘ q') ≫ (α_ Z X Z').hom ≫ (q ⊗ₘ ((X ◁ q') ≫ c')) ≫
        (α_ Z Z' X).inv := by
  unfold PassesHom at hC
  have hW : ((X ◁ q) ≫ c) ≫ (q ▷ X) = (X ◁ q) ≫ c := by
    rw [Category.assoc, ← hC, ← MonoidalCategory.whiskerLeft_comp_assoc, hq]
  have key : (((X ◁ q) ≫ c) ⊗ₘ q') ≫ (α_ Z X Z').hom =
      (((X ◁ q) ≫ c) ⊗ₘ q') ≫ (α_ Z X Z').hom ≫ (q ⊗ₘ (X ◁ q')) := by
    rw [← id_tensorHom X q', ← associator_naturality, ← Category.assoc, tensorHom_comp_tensorHom,
      tensorHom_id, hW, hq']
  have s1 : (X ◁ (q ⊗ₘ q')) ≫ (α_ X Z Z').inv ≫ (c ▷ Z') =
      (α_ X Z Z').inv ≫ (((X ◁ q) ≫ c) ⊗ₘ q') := by
    rw [← id_tensorHom, associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      id_tensorHom, Category.comp_id]
  have s2 : (q ⊗ₘ (X ◁ q')) ≫ (Z ◁ c') = q ⊗ₘ ((X ◁ q') ≫ c') := by
    rw [← id_tensorHom Z c', tensorHom_comp_tensorHom, Category.comp_id]
  unfold tensorPassageHom
  rw [reassoc_of% s1, reassoc_of% key, reassoc_of% s2]

/-- The hexagon of the corners with the projections of the associators. -/
theorem corner_monoidal_full (hq : q ≫ q = q) (hq' : q' ≫ q' = q') (hA : (e ▷ Z) ≫ c = c)
    (hB : c ≫ (Z ◁ e) = c) (hC : PassesHom X c c q) (hB' : c' ≫ (Z' ◁ e) = c')
    (hC' : PassesHom X c' c' q') :
    (X ◁ (q ⊗ₘ q')) ≫ tensorPassageHom X c c' =
      ((e ⊗ₘ (q ⊗ₘ q')) ≫ (α_ X Z Z').inv) ≫ ((((X ◁ q) ≫ c) ⊗ₘ q') ≫
        ((((q ⊗ₘ e) ⊗ₘ q') ≫ (α_ Z X Z').hom) ≫ ((q ⊗ₘ ((X ◁ q') ≫ c')) ≫
          ((q ⊗ₘ (q' ⊗ₘ e)) ≫ (α_ Z Z' X).inv)))) := by
  rw [corner_monoidal hq hq' hC]
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, corner_absorb_left hq hA, hq',
    tensorHom_comp_tensorHom_assoc, corner_absorb_right hq hB hC, hq', tensorHom_comp_tensorHom_assoc,
    hq, corner_absorb_right hq' hB' hC']

/-- A map of passing objects commuting with the passages commutes with the corners. -/
theorem corner_map {X' : C} {g : X ⟶ X'} {c'' : X' ⊗ Z ⟶ Z ⊗ X'} (hC : PassesHom X c c q)
    (hg : (g ▷ Z) ≫ c'' = c ≫ (Z ◁ g)) :
    (g ⊗ₘ q) ≫ (X' ◁ q) ≫ c'' = ((X ◁ q) ≫ c) ≫ (q ⊗ₘ g) := by
  unfold PassesHom at hC
  rw [tensorHom_def', Category.assoc, ← whisker_exchange_assoc, hg, tensorHom_def,
    Category.assoc, ← reassoc_of% hC]

/-- The corner passage followed by its adjoint is the corner projection. -/
theorem corner_hom_adjoint [Preadditive C] [Linear ℂ C] (d : SymPlGH.MonoidalDagger C)
    (hq : q ≫ q = q) (hqa : d.adjoint q = q) (hD : c ≫ d.adjoint c = e ▷ Z) :
    ((X ◁ q) ≫ c) ≫ d.adjoint ((X ◁ q) ≫ c) = e ⊗ₘ q := by
  rw [d.adjoint_comp, d.adjoint_whiskerLeft, hqa, Category.assoc, reassoc_of% hD,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, hq, ← tensorHom_def]

/-- The adjoint corner passage followed by it is the corner projection. -/
theorem corner_adjoint_hom [Preadditive C] [Linear ℂ C] (d : SymPlGH.MonoidalDagger C)
    (hq : q ≫ q = q) (hqa : d.adjoint q = q) (hE : d.adjoint c ≫ c = Z ◁ e)
    (hC : PassesHom X c c q) :
    d.adjoint ((X ◁ q) ≫ c) ≫ ((X ◁ q) ≫ c) = q ⊗ₘ e := by
  unfold PassesHom at hC
  rw [d.adjoint_comp, d.adjoint_whiskerLeft, hqa, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hq, hC, ← Category.assoc, hE, ← tensorHom_def']

end Corner

end SymPlGH.Evaluation.Symmetric
