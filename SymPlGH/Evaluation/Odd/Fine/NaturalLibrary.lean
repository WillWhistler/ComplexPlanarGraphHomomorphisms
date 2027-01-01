module

public import SymPlGH.Evaluation.Odd.Fine.StrandLibrary
public import SymPlGH.Decision.Spaces.Pair.NaturalCategory

/-!
# The library of an opened strand from orthonormal positions and natural actual maps
(Lemmas 13.19 and 15.16)

Lemma 15.16 (the merges `γ_(i,k)` into the `k`-th factors give
`K`-bimodule isomorphisms from `F_R(K_i)` to the sum of `s_i` copies of `R`, under which the product, unit and
passages of `K_i` are the coordinate COPY, its unit and the exchange of copies, and every passage of
`K_i` through a word `Y` is the identity of the copies; the opened reader
positions `Π_(i,k) = F_R(ρ_i)(δ_(i,k) ⊗_R I)`; `F(P_0)(1)` is the sum over `k` of
`z_k δ_k` with `z_k` central projections which pass every word; the closed values are
central and pass every word, and every passing central element is scalar on each such component),
Lemma 13.19.

**Positions.** An object `K` with orthonormal points `δ_a` (`δ_b δ_aᴴ = [a = b]`) is the sum of
copies of the unit. In these coordinates the whole reader with readers `Π_a` is
`ρ = ∑_a (δ_aᴴ ⊗ 1) Π_a` (`copiesReader`, `copiesReader_point`), the COPY is
`∑_a δ_aᴴ (δ_a ⊗ δ_a)` (`copiesCopy`), the counit is `∑_a δ_aᴴ`, and the passage of the copies
through any object `Z` is `∑_a (δ_aᴴ ⊗ 1)(1 ⊗ δ_a)` (`copiesPass`): the identity of the copies.

**Naturality.** A family of detectors (objects with unitary passages through every object,
`DetectorPassage`) gives the natural arrows (`DetectorPassage.Natural`). A closed natural arrow
commutes with the passages of the detectors, so it passes them; when the closed arrows passing
all detectors are scalars (on a minimal passing component, Lemma 15.16), every closed arrow that is
natural and in the class is a scalar.

`NaturalLibraryData` collects orthonormal positions, a class of actual arrows (closed under the
operations and adjoints, containing the product, unit, reader, COPY, counit, passages and unit sum,
with finitely many rays at every closed boundary), detectors for which the product, the unit, the
readers and the positions are natural, and the scalarity of closed natural arrows. The arrows that
are actual and natural for every detector then form a `StrandLibrary` (`NaturalLibraryData.library`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

section Copies

variable (D) {K : C} {ι : Type} [Fintype ι] [DecidableEq ι] (δ : ι → (𝟙_ C ⟶ K))

/-- **The whole reader in the coordinates of the positions**: `∑_a (δ_aᴴ ⊗ 1) Π_a`. -/
def copiesReader (A : C) (proj : ι → (A ⟶ A)) : K ⊗ A ⟶ A :=
  ∑ a, (D.adjoint (δ a) ▷ A) ≫ (λ_ A).hom ≫ proj a

/-- **The COPY of the positions**: `∑_a δ_aᴴ (δ_a ⊗ δ_a)`. -/
def copiesCopy : K ⟶ K ⊗ K := ∑ a, D.adjoint (δ a) ≫ ptensor (δ a) (δ a)

/-- **The counit of the positions**: `∑_a δ_aᴴ`. -/
def copiesCounit : K ⟶ 𝟙_ C := ∑ a, D.adjoint (δ a)

/-- **The passage of the copies through an object** (the identity of the copies). -/
def copiesPass (Z : C) : K ⊗ Z ⟶ Z ⊗ K :=
  ∑ a, (D.adjoint (δ a) ▷ Z) ≫ (λ_ Z).hom ≫ (ρ_ Z).inv ≫ (Z ◁ δ a)

variable {D δ} (orth : ∀ a b, δ b ≫ D.adjoint (δ a) = if a = b then 𝟙 _ else 0)
include orth

/-- The point `δ b` followed by the adjoint of the point `δ a`, whiskered by `Z`, is the identity
    when `a = b` and zero otherwise. -/
theorem point_adjoint_whisker (Z : C) (a b : ι) :
    (λ_ Z).inv ≫ (δ b ▷ Z) ≫ (D.adjoint (δ a) ▷ Z) ≫ (λ_ Z).hom = if a = b then 𝟙 Z else 0 := by
  rw [← Category.assoc (δ b ▷ Z), ← comp_whiskerRight, orth]
  split_ifs
  · simp
  · simp

/-- Version of `point_adjoint_whisker` followed by an arbitrary morphism `g`. -/
theorem point_adjoint_whisker_assoc (Z : C) (a b : ι) {W : C} (g : Z ⟶ W) :
    (λ_ Z).inv ≫ (δ b ▷ Z) ≫ (D.adjoint (δ a) ▷ Z) ≫ (λ_ Z).hom ≫ g = if a = b then g else 0 := by
  have h := point_adjoint_whisker orth Z a b
  rw [show (λ_ Z).inv ≫ (δ b ▷ Z) ≫ (D.adjoint (δ a) ▷ Z) ≫ (λ_ Z).hom ≫ g =
    ((λ_ Z).inv ≫ (δ b ▷ Z) ≫ (D.adjoint (δ a) ▷ Z) ≫ (λ_ Z).hom) ≫ g by simp only [Category.assoc], h]
  split_ifs <;> simp

/-- The copies reader at the point `b` is the projection of `b`. -/
theorem copiesReader_point (A : C) (proj : ι → (A ⟶ A)) (b : ι) :
    (λ_ A).inv ≫ (δ b ▷ A) ≫ copiesReader D δ A proj = proj b := by
  simp only [copiesReader, Preadditive.comp_sum, point_adjoint_whisker_assoc orth,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The copies COPY sends the point `b` to `b ⊗ b`. -/
theorem copiesCopy_point (b : ι) : δ b ≫ copiesCopy D δ = ptensor (δ b) (δ b) := by
  rw [copiesCopy, Preadditive.comp_sum]
  simp_rw [← Category.assoc, orth]
  rw [Finset.sum_eq_single b (fun a _ h => by simp [h]) (by simp)]
  simp

/-- The copies counit sends every point to one. -/
theorem copiesCounit_point (b : ι) : δ b ≫ copiesCounit D δ = 𝟙 (𝟙_ C) := by
  rw [copiesCounit, Preadditive.comp_sum]
  simp_rw [orth]
  rw [Finset.sum_eq_single b (fun a _ h => by simp [h]) (by simp)]
  simp

/-- The copies passage moves the point `b` across `Z`. -/
theorem copiesPass_point (Z : C) (b : ι) :
    (λ_ Z).inv ≫ (δ b ▷ Z) ≫ copiesPass D δ Z = (ρ_ Z).inv ≫ (Z ◁ δ b) := by
  simp only [copiesPass, Preadditive.comp_sum, point_adjoint_whisker_assoc orth,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Copies

section Detector

variable {K : C} {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ι → (𝟙_ C ⟶ K)}
  (orth : ∀ a b, δ b ≫ D.adjoint (δ a) = if a = b then 𝟙 _ else 0)
  (complete : ∑ a, D.adjoint (δ a) ≫ δ a = 𝟙 K)

variable (D δ) in
/-- **The passage of an object through the copies**: `∑_a (1 ⊗ δ_aᴴ)(δ_a ⊗ 1)`, the identity of the
copies. -/
def copiesPassBack (Z : C) : Z ⊗ K ⟶ K ⊗ Z :=
  ∑ a, (Z ◁ D.adjoint (δ a)) ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ (δ a ▷ Z)

include orth in
/-- **The positions are natural for the passage through the copies.** -/
theorem copiesPassBack_point (Z : C) (b : ι) :
    Z ◁ δ b ≫ copiesPassBack D δ Z = ((ρ_ Z).hom ≫ (λ_ Z).inv) ≫ δ b ▷ Z := by
  simp only [copiesPassBack, Preadditive.comp_sum]
  have e : ∀ a, Z ◁ δ b ≫ (Z ◁ D.adjoint (δ a)) ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ (δ a ▷ Z) =
      if a = b then ((ρ_ Z).hom ≫ (λ_ Z).inv) ≫ δ a ▷ Z else 0 := by
    intro a
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, orth]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_ite_eq']
  simp

omit [DecidableEq ι] in
/-- The adjoint of the copies pass-back is the sum over points of passing the adjoint point from
    the left of `Z` to the point on its right. -/
theorem copiesPassBack_adjoint (Z : C) :
    D.adjoint (copiesPassBack D δ Z) =
      ∑ a, (D.adjoint (δ a) ▷ Z) ≫ (λ_ Z).hom ≫ (ρ_ Z).inv ≫ (Z ◁ δ a) := by
  have l : D.adjoint (λ_ Z).inv = (λ_ Z).hom := by rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
  simp only [copiesPassBack, map_sum, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight,
    D.adjoint_adjoint, l, D.adjoint_rightUnitor, Category.assoc]

include orth complete in
/-- The backward copies passage is a coisometry. -/
theorem copiesPassBack_unitary (Z : C) :
    D.adjoint (copiesPassBack D δ Z) ≫ copiesPassBack D δ Z = 𝟙 _ := by
  have term : ∀ a b, ((D.adjoint (δ a) ▷ Z) ≫ (λ_ Z).hom ≫ (ρ_ Z).inv ≫ (Z ◁ δ a)) ≫
      ((Z ◁ D.adjoint (δ b)) ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ (δ b ▷ Z)) =
      if b = a then (D.adjoint (δ a) ≫ δ a) ▷ Z else 0 := by
    intro a b
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, orth]
    split_ifs with h
    · subst h
      simp [MonoidalCategory.comp_whiskerRight]
    · simp
  rw [copiesPassBack_adjoint, copiesPassBack, Preadditive.sum_comp]
  simp only [Preadditive.comp_sum, term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← CategoryTheory.sum_whiskerRight, complete, MonoidalCategory.id_whiskerRight]

include orth complete in
/-- The backward copies passage is an isometry. -/
theorem copiesPassBack_unitary' (Z : C) :
    copiesPassBack D δ Z ≫ D.adjoint (copiesPassBack D δ Z) = 𝟙 _ := by
  have term : ∀ a b, ((Z ◁ D.adjoint (δ a)) ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ (δ a ▷ Z)) ≫
      ((D.adjoint (δ b) ▷ Z) ≫ (λ_ Z).hom ≫ (ρ_ Z).inv ≫ (Z ◁ δ b)) =
      if b = a then Z ◁ (D.adjoint (δ a) ≫ δ a) else 0 := by
    intro a b
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, orth]
    split_ifs with h
    · subst h
      simp [MonoidalCategory.whiskerLeft_comp]
    · simp
  rw [copiesPassBack_adjoint, copiesPassBack, Preadditive.sum_comp]
  simp only [Preadditive.comp_sum, term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← CategoryTheory.whiskerLeft_sum, complete, MonoidalCategory.whiskerLeft_id]

end Detector

section Expand

variable {K : C} {ι : Type} [Fintype ι] {δ : ι → (𝟙_ C ⟶ K)}
  (complete : ∑ a, D.adjoint (δ a) ≫ δ a = 𝟙 K)
include complete

/-- **An arrow out of the copies is determined by its values at the positions.** -/
theorem expand_copies {Y : C} (g : K ⟶ Y) : g = ∑ a, D.adjoint (δ a) ≫ (δ a ≫ g) := by
  simp only [← Category.assoc, ← Preadditive.sum_comp, complete, Category.id_comp]

/-- **An arrow out of the copies tensor an object is determined by its values at the positions.** -/
theorem expand_copies_left (Z : C) {Y : C} (g : K ⊗ Z ⟶ Y) :
    g = ∑ a, (D.adjoint (δ a) ▷ Z) ≫ (λ_ Z).hom ≫ ((λ_ Z).inv ≫ (δ a ▷ Z) ≫ g) := by
  have e : ∀ a, (D.adjoint (δ a) ▷ Z) ≫ (λ_ Z).hom ≫ ((λ_ Z).inv ≫ (δ a ▷ Z) ≫ g) =
      ((D.adjoint (δ a) ≫ δ a) ▷ Z) ≫ g := by
    intro a
    simp
  rw [Finset.sum_congr rfl fun a _ => e a, ← Preadditive.sum_comp, ← CategoryTheory.sum_whiskerRight,
    complete, MonoidalCategory.id_whiskerRight, Category.id_comp]

variable [DecidableEq ι]

/-- An action agreeing with the projections at every point is the copies reader. -/
theorem eq_copiesReader {A : C} {proj : ι → (A ⟶ A)} (ρ : K ⊗ A ⟶ A)
    (h : ∀ a, (λ_ A).inv ≫ (δ a ▷ A) ≫ ρ = proj a) : ρ = copiesReader D δ A proj := by
  rw [expand_copies_left complete A ρ, copiesReader]
  simp only [h]

/-- A map sending every point `a` to `a ⊗ a` is the copies COPY. -/
theorem eq_copiesCopy (c : K ⟶ K ⊗ K) (h : ∀ a, δ a ≫ c = ptensor (δ a) (δ a)) :
    c = copiesCopy D δ := by
  rw [expand_copies complete c, copiesCopy]
  simp only [h]

/-- A passage moving every point across `Z` is the copies passage. -/
theorem eq_copiesPass (Z : C) (c : K ⊗ Z ⟶ Z ⊗ K)
    (h : ∀ a, (λ_ Z).inv ≫ (δ a ▷ Z) ≫ c = (ρ_ Z).inv ≫ (Z ◁ δ a)) : c = copiesPass D δ Z := by
  rw [expand_copies_left complete Z c, copiesPass]
  simp only [h]

end Expand

namespace PointClass

variable {K : C} {P : Type} {q : P → (𝟙_ C ⟶ K)} (L : PointClass K P q)

/-- **The arrows of a class natural for a family of detectors.** -/
def natural {J : Type} (Xs : J → DetectorPassage D) : PointClass K P q where
  mem f := L.mem f ∧ ∀ j, (Xs j).Natural f
  comp hf hg := ⟨L.comp hf.1 hg.1, fun j => DetectorPassage.natural_comp (hf.2 j) (hg.2 j)⟩
  whiskerLeft := fun W {_ _} {_} hf => ⟨L.whiskerLeft W hf.1, fun j => DetectorPassage.natural_whiskerLeft W (hf.2 j)⟩
  whiskerRight hf W := ⟨L.whiskerRight hf.1 W, fun j => DetectorPassage.natural_whiskerRight (hf.2 j) W⟩
  smul := fun {_ _} c {_} hf => ⟨L.smul c hf.1, fun j => DetectorPassage.natural_smul c (hf.2 j)⟩
  associator_hom X Y Z := ⟨L.associator_hom X Y Z, fun j => DetectorPassage.natural_associator X Y Z⟩
  associator_inv X Y Z := ⟨L.associator_inv X Y Z, fun j => by
    rw [← D.adjoint_associator]
    exact DetectorPassage.natural_adjoint (DetectorPassage.natural_associator X Y Z)⟩
  leftUnitor_hom X := ⟨L.leftUnitor_hom X, fun j => DetectorPassage.natural_leftUnitor X⟩
  leftUnitor_inv X := ⟨L.leftUnitor_inv X, fun j => by
    rw [← D.adjoint_leftUnitor]
    exact DetectorPassage.natural_adjoint (DetectorPassage.natural_leftUnitor X)⟩
  rightUnitor_hom X := ⟨L.rightUnitor_hom X, fun j => DetectorPassage.natural_rightUnitor X⟩
  rightUnitor_inv X := ⟨L.rightUnitor_inv X, fun j => by
    rw [← D.adjoint_rightUnitor]
    exact DetectorPassage.natural_adjoint (DetectorPassage.natural_rightUnitor X)⟩

end PointClass

section ShapeNatural

variable {K : C} {ι : Type} {δ : ι → (𝟙_ C ⟶ K)} (X : DetectorPassage D)

/-- The tensor of two natural points is natural. -/
theorem natural_ptensor {A B : C} {p : 𝟙_ C ⟶ A} {p' : 𝟙_ C ⟶ B} (hp : X.Natural p)
    (hp' : X.Natural p') : X.Natural (ptensor p p') := by
  unfold ptensor
  rw [MonoidalCategory.tensorHom_def]
  exact DetectorPassage.natural_comp (by
      rw [← D.adjoint_leftUnitor]
      exact DetectorPassage.natural_adjoint (DetectorPassage.natural_leftUnitor _))
    (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerRight hp _)
      (DetectorPassage.natural_whiskerLeft _ hp'))

/-- If every point `δ a` is natural, then so is every shape point built from them. -/
theorem natural_shapePoint (hδ : ∀ a, X.Natural (δ a)) :
    ∀ (s : TagShape) (w : s.Lab ι), X.Natural (shapePoint δ s w)
  | .leaf, _ => DetectorPassage.natural_id _
  | .point, a => hδ a
  | .node s t, w => natural_ptensor X (natural_shapePoint hδ s w.1) (natural_shapePoint hδ t w.2)

end ShapeNatural

/-- **The data of a library of an opened strand from orthonormal positions and natural actual
arrows** (Lemmas 13.19 and 15.16). -/
structure NaturalLibraryData (R : PositiveRead D) (A : FrobeniusAlgebra D) (ι : Type) [Fintype ι]
    [DecidableEq ι] (proj : ι → (A.obj ⟶ A.obj)) where
  /-- The opened code. -/
  K : C
  /-- The positions. -/
  δ : ι → (𝟙_ C ⟶ K)
  orth : ∀ a b, δ b ≫ D.adjoint (δ a) = if a = b then 𝟙 _ else 0
  /-- The actual arrows. -/
  act : PointClass K ι δ
  act_adjoint : ∀ {X Y : C} {f : X ⟶ Y}, act.mem f → act.mem (D.adjoint f)
  unit_act : act.mem A.unit
  mul_act : act.mem A.mul
  reader_act : act.mem (copiesReader D δ A.obj proj)
  copy_act : act.mem (copiesCopy D δ)
  counit_act : act.mem (copiesCounit D δ)
  passStrand_act : act.mem (copiesPass D δ A.obj)
  passCode_act : act.mem (copiesPass D δ K)
  unitSum_act : act.mem (∑ a, δ a)
  finite : ∀ X : C, (projectiveRay ℂ '' {f : X ⟶ 𝟙_ C | act.mem f}).Finite
  /-- The detectors. -/
  J : Type
  Xs : J → DetectorPassage D
  unit_nat : ∀ j, (Xs j).Natural A.unit
  mul_nat : ∀ j, (Xs j).Natural A.mul
  proj_nat : ∀ j a, (Xs j).Natural (proj a)
  point_nat : ∀ j a, (Xs j).Natural (δ a)
  /-- The closed arrows natural for every detector are scalars. -/
  scalar : ∀ z : 𝟙_ C ⟶ 𝟙_ C, (∀ j, (Xs j).Natural z) → z = R.read z • 𝟙 (𝟙_ C)

namespace NaturalLibraryData

variable {R : PositiveRead D} {A : FrobeniusAlgebra D} {ι : Type} [Fintype ι] [DecidableEq ι]
  {proj : ι → (A.obj ⟶ A.obj)} (N : NaturalLibraryData R A ι proj)

/-- The class: actual arrows natural for every detector. -/
abbrev cls : PointClass N.K ι N.δ := N.act.natural N.Xs

/-- A morphism lies in the natural class exactly when it lies in the action class and is natural
    for every object `Xs j`. -/
theorem cls_mem_iff {X Y : C} (f : X ⟶ Y) :
    N.cls.mem f ↔ N.act.mem f ∧ ∀ j, (N.Xs j).Natural f := Iff.rfl

/-- A morphism in the action class that is natural for every object `Xs j` lies in the natural
    class. -/
theorem cls_mem {X Y : C} {f : X ⟶ Y} (h₁ : N.act.mem f) (h₂ : ∀ j, (N.Xs j).Natural f) :
    N.cls.mem f := (N.cls_mem_iff f).mpr ⟨h₁, h₂⟩

/-- The natural class is closed under adjoints. -/
theorem adjoint_mem {X Y : C} {f : X ⟶ Y} (h : N.cls.mem f) : N.cls.mem (D.adjoint f) :=
  N.cls_mem (N.act_adjoint ((N.cls_mem_iff f).mp h).1)
    fun j => DetectorPassage.natural_adjoint (((N.cls_mem_iff f).mp h).2 j)

/-- The adjoint of each point is natural for every object `Xs j`. -/
theorem point_adjoint_nat (j : N.J) (a : ι) : (N.Xs j).Natural (D.adjoint (N.δ a)) :=
  DetectorPassage.natural_adjoint (N.point_nat j a)

/-- Each strand is natural for finite sums of maps it is natural for. -/
theorem natural_sum {X Y : C} (j : N.J) {κ : Type} (s : Finset κ) (f : κ → (X ⟶ Y))
    (h : ∀ k, (N.Xs j).Natural (f k)) : (N.Xs j).Natural (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DetectorPassage.natural_zero
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact DetectorPassage.natural_add (h x) ih

/-- The copies pass is natural for every object `Xs j`. -/
theorem copiesPass_nat (j : N.J) (Z : C) : (N.Xs j).Natural (copiesPass D N.δ Z) :=
  N.natural_sum j _ _ fun a => DetectorPassage.natural_comp
    (DetectorPassage.natural_whiskerRight (N.point_adjoint_nat j a) Z)
    (DetectorPassage.natural_comp (DetectorPassage.natural_leftUnitor Z)
      (DetectorPassage.natural_comp (by
        rw [← D.adjoint_rightUnitor]
        exact DetectorPassage.natural_adjoint (DetectorPassage.natural_rightUnitor Z))
        (DetectorPassage.natural_whiskerLeft Z (N.point_nat j a))))

/-- **The library** of the opened strand: the actual arrows natural for every detector. -/
def library : StrandLibrary R A ι proj where
  K := N.K
  q := N.δ
  cls := N.cls
  adjoint_mem := N.adjoint_mem
  unit_mem := N.cls_mem N.unit_act N.unit_nat
  mul_mem := N.cls_mem N.mul_act N.mul_nat
  reader := copiesReader D N.δ A.obj proj
  reader_mem := N.cls_mem N.reader_act (fun j => N.natural_sum j _ _ fun a => DetectorPassage.natural_comp
    (DetectorPassage.natural_whiskerRight (N.point_adjoint_nat j a) _)
    (DetectorPassage.natural_comp (DetectorPassage.natural_leftUnitor _) (N.proj_nat j a)))
  reader_point := copiesReader_point N.orth A.obj proj
  passStrand := ⟨copiesPass D N.δ A.obj, N.cls_mem N.passStrand_act (fun j => N.copiesPass_nat j _),
    copiesPass_point N.orth A.obj⟩
  passCode := ⟨copiesPass D N.δ N.K, N.cls_mem N.passCode_act (fun j => N.copiesPass_nat j _),
    copiesPass_point N.orth N.K⟩
  copy := copiesCopy D N.δ
  copy_mem := N.cls_mem N.copy_act (fun j => N.natural_sum j _ _ fun a => DetectorPassage.natural_comp
    (N.point_adjoint_nat j a) (natural_ptensor _ (N.point_nat j a) (N.point_nat j a)))
  copy_point := copiesCopy_point N.orth
  counit := copiesCounit D N.δ
  counit_mem := N.cls_mem N.counit_act (fun j => N.natural_sum j _ _ fun a => N.point_adjoint_nat j a)
  counit_point := copiesCounit_point N.orth
  unitSum_mem := N.cls_mem N.unitSum_act (fun j => N.natural_sum j _ _ fun a => N.point_nat j a)
  finite X := (N.finite X).subset (Set.image_mono fun f h => ((N.cls_mem_iff f).mp h).1)
  scalar s T hT w := N.scalar _ fun j => DetectorPassage.natural_comp
    (natural_shapePoint (N.Xs j) (N.point_nat j) s w) (((N.cls_mem_iff T).mp hT).2 j)

end NaturalLibraryData

end SymPlGH.Evaluation.Odd.Fine
