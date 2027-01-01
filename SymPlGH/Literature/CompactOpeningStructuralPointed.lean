module

public import SymPlGH.Literature.CompactOpeningStructuralLabels

/-!
# Pointedness and finite resolutions from the structural grading

Lemma 17.16 uses the balanced twist of a dual square to reduce it to the
neutral even sector. A neutral direct-sum comparison with Vec or SVect
then yields invertible simples. The resulting finite group and its
resolutions extend to the full palette along retracts of structural words.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped Classical

universe u v w uP vP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  {Γ : Type w} [Group Γ]

/-- The structural grade split, including the behavior of homogeneous
objects under products, duals, and subobjects. -/
structure StructuralGrading (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [LeftRigidCategory C] (Γ : Type w) [Group Γ] where
  homogeneous : C → Γ → Prop
  unit : homogeneous (𝟙_ C) 1
  tensor : ∀ {X Y g h}, homogeneous X g → homogeneous Y h → homogeneous (X ⊗ Y) (g * h)
  leftDual : ∀ {X g}, homogeneous X g → homogeneous (ᘁ X) g⁻¹
  retract : ∀ {X Y g} (i : X ⟶ Y) (p : Y ⟶ X), i ≫ p = 𝟙 X →
    homogeneous Y g → homogeneous X g
  unique : ∀ {X g h}, 𝟙 X ≠ 0 → homogeneous X g → homogeneous X h → g = h
  split : ∀ X, FiniteResolution (fun Y : {Y : C // ∃ g, homogeneous Y g} => Y.val) X

namespace StructuralGrading

variable (G : StructuralGrading C Γ)

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Homogeneity is invariant under isomorphism. -/
theorem ofIso {X Y : C} {g : Γ} (i : X ≅ Y) (h : G.homogeneous Y g) : G.homogeneous X g :=
  G.retract i.hom i.inv i.hom_inv_id h

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A structural simple is homogeneous because it retracts onto a graded summand. -/
theorem exists_grade {X : C} (h : ScalarSimple X) : ∃ g, G.homogeneous X g := by
  obtain ⟨Y, i, p, eq⟩ := h.retract_of_resolution (G.split X)
  obtain ⟨g, hg⟩ := Y.property
  exact ⟨g, G.retract i p eq hg⟩

/-- The grade of a scalar-simple object. -/
noncomputable def gradeOf {X : C} (h : ScalarSimple X) : Γ := (G.exists_grade h).choose

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- An element is homogeneous of its grade. -/
theorem homogeneous_gradeOf {X : C} (h : ScalarSimple X) : G.homogeneous X (G.gradeOf h) :=
  (G.exists_grade h).choose_spec

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The grade of a scalar-simple object that is homogeneous of grade `g` is `g`. -/
theorem gradeOf_eq {X : C} (h : ScalarSimple X) {g : Γ} (hg : G.homogeneous X g) :
    G.gradeOf h = g := G.unique h.id_ne_zero (G.homogeneous_gradeOf h) hg

/-- The balanced twist and the scalar monodromy on structural grade blocks. -/
structure Balanced [BraidedCategory C] where
  twist : 𝟭 C ⟶ 𝟭 C
  twist_unit : twist.app (𝟙_ C) = 𝟙 _
  tensor_twist : ∀ X Y, twist.app (X ⊗ Y) =
    ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (twist.app X ⊗ₘ twist.app Y)
  phase : Γ → Γ → ℂ
  phase_unit : ∀ g, phase 1 g = 1
  monodromy : ∀ {X Y g h}, G.homogeneous X g → G.homogeneous Y h →
    (β_ X Y).hom ≫ (β_ Y X).hom = phase g h • 𝟙 (X ⊗ Y)

variable [BraidedCategory C]

omit [MonoidalLinear ℂ C] in
/-- A neutral object is transparent against every structural object. -/
theorem Balanced.neutral_transparent (T : G.Balanced) {X : C}
    (h : G.homogeneous X 1) (Y : C) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  obtain ⟨n, label, p, e, total⟩ := G.split Y
  have summand (j : Fin n) :
      (X ◁ e j) ≫ (β_ X Y).hom ≫ (β_ Y X).hom = X ◁ e j := by
    obtain ⟨g, hg⟩ := (label j).property
    have neutral := T.monodromy h hg
    rw [T.phase_unit, one_smul] at neutral
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left, ← Category.assoc, neutral, Category.id_comp]
  have split : ∑ j, (X ◁ p j) ≫ (X ◁ e j) = 𝟙 (X ⊗ Y) := by
    calc
      _ = ∑ j, X ◁ (p j ≫ e j) := by simp only [whiskerLeft_comp]
      _ = X ◁ (∑ j, p j ≫ e j) := (Functor.map_sum (tensorLeft X) _ _).symm
      _ = _ := by rw [total, whiskerLeft_id]
  calc
    _ = (∑ j, (X ◁ p j) ≫ (X ◁ e j)) ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
      rw [split, Category.id_comp]
    _ = (∑ j, (X ◁ p j) ≫ (X ◁ e j)) := by
      simp only [Preadditive.sum_comp, Category.assoc, summand]
    _ = _ := split

/-- The two possible structures of the neutral comparison component.
The super case records the two parity lines and their actual direct sums. -/
inductive NeutralNormalForm (T : G.Balanced) : Prop
  | even (copies : ∀ X, G.homogeneous X 1 → ∃ n, Nonempty (UnitCopies X n))
  | super (f : C) (simple : ScalarSimple f) (neutral : G.homogeneous f 1)
      (twist : T.twist.app f = -(𝟙 f)) (selfBraiding : (β_ f f).hom = -(𝟙 (f ⊗ f)))
      (split : ∀ X, G.homogeneous X 1 →
        ∃ n, Nonempty (FiniteDecomposition (fun b : Bool => if b then f else 𝟙_ C) X n))

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [LeftRigidCategory C] [BraidedCategory C] in
private theorem eq_zero_of_eq_neg {X Y : C} {i : X ⟶ Y} (neg : i = -i) : i = 0 := by
  have hneg : (2 : ℂ) • i = 0 := by rw [two_smul, ← neg_add_cancel i, ← neg]
  exact (smul_eq_zero.mp hneg).resolve_left (by norm_num)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A trivial-twist neutral object has a finite direct sum of unit copies. -/
theorem NeutralNormalForm.even_copies {T : G.Balanced} (N : G.NeutralNormalForm T)
    {X : C} (hX : G.homogeneous X 1) (twistX : T.twist.app X = 𝟙 X) :
    ∃ n, Nonempty (UnitCopies X n) := by
  cases N with
  | even copies => exact copies X hX
  | super f simple _ twistF _ split =>
    obtain ⟨n, ⟨D⟩⟩ := split X hX
    have noOdd (j : Fin n) : D.label j = false := by
      cases eq : D.label j with
      | false => rfl
      | true =>
        have iso : (if D.label j then f else 𝟙_ C) = f := by simp [eq]
        let i : f ⟶ X := (eqToHom iso.symm) ≫ D.into j
        let p : X ⟶ f := D.out j ≫ eqToHom iso
        have ip : i ≫ p = 𝟙 f := by
          dsimp [i, p]
          rw [Category.assoc, ← Category.assoc (D.into j), D.diagonal, Category.id_comp,
            eqToHom_trans, eqToHom_refl]
        have neg : i = -i := by
          simpa [i, twistX, twistF, Preadditive.neg_comp] using T.twist.naturality i
        have zi : i = 0 := eq_zero_of_eq_neg neg
        exact (simple.id_ne_zero (by simpa [zi] using ip.symm)).elim
    have unitObj (j : Fin n) : (if D.label j then f else 𝟙_ C) = 𝟙_ C := by simp [noOdd j]
    refine ⟨n, ⟨{
      into := fun j => eqToHom (unitObj j).symm ≫ D.into j
      out := fun j => D.out j ≫ eqToHom (unitObj j)
      diagonal := fun j => ?_
      offDiagonal := fun j k ne => ?_
      total := ?_ }⟩⟩
    · rw [Category.assoc, ← Category.assoc (D.into j), D.diagonal, Category.id_comp,
        eqToHom_trans, eqToHom_refl]
    · rw [Category.assoc, ← Category.assoc (D.into j), D.offDiagonal j k ne, Limits.zero_comp,
        Limits.comp_zero]
    · simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using D.total

/-- A scalar-simple dual square has trivial twist and is therefore the
unit when each even neutral object is a finite sum of units. -/
noncomputable def simpleTensorInverseOfEvenCopies (T : G.Balanced)
    (copies : ∀ X, G.homogeneous X 1 → T.twist.app X = 𝟙 X → ∃ n, Nonempty (UnitCopies X n)) {X : C}
    (hX : ScalarSimple X) : TensorInverse X := by
  let D : C := ᘁ X
  let g := G.gradeOf hX
  have hg : G.homogeneous X g := G.homogeneous_gradeOf hX
  have hD : G.homogeneous D g⁻¹ := G.leftDual hg
  have neutral : G.homogeneous (D ⊗ X) 1 := by
    simpa only [inv_mul_cancel] using G.tensor hD hg
  have scalarX := hX.scalar (T.twist.app X)
  have scalarD := (hX.ofExactPairing (D := D)).scalar (T.twist.app D)
  have even : T.twist.app (D ⊗ X) = 𝟙 _ :=
    dualSquare_twist_eq_id hX.id_ne_zero T.twist T.twist_unit (T.tensor_twist D X)
      scalarD.choose_spec scalarX.choose_spec (T.monodromy hD hg)
  let P := (copies _ neutral even).choose_spec.some
  let invIso := (unitCopies_dualSquare P hX.id_ne_zero hX.scalar).some
  exact ⟨D, β_ X D ≪≫ invIso, invIso⟩

/-- A structural simple has a tensor inverse given by its actual left dual. -/
noncomputable def simpleTensorInverse {T : G.Balanced} (N : G.NeutralNormalForm T) {X : C}
    (hX : ScalarSimple X) : TensorInverse X :=
  G.simpleTensorInverseOfEvenCopies T (fun _ => N.even_copies G) hX

/-- The tensor inverse of a simple object is its dual. -/
@[simp]
theorem simpleTensorInverse_inverse {T : G.Balanced} (N : G.NeutralNormalForm T) {X : C}
    (hX : ScalarSimple X) : (G.simpleTensorInverse N hX).inverse = ᘁ X := rfl

/-- The group of invertible labels inherits the structural grade. -/
noncomputable def labelGrade (unit : ScalarSimple (𝟙_ C)) : InvertibleLabel C →* Γ where
  toFun a := G.gradeOf (InvertibleLabel.scalarSimple_of_tensorInverse a.inverse unit)
  map_one' := G.gradeOf_eq _ (G.ofIso InvertibleLabel.unitIso G.unit)
  map_mul' a b := G.gradeOf_eq _ (G.ofIso (InvertibleLabel.tensorIso a b).symm
    (G.tensor (G.homogeneous_gradeOf _) (G.homogeneous_gradeOf _)))

omit [BraidedCategory C] in
/-- The grade map reads the grade of any label representative. -/
theorem labelGrade_eq_iff (unit : ScalarSimple (𝟙_ C)) (a : InvertibleLabel C) {g : Γ} :
    G.labelGrade unit a = g ↔ G.homogeneous a.obj g := by
  constructor
  · intro h
    rw [← h]
    exact G.homogeneous_gradeOf (InvertibleLabel.scalarSimple_of_tensorInverse a.inverse unit)
  · exact G.gradeOf_eq (InvertibleLabel.scalarSimple_of_tensorInverse a.inverse unit)

omit [BraidedCategory C] in
/-- The grade of an actual invertible object agrees with its label. -/
theorem labelGrade_ofTensorInverse (unit : ScalarSimple (𝟙_ C)) {X : C} (h : TensorInverse X)
    {g : Γ} (hg : G.homogeneous X g) : G.labelGrade unit (InvertibleLabel.ofTensorInverse h) = g :=
  (G.labelGrade_eq_iff unit (InvertibleLabel.ofTensorInverse h)).mpr
    (G.ofIso (InvertibleLabel.ofTensorInverseIso h).symm hg)

/-- A neutral fermion label with its tensor square, twist, self-braiding,
and transparency in the structural category. -/
structure NeutralFermion (T : G.Balanced) (unit : ScalarSimple (𝟙_ C))
    (f : InvertibleLabel C) : Prop where
  grade_one : G.labelGrade unit f = 1
  ne_one : f ≠ 1
  square : f ^ 2 = 1
  odd : T.twist.app f.obj = -(𝟙 f.obj)
  selfBraiding : (β_ f.obj f.obj).hom = -(𝟙 (f.obj ⊗ f.obj))
  transparent : ∀ Y : C, (β_ f.obj Y).hom ≫ (β_ Y f.obj).hom = 𝟙 _

/-- The neutral labels are the identity alone or the identity and one fermion. -/
def NeutralKernel (T : G.Balanced) (unit : ScalarSimple (𝟙_ C)) : Prop :=
  (∀ a, G.labelGrade unit a = 1 → a = 1) ∨
    ∃ f, G.NeutralFermion T unit f ∧ ∀ a, G.labelGrade unit a = 1 → a = 1 ∨ a = f

/-- The neutral comparison gives the exact kernel of the grading, including
the fermion structure in the super case. -/
theorem neutral_kernel {T : G.Balanced} (N : G.NeutralNormalForm T)
    (unit : ScalarSimple (𝟙_ C)) : G.NeutralKernel T unit := by
  cases N with
  | even copies =>
    left
    intro a ga
    obtain ⟨n, ⟨D⟩⟩ := copies a.obj ((G.labelGrade_eq_iff unit a).mp ga)
    have r : FiniteResolution (fun _ : Unit => 𝟙_ C) a.obj :=
      ⟨n, fun _ => (), D.out, D.into, D.total⟩
    have simple := InvertibleLabel.scalarSimple_of_tensorInverse a.inverse unit
    obtain ⟨_, i, p, split⟩ := simple.retract_of_resolution r
    let iso := simple.isoOfRetract unit i p split
    exact InvertibleLabel.eq_iff_iso.mpr ⟨iso ≪≫ InvertibleLabel.unitIso.symm⟩
  | super f simpleF neutralF twistF braidF split =>
    let inv := G.simpleTensorInverse (.super f simpleF neutralF twistF braidF split) simpleF
    let aF := InvertibleLabel.ofTensorInverse inv
    let isoF := InvertibleLabel.ofTensorInverseIso inv
    have gF : G.labelGrade unit aF = 1 := G.labelGrade_ofTensorInverse unit inv neutralF
    have odd : T.twist.app aF.obj = -(𝟙 aF.obj) := by
      apply (cancel_epi isoF.hom).mp
      rw [Preadditive.comp_neg, Category.comp_id]
      simpa only [Functor.id_obj, Functor.id_map, twistF, Preadditive.neg_comp,
        Category.id_comp] using T.twist.naturality isoF.hom
    have oddBraid : (β_ aF.obj aF.obj).hom = -(𝟙 (aF.obj ⊗ aF.obj)) := by
      apply (cancel_epi (isoF ⊗ᵢ isoF).hom).mp
      rw [Preadditive.comp_neg, Category.comp_id]
      simpa only [tensorIso_hom, braidF, Preadditive.neg_comp, Category.id_comp] using
        BraidedCategory.braiding_naturality isoF.hom isoF.hom
    have ne : aF ≠ 1 := by
      intro eq
      let iso : f ≅ 𝟙_ C := isoF ≪≫ eqToIso (congrArg InvertibleLabel.obj eq) ≪≫
        InvertibleLabel.unitIso
      have neg : iso.hom = -iso.hom := by
        simpa only [Functor.id_obj, Functor.id_map, twistF, T.twist_unit,
          Preadditive.neg_comp, Category.id_comp, Category.comp_id] using T.twist.naturality iso.hom
      exact simpleF.id_ne_zero (by simpa [eq_zero_of_eq_neg neg] using iso.hom_inv_id.symm)
    have labels : ∀ a, G.labelGrade unit a = 1 → a = 1 ∨ a = aF := by
      intro a ga
      obtain ⟨n, ⟨D⟩⟩ := split a.obj ((G.labelGrade_eq_iff unit a).mp ga)
      have simple := InvertibleLabel.scalarSimple_of_tensorInverse a.inverse unit
      obtain ⟨b, i, p, h⟩ := simple.retract_of_resolution D.resolution
      cases b with
      | false =>
        let iso := simple.isoOfRetract unit i p h
        exact Or.inl (InvertibleLabel.eq_iff_iso.mpr ⟨iso ≪≫ InvertibleLabel.unitIso.symm⟩)
      | true =>
        let iso := simple.isoOfRetract simpleF i p h
        exact Or.inr (InvertibleLabel.eq_iff_iso.mpr ⟨iso ≪≫ isoF⟩)
    have square : aF ^ 2 = 1 := by
      rw [pow_two]
      rcases labels (aF * aF) (by simp [gF]) with one | self
      · exact one
      · exact (ne (mul_right_cancel (self.trans (one_mul aF).symm))).elim
    right
    exact ⟨aF, ⟨gF, ne, square, odd, oddBraid,
      T.neutral_transparent G (G.ofIso isoF.symm neutralF)⟩, labels⟩

/-- The exact neutral kernel is finite and has at most two elements. -/
theorem finite_neutralKernel {T : G.Balanced} (N : G.NeutralNormalForm T)
    (unit : ScalarSimple (𝟙_ C)) : Finite (G.labelGrade unit).ker ∧
      Nat.card (G.labelGrade unit).ker ≤ 2 := by
  let test : (G.labelGrade unit).ker → Bool := fun a => if a.val = 1 then false else true
  have inj : Function.Injective test := by
    intro a b eq
    change (if a.val = 1 then false else true) = (if b.val = 1 then false else true) at eq
    apply Subtype.ext
    rcases G.neutral_kernel N unit with trivial | ⟨f, odd, labels⟩
    · exact (trivial a.val a.property).trans (trivial b.val b.property).symm
    · rcases labels a.val a.property with ha | ha <;> rcases labels b.val b.property with hb | hb
      · exact ha.trans hb.symm
      · rw [ha, hb, ite_eq_left rfl, ite_eq_right odd.ne_one] at eq
        exact Bool.noConfusion eq
      · rw [ha, hb, ite_eq_right odd.ne_one, ite_eq_left rfl] at eq
        exact Bool.noConfusion eq
      · exact ha.trans hb.symm
  exact ⟨Finite.of_injective test inj, by simpa using Nat.card_le_card_of_injective test inj⟩

/-- Structural semisimplicity expressed by actual direct sums of scalar simples. -/
def Semisimple : Prop := ∀ X : C,
  ∃ n, Nonempty (FiniteDecomposition (fun Y : {Y : C // ScalarSimple Y} => Y.val) X n)

/-- A nonzero object in each grade gives a surjective grade map. -/
theorem labelGrade_surjective {T : G.Balanced} (N : G.NeutralNormalForm T)
    (unit : ScalarSimple (𝟙_ C)) (semisimple : Semisimple (C := C))
    (support : ∀ g, ∃ X, G.homogeneous X g ∧ 𝟙 X ≠ 0) :
    Function.Surjective (G.labelGrade unit) := by
  intro g
  obtain ⟨X, hg, live⟩ := support g
  obtain ⟨n, ⟨D⟩⟩ := semisimple X
  let j : Fin n := ⟨0, D.length_pos live⟩
  have hom : G.homogeneous (D.label j).val g := G.retract (D.into j) (D.out j) (D.diagonal j) hg
  let inv := G.simpleTensorInverse N (D.label j).property
  exact ⟨InvertibleLabel.ofTensorInverse inv, G.labelGrade_ofTensorInverse unit inv hom⟩

/-- The group of simple labels is finite with at most twice the grade count. -/
theorem finiteLabelGroup_and_bound {T : G.Balanced} (N : G.NeutralNormalForm T)
    (unit : ScalarSimple (𝟙_ C)) [Finite Γ] (semisimple : Semisimple (C := C))
    (support : ∀ g, ∃ X, G.homogeneous X g ∧ 𝟙 X ≠ 0) :
    Finite (InvertibleLabel C) ∧ Nat.card (InvertibleLabel C) ≤ 2 * Nat.card Γ := by
  obtain ⟨finite, card⟩ := G.finite_neutralKernel N unit
  let _ := finite
  exact card_labels_le_twice_grade (G.labelGrade unit) (G.labelGrade_surjective N unit semisimple support) card

/-- Every structure object resolves through the actual invertible label representatives. -/
theorem finite_resolution {T : G.Balanced} (N : G.NeutralNormalForm T)
    (semisimple : Semisimple (C := C)) (X : C) :
    FiniteResolution (fun a : InvertibleLabel C => a.obj) X := by
  obtain ⟨n, ⟨D⟩⟩ := semisimple X
  exact D.resolution.of_label_iso
    (fun Y => InvertibleLabel.ofTensorInverse (G.simpleTensorInverse N Y.property))
    (fun Y => InvertibleLabel.ofTensorInverseIso (G.simpleTensorInverse N Y.property))

/-- Palette retracts of structural objects have finite resolutions through the images
of the invertible structural labels. -/
theorem palette_finiteResolution {T : G.Balanced} (N : G.NeutralNormalForm T)
    (semisimple : Semisimple (C := C)) {P : Type uP} [Category.{vP} P] [Preadditive P]
    (F : C ⥤ P) [F.Additive] (cover : ∀ W : P, ∃ (X : C) (i : W ⟶ F.obj X)
      (p : F.obj X ⟶ W), i ≫ p = 𝟙 W) (W : P) :
    FiniteResolution (fun a : InvertibleLabel C => F.obj a.obj) W := by
  obtain ⟨X, i, p, split⟩ := cover W
  exact ((G.finite_resolution N semisimple X).map F).ofRetract i p split

/-- Pointedness, the finite abelian label group, its grade map, and the resolutions
for the full palette, assembled from the structural hypotheses of Lemma 17.16. -/
theorem finitePointedPalette {T : G.Balanced} (N : G.NeutralNormalForm T)
    (unit : ScalarSimple (𝟙_ C)) [Finite Γ] (semisimple : Semisimple (C := C))
    (support : ∀ g, ∃ X, G.homogeneous X g ∧ 𝟙 X ≠ 0)
    {P : Type uP} [Category.{vP} P] [Preadditive P] (F : C ⥤ P) [F.Additive]
    (cover : ∀ W : P, ∃ (X : C) (i : W ⟶ F.obj X) (p : F.obj X ⟶ W), i ≫ p = 𝟙 W) :
    (∀ X : C, ScalarSimple X → Nonempty (TensorInverse X)) ∧
      Function.Surjective (G.labelGrade unit) ∧ G.NeutralKernel T unit ∧
      Finite (InvertibleLabel C) ∧ Nat.card (InvertibleLabel C) ≤ 2 * Nat.card Γ ∧
      ∀ W, FiniteResolution (fun a : InvertibleLabel C => F.obj a.obj) W := by
  obtain ⟨finite, card⟩ := G.finiteLabelGroup_and_bound N unit semisimple support
  exact ⟨fun _ h => ⟨G.simpleTensorInverse N h⟩, G.labelGrade_surjective N unit semisimple support,
    G.neutral_kernel N unit, finite, card, G.palette_finiteResolution N semisimple F cover⟩

end StructuralGrading
end SymPlGH.CompactOpening
