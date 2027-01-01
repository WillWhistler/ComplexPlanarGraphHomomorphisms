module

public import SymPlGH.Evaluation.Symmetric.CodeComponent
public import SymPlGH.Evaluation.Symmetric.GradeMonodromy

/-!
# The double crossing on a unit component is the bicharacter of the grades

Lemma 17.16: from the opened grades of the strand, the double
crossing is the scalar `z(a, b)` on `V_a V_b`; `z` is symmetric, `z(1, b) = 1`, and cabling
around `V_a V_b` and applying `√s μ_ab` gives `z(ab, c) = z(a, c) z(b, c)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

variable (Φ) in
/-- A word of strands as a range. -/
def wordRange (W : Word Unit) : Φ.Ranges :=
  ⟨(toKaroubi (Obj F₁)).obj ⟨W⟩, (Obj.complexDagger F₁).adjoint_id _⟩

variable (Φ) in
/-- The range of a word of two words is the tensor product of their ranges. -/
def wordTensorHom (A B : Word Unit) : wordRange Φ (.tensor A B) ⟶ wordRange Φ A ⊗ wordRange Φ B :=
  ObjectProperty.homMk ⟨𝟙 _, by
    change 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _
    rw [tensorHom_id, id_whiskerRight, Category.id_comp, Category.id_comp]⟩

variable (Φ) in
/-- The inverse comparison. -/
def wordTensorInv (A B : Word Unit) : wordRange Φ A ⊗ wordRange Φ B ⟶ wordRange Φ (.tensor A B) :=
  ObjectProperty.homMk ⟨𝟙 _, by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    rw [tensorHom_id, id_whiskerRight, Category.id_comp, Category.id_comp]⟩

/-- The word range of the empty word is the unit. -/
theorem wordRange_empty : wordRange Φ .empty = 𝟙_ Φ.Ranges := rfl

/-- The word tensorator followed by its inverse is the identity. -/
theorem wordTensor_hom_inv (A B : Word Unit) :
    wordTensorHom Φ A B ≫ wordTensorInv Φ A B = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (Category.id_comp _))

variable (Φ) in
/-- A range is a retract of its word: the inclusion. -/
def rangeIncl (X : Φ.Ranges) : X ⟶ wordRange Φ X.obj.X.word :=
  ObjectProperty.homMk ⟨X.obj.p, by
    change X.obj.p ≫ X.obj.p ≫ 𝟙 _ = X.obj.p
    rw [Category.comp_id, X.obj.idem]⟩

variable (Φ) in
/-- A range is a retract of its word: the projection. -/
def rangeProj (X : Φ.Ranges) : wordRange Φ X.obj.X.word ⟶ X :=
  ObjectProperty.homMk ⟨X.obj.p, by
    change 𝟙 _ ≫ X.obj.p ≫ X.obj.p = X.obj.p
    rw [Category.id_comp, X.obj.idem]⟩

/-- The range inclusion followed by the projection is the identity. -/
theorem range_retract (X : Φ.Ranges) : rangeIncl Φ X ≫ rangeProj Φ X = 𝟙 X :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ X.obj.idem)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided

variable {χ : K.ComponentDatum}

attribute [local instance] component_congruence

attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear

variable (G : K.OpenedGrades χ)

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

namespace OpenedGrades

/-- The strand on the component. -/
abbrev V : K.Component χ := (toComponent χ).obj K.openedStrand

/-- The grade projectors of the strand. -/
abbrev P (a : G.Γ) : V (K := K) (χ := χ) ⟶ V := (G.grades.projection a).app V

/-- The strand blocks of the double crossing. -/
theorem strandBlock (a b : G.Γ) : Block G.grades V V a b (G.z a b) := G.monodromy a b

omit G in
/-- The unit of a unit component is live: the character reads `1` on it. -/
theorem unit_live : 𝟙 (𝟙_ (K.Component χ)) ≠ 0 := fun h =>
  component_unit_ne_zero χ h

/-- The dimension `d` is nonzero. -/
theorem d_ne_zero : (G.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.d_pos.ne'

/-- Every grade block of the strand is nonzero. -/
theorem P_ne_zero (a : G.Γ) : G.P a ≠ 0 := by
  intro zero
  have c := G.closure a
  change K.inComponent χ (strandCup Φ) ≫ (G.P a ▷ V) ≫ _ = _ at c
  rw [zero, MonoidalPreadditive.zero_whiskerRight] at c
  have c' : (G.d : ℂ) • 𝟙 _ = 0 := c.symm.trans
    ((congrArg (fun t => K.inComponent χ (strandCup Φ) ≫ t) Limits.zero_comp).trans Limits.comp_zero)
  exact unit_live (K := K) (χ := χ) ((smul_eq_zero.mp c').resolve_left G.d_ne_zero)

/-- Two grade blocks of the strand have a nonzero tensor product. -/
theorem live (a b : G.Γ) : G.P a ⊗ₘ G.P b ≠ 0 :=
  tensor_ne_zero_of_closure (K.inComponent χ (strandCup Φ))
    ((K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ))) G.d_ne_zero (G.closure b)
    (G.P_ne_zero a)

/-- `z(ab, c) = z(a, c) z(b, c)` (Lemma 17.16). -/
theorem bichar_left (a b c : G.Γ) : G.z (a * b) c = G.z a c * G.z b c := by
  let μ := (K.componentDagger χ).adjoint (K.inComponent χ (strandCopy Φ G.copy_mem))
  let g := (G.P a ⊗ₘ G.P b) ≫ μ
  refine block_mul_left G.grades G.z G.strandBlock μ ((Fintype.card G.Γ : ℂ) • (K.componentDagger χ).adjoint g)
    ?_ (G.live (a * b) c)
  rw [Linear.smul_comp]
  exact G.coisometry a b

/-- `z` is symmetric (Lemma 17.16). -/
theorem z_symm (a b : G.Γ) : G.z a b = G.z b a :=
  block_symm G.grades (G.strandBlock a b) (G.strandBlock b a) (G.live a b)

/-- `z(1, b) = 1` (Lemma 17.16). -/
theorem z_one_left (b : G.Γ) : G.z 1 b = 1 := by
  have h := G.bichar_left 1 1 b
  rw [one_mul] at h
  have ne := block_ne_zero G.grades (G.strandBlock 1 b) (G.live 1 b)
  have : G.z 1 b * (G.z 1 b - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ne)

omit G in
/-- The double crossing with the unit is the identity. -/
theorem monodromy_unit_left (Y : K.Component χ) :
    (β_ (𝟙_ (K.Component χ)) Y).hom ≫ (β_ Y (𝟙_ (K.Component χ))).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

omit G in
/-- The monodromy with the unit is trivial. -/
theorem monodromy_unit_right (X : K.Component χ) :
    (β_ X (𝟙_ (K.Component χ))).hom ≫ (β_ (𝟙_ (K.Component χ)) X).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

/-- The grade projectors of the unit. -/
theorem P_unit (g : G.Γ) :
    (G.grades.projection g).app (𝟙_ (K.Component χ)) = if g = 1 then 𝟙 _ else 0 := by
  split_ifs with h
  · subst h
    exact G.grades.unit
  · rw [← Category.comp_id ((G.grades.projection g).app _), ← G.grades.unit]
    exact G.grades.orthogonal _ h

/-- `z(a, bc) = z(a, b) z(a, c)`. -/
theorem bichar_right (a b c : G.Γ) : G.z a (b * c) = G.z a b * G.z a c := by
  rw [G.z_symm, G.bichar_left, G.z_symm b, G.z_symm c]

/-- The block of the unit with any object. -/
theorem block_unit_left (Y : K.Component χ) (g h : G.Γ) :
    Block G.grades (𝟙_ (K.Component χ)) Y g h (G.z g h) := by
  unfold Block
  rw [G.P_unit, monodromy_unit_left]
  refine (Category.comp_id _).trans ?_
  split_ifs with hg
  · subst hg
    rw [G.z_one_left, one_smul]
  · exact (MonoidalPreadditive.zero_tensor _).trans
      ((congrArg (G.z g h • ·) (MonoidalPreadditive.zero_tensor _)).trans (smul_zero _)).symm

/-- Every object and the unit form a monodromy block for all grades `g`, `h`, with scalar `G.z g
    h`. -/
theorem block_unit_right (X : K.Component χ) (g h : G.Γ) :
    Block G.grades X (𝟙_ (K.Component χ)) g h (G.z g h) := by
  unfold Block
  rw [G.P_unit, monodromy_unit_right]
  refine (Category.comp_id _).trans ?_
  split_ifs with hh
  · subst hh
    rw [G.z_symm, G.z_one_left, one_smul]
  · exact (MonoidalPreadditive.tensor_zero _).trans
      ((congrArg (G.z g h • ·) (MonoidalPreadditive.tensor_zero _)).trans (smul_zero _)).symm

/-- A word of strands on the component. -/
abbrev wordObj (W : Word Unit) : K.Component χ := (toComponent χ).obj (wordRange Φ W)

omit G in
/-- Passing to the component preserves composition. -/
theorem inComponent_comp {X Y Z : Φ.Ranges} (f : X ⟶ Y) (g : Y ⟶ Z) :
    K.inComponent χ f ≫ K.inComponent χ g = K.inComponent χ (f ≫ g) :=
  ((toComponent χ).map_comp _ _).symm.trans
    (congrArg (toComponent χ).map ((CompactOpening.inclusion (centralImage K.J) K.fib).map_comp f g).symm)

omit G in
/-- Passing to the component preserves identities. -/
theorem inComponent_id (X : Φ.Ranges) : K.inComponent χ (𝟙 X) = 𝟙 _ :=
  (congrArg (toComponent χ).map ((CompactOpening.inclusion (centralImage K.J) K.fib).map_id X)).trans
    ((toComponent χ).map_id _)

/-- The strand and every word object form a monodromy block for all grades `g`, `h`, with scalar
    `G.z g h`. -/
theorem block_strand_word : ∀ (W : Word Unit) (g h : G.Γ),
    Block G.grades V (wordObj (K := K) (χ := χ) W) g h (G.z g h)
  | .empty, g, h => by
    have e : wordObj (K := K) (χ := χ) .empty = 𝟙_ (K.Component χ) := by
      change (toComponent χ).obj (wordRange Φ .empty) = (toComponent χ).obj (𝟙_ Φ.Ranges)
      rw [wordRange_empty]
    rw [e]
    exact G.block_unit_right V g h
  | .letter (), g, h => G.strandBlock g h
  | .tensor A B, g, h =>
    block_of_retract G.grades (𝟙 V) (𝟙 V) (K.inComponent χ (wordTensorHom Φ A B))
      (K.inComponent χ (wordTensorInv Φ A B)) (Category.id_comp _)
      (by rw [inComponent_comp, wordTensor_hom_inv, inComponent_id])
      (block_tensor_right G.grades G.z G.bichar_right (block_strand_word A)
        (block_strand_word B) g h)

/-- Any two word objects form a monodromy block for all grades `g`, `h`, with scalar `G.z g h`. -/
theorem block_word_word : ∀ (W W' : Word Unit) (g h : G.Γ),
    Block G.grades (wordObj (K := K) (χ := χ) W) (wordObj W') g h (G.z g h)
  | .empty, W', g, h => by
    have e : wordObj (K := K) (χ := χ) .empty = 𝟙_ (K.Component χ) := by
      change (toComponent χ).obj (wordRange Φ .empty) = (toComponent χ).obj (𝟙_ Φ.Ranges)
      rw [wordRange_empty]
    rw [e]
    exact G.block_unit_left _ g h
  | .letter (), W', g, h => G.block_strand_word W' g h
  | .tensor A B, W', g, h =>
    block_of_retract G.grades (K.inComponent χ (wordTensorHom Φ A B))
      (K.inComponent χ (wordTensorInv Φ A B)) (𝟙 _) (𝟙 _)
      (by rw [inComponent_comp, wordTensor_hom_inv, inComponent_id]) (Category.id_comp _)
      (block_tensor_left G.grades G.z G.bichar_left (fun a b => block_word_word A W' a b)
        (fun a b => block_word_word B W' a b) g h)

/-- Every pair of objects of the component has scalar blocks `z(g, h)`. -/
theorem block_all (X Y : K.Component χ) (g h : G.Γ) : Block G.grades X Y g h (G.z g h) :=
  block_of_retract G.grades (K.inComponent χ (rangeIncl Φ X.as)) (K.inComponent χ (rangeProj Φ X.as))
    (K.inComponent χ (rangeIncl Φ Y.as)) (K.inComponent χ (rangeProj Φ Y.as))
    ((inComponent_comp _ _).trans ((congrArg _ (range_retract _)).trans (inComponent_id _)))
    ((inComponent_comp _ _).trans ((congrArg _ (range_retract _)).trans (inComponent_id _)))
    (G.block_word_word _ _ g h)

/-- **The double crossing is the bicharacter of the grades** (Section 17). -/
theorem monodromy_formula (X Y : K.Component χ) :
    (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ g, ∑ h, G.z g h • ((G.grades.projection g).app X ⊗ₘ (G.grades.projection h).app Y) :=
  monodromy_of_blocks G.grades G.z (G.block_all X Y)

end OpenedGrades

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
