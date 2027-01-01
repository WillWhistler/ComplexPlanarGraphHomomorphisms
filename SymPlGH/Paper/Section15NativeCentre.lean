module

public import SymPlGH.Evaluation.Odd.Record.FineCutScales
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCentre
public import SymPlGH.Evaluation.Odd.Structure.CentreCode
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRangeBimodules
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsCentreFacts
public import SymPlGH.Core.SuccessivePassageMatrixPlacement
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Core.Matrix.MatrixPassageNaturality
public import SymPlGH.Core.SuccessiveCarrierPassage
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Evaluation.Odd.Fine.NaturalLetter
public import SymPlGH.Evaluation.Odd.Fine.UnitLetter
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutPassMaps
public import SymPlGH.Evaluation.Odd.Fine.CutCentreComm
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJFine

@[expose] public section

attribute [local simp] Function.swap

/-!
# The native centre of the vacuum of a fine cut, numbered without a basis

At a component `c` of the fine opening, the vacuum of the cut is written on the native coordinates of the host,
a label of each fine strand: its projection, product, unit and self-passage are the carrier maps of the library
(`natE`, `natMul`, `natUnit`, `natSelf`), and its centre projection `Z = sepMorW m η s` is `natZ`. Every law of the
vacuum holds for them (`natRC`, a range vacuum with its centre projection of the finite coordinate spaces), the
opening at the cut being faithful.

* Generic: a range vacuum split along an isometry onto its range is a vacuum on the source of the isometry
  (`splitCentreOf`); a passage compressed along an isometry onto a range it keeps keeps unitarity, naturality and
  cables (`compressPass`, `compress_natural`, `compress_cable`, `compress_passed`, `compress_cablePass'`).
* The centre: the vacuum on its own coordinates (`vacCentre`), the code of its centre (`centreCodeOf`), and the
  centre on its own coordinates `Fin (zDim c)` (`centreVac`), with the isometry `zEmb` onto the range of `natZ`.
  As matrices: `zMul`, `zUnit`, `zSelf` (`zMul_eq`, `zUnit_eq`, `zSelf_eq`): a special dagger Frobenius algebra
  (`z_laws`), braided commutative (`zMul_zSelf`), with a unitary involutive self-adjoint self-passage satisfying the
  Yang–Baxter relation and natural for the coproduct and the unit. No basis of `Fin (zDim c)` is claimed to be
  copied.
* The passages: of the centre through each fine strand (`zStrand`) and of the fine reference through the centre
  (`zRef`), the compressions of the native passages of the host, with their naturality, unit and braid laws.
* `natUnit_normSq`: the squared norm of the native vacuum unit is `|Lab_R| |Lab_L| / (s_R s_L)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Kronecker

/-! ### A range vacuum split along an isometry onto its range -/

section Split

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

theorem adjoint_tensorHom_split {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') :
    D.adjoint (f ⊗ₘ g) = D.adjoint f ⊗ₘ D.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft]
  exact (MonoidalCategory.tensorHom_def' _ _).symm

/-! #### Pushing maps of the tensor legs to the left -/

@[reassoc]
theorem push_whiskerRight {A' B' A B : C} {f' : A' ⟶ B'} {f : A ⟶ B} {a : A' ⟶ A} {b : B' ⟶ B}
    (h : f' ≫ b = a ≫ f) {W W' : C} (i : W' ⟶ W) :
    (f' ▷ W') ≫ (b ⊗ₘ i) = (a ⊗ₘ i) ≫ (f ▷ W) := by
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, h, Category.id_comp, Category.comp_id]

@[reassoc]
theorem push_whiskerLeft {A' B' A B : C} {f' : A' ⟶ B'} {f : A ⟶ B} {a : A' ⟶ A} {b : B' ⟶ B}
    (h : f' ≫ b = a ≫ f) {W W' : C} (i : W' ⟶ W) :
    (W' ◁ f') ≫ (i ⊗ₘ b) = (i ⊗ₘ a) ≫ (W ◁ f) := by
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, h, Category.id_comp, Category.comp_id]

@[reassoc]
theorem push_tensorHom {A' B' A B E' F' E F : C} {f' : A' ⟶ B'} {f : A ⟶ B} {a : A' ⟶ A} {b : B' ⟶ B}
    {g' : E' ⟶ F'} {g : E ⟶ F} {a' : E' ⟶ E} {b' : F' ⟶ F}
    (h : f' ≫ b = a ≫ f) (h' : g' ≫ b' = a' ≫ g) :
    (f' ⊗ₘ g') ≫ (b ⊗ₘ b') = (a ⊗ₘ a') ≫ (f ⊗ₘ g) := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, h']

@[reassoc]
theorem push_assoc {A' B' E' A B E : C} (a : A' ⟶ A) (b : B' ⟶ B) (e : E' ⟶ E) :
    (α_ A' B' E').hom ≫ (a ⊗ₘ (b ⊗ₘ e)) = ((a ⊗ₘ b) ⊗ₘ e) ≫ (α_ A B E).hom :=
  (MonoidalCategory.associator_naturality a b e).symm

@[reassoc]
theorem push_assoc_inv {A' B' E' A B E : C} (a : A' ⟶ A) (b : B' ⟶ B) (e : E' ⟶ E) :
    (α_ A' B' E').inv ≫ ((a ⊗ₘ b) ⊗ₘ e) = (a ⊗ₘ (b ⊗ₘ e)) ≫ (α_ A B E).inv :=
  (MonoidalCategory.associator_inv_naturality a b e).symm

@[reassoc]
theorem push_leftUnitor_inv {A' A : C} (a : A' ⟶ A) :
    (λ_ A').inv ≫ (𝟙 (𝟙_ C) ⊗ₘ a) = a ≫ (λ_ A).inv := by
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_inv_naturality]

@[reassoc]
theorem push_rightUnitor_inv {A' A : C} (a : A' ⟶ A) :
    (ρ_ A').inv ≫ (a ⊗ₘ 𝟙 (𝟙_ C)) = a ≫ (ρ_ A).inv := by
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_inv_naturality]

variable {Hh Xo : C} (B : RangePassage D Hh) (ι : Xo ⟶ Hh)

/-- **The product of a range vacuum on an isometry onto its range**: `(ι ⊗ ι) m ι^*`. -/
def splitMulOf : Xo ⊗ Xo ⟶ Xo := (ι ⊗ₘ ι) ≫ B.mul ≫ D.adjoint ι

/-- **The unit of a range vacuum on an isometry onto its range**: `η ι^*`. -/
def splitUnitOf : 𝟙_ C ⟶ Xo := B.unit ≫ D.adjoint ι

/-- **The self-passage of a range vacuum on an isometry onto its range**: `(ι ⊗ ι) s (ι^* ⊗ ι^*)`. -/
def splitSelfOf : Xo ⊗ Xo ⟶ Xo ⊗ Xo := (ι ⊗ₘ ι) ≫ B.self ≫ (D.adjoint ι ⊗ₘ D.adjoint ι)

variable (iso : ι ≫ D.adjoint ι = 𝟙 Xo) (proj : D.adjoint ι ≫ ι = B.e)
include iso proj

theorem split_ι_e : ι ≫ B.e = ι := by rw [← proj, ← Category.assoc, iso, Category.id_comp]

theorem split_e_adj : B.e ≫ D.adjoint ι = D.adjoint ι := by
  have h := congrArg D.adjoint (split_ι_e B ι iso proj)
  rwa [D.adjoint_comp, B.e_adj] at h

omit proj in
theorem split_cancel {W : C} {f g : W ⟶ Xo} (e : f ≫ ι = g ≫ ι) : f = g := by
  calc f = f ≫ ι ≫ D.adjoint ι := by rw [iso, Category.comp_id]
    _ = (g ≫ ι) ≫ D.adjoint ι := by rw [← Category.assoc, e]
    _ = g := by rw [Category.assoc, iso, Category.comp_id]

omit proj in
theorem split_cancel₂ {W : C} {f g : W ⟶ Xo ⊗ Xo} (e : f ≫ (ι ⊗ₘ ι) = g ≫ (ι ⊗ₘ ι)) : f = g := by
  have i2 : (ι ⊗ₘ ι) ≫ (D.adjoint ι ⊗ₘ D.adjoint ι) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, iso, MonoidalCategory.id_tensorHom_id]
  calc f = f ≫ (ι ⊗ₘ ι) ≫ (D.adjoint ι ⊗ₘ D.adjoint ι) := by rw [i2, Category.comp_id]
    _ = (g ≫ (ι ⊗ₘ ι)) ≫ (D.adjoint ι ⊗ₘ D.adjoint ι) := by rw [← Category.assoc, e]
    _ = g := by rw [Category.assoc, i2, Category.comp_id]

omit proj in
theorem split_cancel₃ {W : C} {f g : W ⟶ Xo ⊗ (Xo ⊗ Xo)} (e : f ≫ (ι ⊗ₘ (ι ⊗ₘ ι)) = g ≫ (ι ⊗ₘ (ι ⊗ₘ ι))) :
    f = g := by
  have i3 : (ι ⊗ₘ (ι ⊗ₘ ι)) ≫ (D.adjoint ι ⊗ₘ (D.adjoint ι ⊗ₘ D.adjoint ι)) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, iso, MonoidalCategory.id_tensorHom_id,
      MonoidalCategory.id_tensorHom_id]
  calc f = f ≫ (ι ⊗ₘ (ι ⊗ₘ ι)) ≫ (D.adjoint ι ⊗ₘ (D.adjoint ι ⊗ₘ D.adjoint ι)) := by rw [i3, Category.comp_id]
    _ = (g ≫ (ι ⊗ₘ (ι ⊗ₘ ι))) ≫ (D.adjoint ι ⊗ₘ (D.adjoint ι ⊗ₘ D.adjoint ι)) := by rw [← Category.assoc, e]
    _ = g := by rw [Category.assoc, i3, Category.comp_id]

theorem splitMul_ι : splitMulOf B ι ≫ ι = (ι ⊗ₘ ι) ≫ B.mul := by
  unfold splitMulOf
  rw [Category.assoc, Category.assoc, proj, B.mul_proj]

theorem splitUnit_ι : splitUnitOf B ι ≫ ι = 𝟙 (𝟙_ C) ≫ B.unit := by
  unfold splitUnitOf
  rw [Category.assoc, proj, B.unit_supp, Category.id_comp]

theorem splitSelf_ι : splitSelfOf B ι ≫ (ι ⊗ₘ ι) = (ι ⊗ₘ ι) ≫ B.self := by
  unfold splitSelfOf
  rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, proj, B.self_tensor]

theorem adjoint_splitMul_ι : D.adjoint (splitMulOf B ι) ≫ (ι ⊗ₘ ι) = ι ≫ D.adjoint B.mul := by
  unfold splitMulOf
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, adjoint_tensorHom_split, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom, proj, B.adjoint_mul_tensor]

theorem adjoint_splitSelf : D.adjoint (splitSelfOf B ι) = splitSelfOf B ι := by
  unfold splitSelfOf
  rw [D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom_split, adjoint_tensorHom_split, D.adjoint_adjoint,
    B.self_adjoint, Category.assoc]

theorem split_mul_assoc : (splitMulOf B ι ▷ Xo) ≫ splitMulOf B ι =
    (α_ Xo Xo Xo).hom ≫ (Xo ◁ splitMulOf B ι) ≫ splitMulOf B ι := by
  have hm := splitMul_ι B ι iso proj
  apply split_cancel ι iso
  simp only [Category.assoc, hm, push_whiskerRight_assoc hm, push_whiskerLeft_assoc hm, push_assoc_assoc]
  rw [B.mul_assoc]

theorem split_unit_mul : (λ_ Xo).inv ≫ (splitUnitOf B ι ▷ Xo) ≫ splitMulOf B ι = 𝟙 Xo := by
  have hm := splitMul_ι B ι iso proj
  have hu := splitUnit_ι B ι iso proj
  apply split_cancel ι iso
  simp only [Category.assoc, hm, push_whiskerRight_assoc hu, push_leftUnitor_inv_assoc]
  rw [B.unit_mul, split_ι_e B ι iso proj, Category.id_comp]

theorem split_mul_unit : (ρ_ Xo).inv ≫ (Xo ◁ splitUnitOf B ι) ≫ splitMulOf B ι = 𝟙 Xo := by
  have hm := splitMul_ι B ι iso proj
  have hu := splitUnit_ι B ι iso proj
  apply split_cancel ι iso
  simp only [Category.assoc, hm, push_whiskerLeft_assoc hu, push_rightUnitor_inv_assoc]
  rw [B.mul_unit, split_ι_e B ι iso proj, Category.id_comp]

theorem split_special : D.adjoint (splitMulOf B ι) ≫ splitMulOf B ι = 𝟙 Xo := by
  have hm := splitMul_ι B ι iso proj
  apply split_cancel ι iso
  rw [Category.assoc, hm, reassoc_of% (adjoint_splitMul_ι B ι iso proj), B.special, split_ι_e B ι iso proj,
    Category.id_comp]

theorem split_frobenius : (Xo ◁ D.adjoint (splitMulOf B ι)) ≫ (α_ Xo Xo Xo).inv ≫ (splitMulOf B ι ▷ Xo) =
    splitMulOf B ι ≫ D.adjoint (splitMulOf B ι) := by
  have hm := splitMul_ι B ι iso proj
  have ha := adjoint_splitMul_ι B ι iso proj
  apply split_cancel₂ ι iso
  have hr : (splitMulOf B ι ▷ Xo) ≫ (ι ⊗ₘ ι) = ((ι ⊗ₘ ι) ⊗ₘ ι) ≫ (B.mul ▷ Hh) := push_whiskerRight hm ι
  have hl : (Xo ◁ D.adjoint (splitMulOf B ι)) ≫ (ι ⊗ₘ (ι ⊗ₘ ι)) = (ι ⊗ₘ ι) ≫ (Hh ◁ D.adjoint B.mul) :=
    push_whiskerLeft ha ι
  simp only [Category.assoc, hr, push_assoc_inv_assoc, reassoc_of% hl, ha, reassoc_of% hm]
  rw [B.frobenius]

/-- **The Frobenius algebra of a range vacuum on an isometry onto its range.** -/
def splitAlgebraOf : FrobeniusAlgebra D where
  obj := Xo
  mul := splitMulOf B ι
  unit := splitUnitOf B ι
  mul_assoc := split_mul_assoc B ι iso proj
  unit_mul := split_unit_mul B ι iso proj
  mul_unit := split_mul_unit B ι iso proj
  special := split_special B ι iso proj
  frobenius := split_frobenius B ι iso proj

theorem split_self_unitary : splitSelfOf B ι ≫ D.adjoint (splitSelfOf B ι) = 𝟙 (Xo ⊗ Xo) := by
  rw [adjoint_splitSelf B ι iso proj]
  apply split_cancel₂ ι iso
  have hs := splitSelf_ι B ι iso proj
  have hu : B.self ≫ B.self = B.e ⊗ₘ B.e := by
    have h := B.self_unitary
    rwa [B.self_adjoint] at h
  rw [Category.assoc, hs, reassoc_of% hs, hu, Category.id_comp, tensorHom_comp_tensorHom, split_ι_e B ι iso proj]

/-- **The self-passage of the range vacuum on the isometry.** -/
def splitPassageOf : Passage D Xo Xo where
  map := splitSelfOf B ι
  unitary_left := split_self_unitary B ι iso proj
  unitary_right := by
    have h := split_self_unitary B ι iso proj
    rw [adjoint_splitSelf B ι iso proj] at h ⊢
    exact h

theorem split_self_mul : (splitMulOf B ι ▷ Xo) ≫ splitSelfOf B ι =
    (α_ Xo Xo Xo).hom ≫ (Xo ◁ splitSelfOf B ι) ≫ (α_ Xo Xo Xo).inv ≫ (splitSelfOf B ι ▷ Xo) ≫
      (α_ Xo Xo Xo).hom ≫ (Xo ◁ splitMulOf B ι) := by
  have hm := splitMul_ι B ι iso proj
  have hs := splitSelf_ι B ι iso proj
  apply split_cancel₂ ι iso
  have e1 : (splitMulOf B ι ▷ Xo) ≫ (ι ⊗ₘ ι) = ((ι ⊗ₘ ι) ⊗ₘ ι) ≫ (B.mul ▷ Hh) := push_whiskerRight hm ι
  have e2 : (Xo ◁ splitMulOf B ι) ≫ (ι ⊗ₘ ι) = (ι ⊗ₘ (ι ⊗ₘ ι)) ≫ (Hh ◁ B.mul) := push_whiskerLeft hm ι
  have e3 : (splitSelfOf B ι ▷ Xo) ≫ ((ι ⊗ₘ ι) ⊗ₘ ι) = ((ι ⊗ₘ ι) ⊗ₘ ι) ≫ (B.self ▷ Hh) := push_whiskerRight hs ι
  have e4 : (Xo ◁ splitSelfOf B ι) ≫ (ι ⊗ₘ (ι ⊗ₘ ι)) = (ι ⊗ₘ (ι ⊗ₘ ι)) ≫ (Hh ◁ B.self) := push_whiskerLeft hs ι
  simp only [Category.assoc, hs, reassoc_of% e1, e2, push_assoc_assoc, reassoc_of% e3, push_assoc_inv_assoc,
    reassoc_of% e4]
  rw [B.self_mul]

theorem split_self_unit : (λ_ Xo).inv ≫ (splitUnitOf B ι ▷ Xo) ≫ splitSelfOf B ι =
    (ρ_ Xo).inv ≫ (Xo ◁ splitUnitOf B ι) := by
  have hu := splitUnit_ι B ι iso proj
  have hs := splitSelf_ι B ι iso proj
  apply split_cancel₂ ι iso
  simp only [Category.assoc, hs, push_whiskerRight_assoc hu, push_leftUnitor_inv_assoc, push_whiskerLeft hu,
    push_rightUnitor_inv_assoc]
  rw [B.self_unit, reassoc_of% (split_ι_e B ι iso proj)]

theorem split_self_braid : (splitSelfOf B ι ▷ Xo) ≫ (α_ Xo Xo Xo).hom ≫ (Xo ◁ splitSelfOf B ι) ≫
      (α_ Xo Xo Xo).inv ≫ (splitSelfOf B ι ▷ Xo) ≫ (α_ Xo Xo Xo).hom =
    (α_ Xo Xo Xo).hom ≫ (Xo ◁ splitSelfOf B ι) ≫ (α_ Xo Xo Xo).inv ≫ (splitSelfOf B ι ▷ Xo) ≫
      (α_ Xo Xo Xo).hom ≫ (Xo ◁ splitSelfOf B ι) := by
  have hs := splitSelf_ι B ι iso proj
  apply split_cancel₃ ι iso
  have e3 : (splitSelfOf B ι ▷ Xo) ≫ ((ι ⊗ₘ ι) ⊗ₘ ι) = ((ι ⊗ₘ ι) ⊗ₘ ι) ≫ (B.self ▷ Hh) := push_whiskerRight hs ι
  have e4 : (Xo ◁ splitSelfOf B ι) ≫ (ι ⊗ₘ (ι ⊗ₘ ι)) = (ι ⊗ₘ (ι ⊗ₘ ι)) ≫ (Hh ◁ B.self) := push_whiskerLeft hs ι
  simp only [Category.assoc, e4, push_assoc, push_assoc_assoc, reassoc_of% e3, push_assoc_inv_assoc, reassoc_of% e4]
  rw [B.self_braid]

/-- **A range vacuum on an isometry onto its range** is a vacuum passage on the source of the isometry. -/
def splitVacuumOf : VacuumPassage D where
  toFrobeniusAlgebra := splitAlgebraOf B ι iso proj
  self := splitPassageOf B ι iso proj
  self_adjoint := adjoint_splitSelf B ι iso proj
  self_mul := split_self_mul B ι iso proj
  self_unit := split_self_unit B ι iso proj
  self_braid := split_self_braid B ι iso proj

theorem split_sepMorW_ι : sepMorW D (splitMulOf B ι) (splitUnitOf B ι) (splitSelfOf B ι) ≫ ι =
    ι ≫ sepMorW D B.mul B.unit B.self := by
  have hm := splitMul_ι B ι iso proj
  have hs := splitSelf_ι B ι iso proj
  have ha := adjoint_splitMul_ι B ι iso proj
  have hua : (splitUnitOf B ι ≫ D.adjoint (splitMulOf B ι)) ≫ (ι ⊗ₘ ι) = 𝟙 (𝟙_ C) ≫ (B.unit ≫ D.adjoint B.mul) := by
    unfold splitUnitOf
    rw [Category.assoc, Category.assoc, ha, ← Category.assoc (D.adjoint ι), proj, ← Category.assoc, B.unit_supp,
      Category.id_comp]
  have hsm : (splitSelfOf B ι ≫ splitMulOf B ι) ≫ ι = (ι ⊗ₘ ι) ≫ (B.self ≫ B.mul) := by
    rw [Category.assoc, hm, reassoc_of% hs]
  unfold sepMorW
  simp only [Category.assoc, hm, push_whiskerLeft_assoc hsm, push_assoc_assoc, push_whiskerRight_assoc hua,
    push_leftUnitor_inv_assoc]

theorem split_sepMorW : sepMorW D (splitMulOf B ι) (splitUnitOf B ι) (splitSelfOf B ι) =
    ι ≫ sepMorW D B.mul B.unit B.self ≫ D.adjoint ι := by
  apply split_cancel ι iso
  rw [split_sepMorW_ι B ι iso proj, Category.assoc, Category.assoc, proj, B.sepMorW_proj]

/-- A braided commutative range vacuum splits to a braided commutative vacuum. -/
theorem split_comm (hc : B.self ≫ B.mul = B.mul) : splitSelfOf B ι ≫ splitMulOf B ι = splitMulOf B ι := by
  apply split_cancel ι iso
  simp only [Category.assoc, splitMul_ι B ι iso proj, reassoc_of% (splitSelf_ι B ι iso proj)]
  rw [hc]

end Split

section SplitCentre

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

variable {Hh Xo : C} (B : RangeCentre D Hh) (ι : Xo ⟶ Hh) (iso : ι ≫ D.adjoint ι = 𝟙 Xo)
  (proj : D.adjoint ι ≫ ι = B.e)
include iso proj

theorem split_centre_adjoint :
    D.adjoint (sepMorW D (splitMulOf B.toRangePassage ι) (splitUnitOf B.toRangePassage ι)
      (splitSelfOf B.toRangePassage ι)) =
    sepMorW D (splitMulOf B.toRangePassage ι) (splitUnitOf B.toRangePassage ι) (splitSelfOf B.toRangePassage ι) := by
  rw [split_sepMorW B.toRangePassage ι iso proj, D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, B.centre_adjoint,
    Category.assoc]

theorem split_centre_column :
    D.adjoint (splitMulOf B.toRangePassage ι) ≫ (Xo ◁ sepMorW D (splitMulOf B.toRangePassage ι)
      (splitUnitOf B.toRangePassage ι) (splitSelfOf B.toRangePassage ι)) ≫ splitMulOf B.toRangePassage ι =
    ((B.dB : ℂ)⁻¹) • 𝟙 Xo := by
  have hm := splitMul_ι B.toRangePassage ι iso proj
  have ha := adjoint_splitMul_ι B.toRangePassage ι iso proj
  have hz := split_sepMorW_ι B.toRangePassage ι iso proj
  apply split_cancel ι iso
  simp only [Category.assoc, hm, push_whiskerLeft_assoc hz, reassoc_of% ha]
  rw [B.centre_column, Linear.comp_smul, Linear.smul_comp, split_ι_e B.toRangePassage ι iso proj, Category.id_comp]

/-- **A range vacuum with its centre projection on an isometry onto its range** is a vacuum with its centre
projection on the source of the isometry; its centre projection is `ι Z ι^*`. -/
def splitCentreOf : VacuumCentre D where
  toVacuumPassage := splitVacuumOf B.toRangePassage ι iso proj
  dB := B.dB
  dB_pos := B.dB_pos
  centre_adjoint := split_centre_adjoint B ι iso proj
  centre_column := split_centre_column B ι iso proj

end SplitCentre

/-! ### Frobenius algebras of coordinate spaces as matrix laws -/

theorem mat_dagger_adjoint {A B : Coord} (g : A ⟶ B) : Coord.mat (Coord.dagger.adjoint g) = (Coord.mat g)ᴴ := rfl

/-- **A special dagger Frobenius algebra of finite coordinate spaces satisfies the matrix laws.** -/
theorem coord_specialDaggerFrobenius (A : FrobeniusAlgebra Coord.dagger) :
    SpecialDaggerFrobeniusMatrix (Coord.mat A.mul) (Coord.mat A.unit) 1 where
  leftUnit := by
    have h := congrArg Coord.mat A.unit_mul
    simp only [Coord.mat_comp, Coord.mat_whiskerRight, Coord.mat_leftUnitor_inv, Coord.mat_id] at h
    rw [Matrix.mul_assoc, Coord.mul_permMatrix] at h
    exact h
  rightUnit := by
    have h := congrArg Coord.mat A.mul_unit
    simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_rightUnitor_inv, Coord.mat_id] at h
    rw [Matrix.mul_assoc, Coord.mul_permMatrix] at h
    exact h
  assoc := by
    have h := congrArg Coord.mat A.mul_assoc
    simp only [Coord.mat_comp, Coord.mat_whiskerRight, Coord.mat_whiskerLeft, Coord.mat_associator_hom] at h
    unfold multiplyFirstPair
    rw [← Coord.mul_permMatrix, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc,
      Coord.permMatrix_mul_symm, Matrix.mul_one]
  special := by
    have h := congrArg Coord.mat A.special
    simpa only [Coord.mat_comp, mat_dagger_adjoint, Coord.mat_id] using h
  frobenius := by
    have h := congrArg Coord.mat A.frobenius
    simp only [Coord.mat_comp, Coord.mat_whiskerRight, Coord.mat_whiskerLeft, Coord.mat_associator_inv,
      mat_dagger_adjoint] at h
    unfold multiplyFirstPair
    rw [← Coord.mul_permMatrix, conjTranspose_kronecker, conjTranspose_one, ← h]


/-! ### Passages of coordinate spaces as matrix passages -/

/-- The cable of two passages through a coordinate space is the successive cable passage of their matrices. -/
theorem coord_cable {U V Y : Coord} (left : U ⊗ Y ⟶ Y ⊗ U) (right : V ⊗ Y ⟶ Y ⊗ V) :
    Coord.mat ((α_ U V Y).hom ≫ (U ◁ right) ≫ (α_ U Y V).inv ≫ (left ▷ V) ≫ (α_ Y U V).hom) =
      successiveCablePassage (Coord.mat left) (Coord.mat right) := by
  rw [successiveCablePassage_eq_placements]
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight, Coord.mat_associator_hom,
    Coord.mat_associator_inv]
  calc Coord.permMatrix (Equiv.prodAssoc Y.ι U.ι V.ι) * (Coord.mat left ⊗ₖ (1 : Matrix V.ι V.ι ℂ)) *
        Coord.permMatrix (Equiv.prodAssoc U.ι Y.ι V.ι).symm * ((1 : Matrix U.ι U.ι ℂ) ⊗ₖ Coord.mat right) *
        Coord.permMatrix (Equiv.prodAssoc U.ι V.ι Y.ι)
      = (Coord.permMatrix (Equiv.prodAssoc Y.ι U.ι V.ι) * (Coord.mat left ⊗ₖ (1 : Matrix V.ι V.ι ℂ)) *
          Coord.permMatrix (Equiv.prodAssoc U.ι Y.ι V.ι).symm) *
        (((1 : Matrix U.ι U.ι ℂ) ⊗ₖ Coord.mat right) * Coord.permMatrix (Equiv.prodAssoc U.ι V.ι Y.ι)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Coord.permMatrix_mul, Coord.mul_permMatrix, Coord.mul_permMatrix, Matrix.submatrix_submatrix]
        rfl

/-- The cablePass' of two passages of coordinate spaces is the successive carrier passage of their matrices. -/
theorem coord_cablePassMat {Z U W : Coord} (a : Z ⊗ U ⟶ U ⊗ Z) (b : Z ⊗ W ⟶ W ⊗ Z) :
    Coord.mat (cablePass' a b) = successiveCarrierPassage (Coord.mat a) (Coord.mat b) := by
  rw [successiveCarrierPassage, ← mat_dagger_adjoint a, ← mat_dagger_adjoint b, ← coord_cable,
    ← cable_adjoint (D := Coord.dagger), mat_dagger_adjoint, conjTranspose_conjTranspose]

/-- The passage of the unit is the unit carrier passage. -/
theorem coord_unitPassage (Y : Coord) :
    Coord.mat ((λ_ Y).hom ≫ (ρ_ Y).inv) = unitCarrierPassage (H := Y.ι) := by
  ext ⟨y, u⟩ ⟨u', y'⟩
  simp only [Coord.mat_comp, Coord.mat_leftUnitor_hom, Coord.mat_rightUnitor_inv, Coord.permMatrix_mul,
    submatrix_apply, Coord.permMatrix, unitCarrierPassage, Matrix.one_apply, id]
  rcases u with ⟨⟩
  rcases u' with ⟨⟩
  by_cases h : y = y' <;> simp [h, Equiv.punitProd, Equiv.prodPUnit]

/-- A naturality square of coordinate spaces is a matrix passage naturality. -/
theorem coord_passNatural {U V Y : Coord} {source : U ⊗ Y ⟶ Y ⊗ U} {target : V ⊗ Y ⟶ Y ⊗ V} {M : U ⟶ V}
    (h : (M ▷ Y) ≫ target = source ≫ (Y ◁ M)) :
    MatrixPassNatural (Coord.mat source) (Coord.mat target) (Coord.mat M) :=
  congrArg Coord.mat h

theorem passNatural_smul {U V Y : Type*} [Fintype U] [Fintype V] [Fintype Y] [DecidableEq Y]
    {source : Matrix (Y × U) (U × Y) ℂ} {target : Matrix (Y × V) (V × Y) ℂ} {M : Matrix V U ℂ} (a : ℂ)
    (h : MatrixPassNatural source target M) : MatrixPassNatural source target (a • M) := by
  unfold MatrixPassNatural at *
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, h]

section VacuumPass

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- The cable of a passage of `A` through `X`, for `A ⊗ A`. -/
abbrev cableOf {A X : C} (P : A ⊗ X ⟶ X ⊗ A) : (A ⊗ A) ⊗ X ⟶ X ⊗ (A ⊗ A) :=
  (α_ A A X).hom ≫ (A ◁ P) ≫ (α_ A X A).inv ≫ (P ▷ A) ≫ (α_ X A A).hom

theorem cableOf_unitary {A X : C} {P : A ⊗ X ⟶ X ⊗ A} (hP : D.adjoint P ≫ P = 𝟙 _) :
    D.adjoint (cableOf P) ≫ cableOf P = 𝟙 _ := by
  have hai : ∀ A B E : C, D.adjoint (α_ A B E).inv = (α_ A B E).hom := fun A B E => by
    rw [← D.adjoint_associator, D.adjoint_adjoint]
  simp only [cableOf, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, D.adjoint_associator, hai,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hP, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hP, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- **The comultiplication of a vacuum passes through its self-passage**, the dagger of the product law. -/
theorem vacuum_comul_natural (V : VacuumPassage D) :
    (D.adjoint V.mul ▷ V.obj) ≫ cableOf V.self.map = V.self.map ≫ (V.obj ◁ D.adjoint V.mul) := by
  have h := congrArg D.adjoint V.self_mul
  have h' : D.adjoint V.self.map ≫ (D.adjoint V.mul ▷ V.obj) =
      (V.obj ◁ D.adjoint V.mul) ≫ D.adjoint (cableOf V.self.map) := by
    rw [← D.adjoint_whiskerRight, ← D.adjoint_comp, h, ← D.adjoint_whiskerLeft, ← D.adjoint_comp]
    simp only [cableOf, Category.assoc]
  have hu : D.adjoint V.self.map ≫ V.self.map = 𝟙 _ := V.self.unitary_right
  calc (D.adjoint V.mul ▷ V.obj) ≫ cableOf V.self.map
      = (V.self.map ≫ D.adjoint V.self.map ≫ (D.adjoint V.mul ▷ V.obj)) ≫ cableOf V.self.map := by
        rw [← Category.assoc V.self.map, V.self.unitary_left, Category.id_comp]
    _ = V.self.map ≫ (V.obj ◁ D.adjoint V.mul) ≫ (D.adjoint (cableOf V.self.map) ≫ cableOf V.self.map) := by
        rw [h']; simp only [Category.assoc]
    _ = V.self.map ≫ (V.obj ◁ D.adjoint V.mul) := by rw [cableOf_unitary hu, Category.comp_id]

/-- **The unit of a vacuum passes through its self-passage literally.** -/
theorem vacuum_unit_natural (V : VacuumPassage D) :
    (V.unit ▷ V.obj) ≫ V.self.map = ((λ_ V.obj).hom ≫ (ρ_ V.obj).inv) ≫ (V.obj ◁ V.unit) := by
  have h := V.self_unit
  unfold Passage.UnitFlip at h
  rw [Category.assoc, ← h, Iso.hom_inv_id_assoc]

/-- **The self-passage of a vacuum satisfies the Yang–Baxter relation with itself**, as a naturality square. -/
theorem vacuum_self_YB (V : VacuumPassage D) :
    (V.self.map ▷ V.obj) ≫ cableOf V.self.map = cableOf V.self.map ≫ (V.obj ◁ V.self.map) := by
  have h := V.self_braid
  simp only [cableOf, Category.assoc] at h ⊢
  exact h

end VacuumPass

/-! ### Compressing a passage along an isometry onto a range it keeps -/

section Compress

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **The cable of two passages, moved along a map of the passing object**: if `a` carries the passage `P'` to the
passage `P`, `(a ⊗ 1) P = P' (1 ⊗ a)`, then `a ⊗ a` carries the cable of `P'` to the cable of `P`. -/
theorem cableOf_move {A A' X : C} {P : A ⊗ X ⟶ X ⊗ A} {P' : A' ⊗ X ⟶ X ⊗ A'} {a : A' ⟶ A}
    (h : (a ▷ X) ≫ P = P' ≫ (X ◁ a)) :
    ((a ⊗ₘ a) ▷ X) ≫ cableOf P = cableOf P' ≫ (X ◁ (a ⊗ₘ a)) := by
  have s1 : ((a ⊗ₘ a) ▷ X) ≫ (α_ A A X).hom ≫ (A ◁ P) ≫ (α_ A X A).inv =
      (α_ A' A' X).hom ≫ (A' ◁ P') ≫ (α_ A' X A').inv ≫ ((a ▷ X) ⊗ₘ a) := by
    have t1 : ((a ⊗ₘ a) ▷ X) ≫ (α_ A A X).hom = (α_ A' A' X).hom ≫ (a ⊗ₘ (a ⊗ₘ 𝟙 X)) := by
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.associator_naturality]
    have t2 : (a ⊗ₘ (a ⊗ₘ 𝟙 X)) ≫ (A ◁ P) = (A' ◁ P') ≫ (a ⊗ₘ (𝟙 X ⊗ₘ a)) := by
      rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, MonoidalCategory.tensorHom_id, h,
        MonoidalCategory.id_tensorHom]
    have t3 : (a ⊗ₘ (𝟙 X ⊗ₘ a)) ≫ (α_ A X A).inv = (α_ A' X A').inv ≫ ((a ▷ X) ⊗ₘ a) := by
      rw [MonoidalCategory.associator_inv_naturality, MonoidalCategory.tensorHom_id]
    rw [reassoc_of% t1, reassoc_of% t2, t3]
  have s2 : ((a ▷ X) ⊗ₘ a) ≫ (P ▷ A) ≫ (α_ X A A).hom = (P' ▷ A') ≫ (α_ X A' A').hom ≫ (X ◁ (a ⊗ₘ a)) := by
    have t1 : ((a ▷ X) ⊗ₘ a) ≫ (P ▷ A) = (P' ▷ A') ≫ ((𝟙 X ⊗ₘ a) ⊗ₘ a) := by
      rw [← MonoidalCategory.tensorHom_id P, ← MonoidalCategory.tensorHom_id P', tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, h, MonoidalCategory.id_tensorHom]
    rw [reassoc_of% t1, MonoidalCategory.associator_naturality, MonoidalCategory.id_tensorHom]
  simp only [cableOf, ← Category.assoc] at s1 ⊢
  rw [s1]
  simp only [Category.assoc]
  rw [s2]

variable {H N L : C} (P : H ⊗ L ⟶ L ⊗ H) (ι : N ⟶ H)

/-- **A passage through `L` compressed along an isometry `ι`**: `(ι ⊗ 1) P (1 ⊗ ι^*)`. -/
def compressPass : N ⊗ L ⟶ L ⊗ N := (ι ▷ L) ≫ P ≫ (L ◁ D.adjoint ι)

variable (iso : ι ≫ D.adjoint ι = 𝟙 N)
  (nat : ((D.adjoint ι ≫ ι) ▷ L) ≫ P = P ≫ (L ◁ (D.adjoint ι ≫ ι)))
include iso nat

theorem compress_push : (ι ▷ L) ≫ P ≫ (L ◁ (D.adjoint ι ≫ ι)) = (ι ▷ L) ≫ P := by
  rw [← nat, ← comp_whiskerRight_assoc, ← Category.assoc, iso, Category.id_comp]

theorem compress_move : (ι ▷ L) ≫ P = compressPass (D := D) P ι ≫ (L ◁ ι) := by
  unfold compressPass
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, compress_push P ι iso nat]

omit nat in
theorem compress_unitary (hu : D.adjoint P ≫ P = 𝟙 _) (hu' : P ≫ D.adjoint P = 𝟙 _) (nat : ((D.adjoint ι ≫ ι) ▷ L) ≫ P = P ≫ (L ◁ (D.adjoint ι ≫ ι))) :
    D.adjoint (compressPass (D := D) P ι) ≫ compressPass (D := D) P ι = 𝟙 _ ∧
      compressPass (D := D) P ι ≫ D.adjoint (compressPass (D := D) P ι) = 𝟙 _ := by
  have hadj : D.adjoint (compressPass (D := D) P ι) = (L ◁ ι) ≫ D.adjoint P ≫ (D.adjoint ι ▷ L) := by
    unfold compressPass
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, D.adjoint_adjoint,
      Category.assoc]
  constructor
  · rw [hadj]
    unfold compressPass
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, reassoc_of% nat, reassoc_of% hu]
    simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% iso, iso,
      MonoidalCategory.whiskerLeft_id]
  · rw [hadj]
    unfold compressPass
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% (compress_push P ι iso nat), reassoc_of% hu',
      ← comp_whiskerRight, iso, id_whiskerRight]

/-- **The compression of a natural square**: a map `f` carrying the passage `P` to `P'` compresses to a map carrying
the compressed passages. -/
theorem compress_natural {H' N' : C} (P' : H' ⊗ L ⟶ L ⊗ H') (ι' : N' ⟶ H') (iso' : ι' ≫ D.adjoint ι' = 𝟙 N')
    (nat' : ((D.adjoint ι' ≫ ι') ▷ L) ≫ P' = P' ≫ (L ◁ (D.adjoint ι' ≫ ι'))) {f : H ⟶ H'}
    (hf : (f ▷ L) ≫ P' = P ≫ (L ◁ f)) :
    ((ι ≫ f ≫ D.adjoint ι') ▷ L) ≫ compressPass (D := D) P' ι' =
      compressPass (D := D) P ι ≫ (L ◁ (ι ≫ f ≫ D.adjoint ι')) := by
  unfold compressPass
  have e1 : (D.adjoint ι' ▷ L) ≫ (ι' ▷ L) ≫ P' = P' ≫ (L ◁ (D.adjoint ι' ≫ ι')) := by
    rw [← comp_whiskerRight_assoc, nat']
  have e2 : (L ◁ (D.adjoint ι' ≫ ι')) ≫ (L ◁ D.adjoint ι') = L ◁ D.adjoint ι' := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, iso', Category.comp_id]
  have e3 : (L ◁ D.adjoint ι) ≫ (L ◁ (ι ≫ f ≫ D.adjoint ι')) =
      (L ◁ (D.adjoint ι ≫ ι)) ≫ (L ◁ f) ≫ (L ◁ D.adjoint ι') := by
    simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% e1, e2, reassoc_of% hf, e3, reassoc_of% (compress_push P ι iso nat)]

/-- **The cable of the compressed passage is the compressed cable.** -/
theorem compress_cable :
    compressPass (D := D) (cableOf P) (ι ⊗ₘ ι) = cableOf (compressPass (D := D) P ι) := by
  have hm := cableOf_move (compress_move P ι iso nat)
  rw [show compressPass (D := D) (cableOf P) (ι ⊗ₘ ι) =
      ((ι ⊗ₘ ι) ▷ L) ≫ cableOf P ≫ (L ◁ D.adjoint (ι ⊗ₘ ι)) from rfl, adjoint_tensorHom_split, ← Category.assoc, hm, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, tensorHom_comp_tensorHom, iso, MonoidalCategory.id_tensorHom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem compress_cable_nat :
    ((D.adjoint (ι ⊗ₘ ι) ≫ (ι ⊗ₘ ι)) ▷ L) ≫ cableOf P = cableOf P ≫ (L ◁ (D.adjoint (ι ⊗ₘ ι) ≫ (ι ⊗ₘ ι))) := by
  rw [adjoint_tensorHom_split, tensorHom_comp_tensorHom]
  exact cableOf_move nat

end Compress

section CompressPassed

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **The cable of two passages through a tensor, moved along a map of the passing object.** -/
theorem cablePass'_move {Z Z' L₁ L₂ : C} {a : Z' ⟶ Z} {P₁ : Z ⊗ L₁ ⟶ L₁ ⊗ Z} {P₂ : Z ⊗ L₂ ⟶ L₂ ⊗ Z}
    {P₁' : Z' ⊗ L₁ ⟶ L₁ ⊗ Z'} {P₂' : Z' ⊗ L₂ ⟶ L₂ ⊗ Z'}
    (h₁ : (a ▷ L₁) ≫ P₁ = P₁' ≫ (L₁ ◁ a)) (h₂ : (a ▷ L₂) ≫ P₂ = P₂' ≫ (L₂ ◁ a)) :
    (a ▷ (L₁ ⊗ L₂)) ≫ cablePass' P₁ P₂ = cablePass' P₁' P₂' ≫ ((L₁ ⊗ L₂) ◁ a) := by
  simp only [cablePass', Category.assoc]
  rw [MonoidalCategory.associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁,
    comp_whiskerRight_assoc, MonoidalCategory.associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h₂, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.associator_inv_naturality_right]

/-- **A map of the passed object moves through a compressed passage.** -/
theorem compress_passed {H N L L' : C} (P : H ⊗ L ⟶ L ⊗ H) (P' : H ⊗ L' ⟶ L' ⊗ H) (ι : N ⟶ H) {g : L ⟶ L'}
    (hg : (H ◁ g) ≫ P' = P ≫ (g ▷ H)) :
    (N ◁ g) ≫ compressPass (D := D) P' ι = compressPass (D := D) P ι ≫ (g ▷ N) := by
  unfold compressPass
  rw [whisker_exchange_assoc, reassoc_of% hg, Category.assoc, Category.assoc, whisker_exchange]

/-- **The compressed cable through a tensor is the cable of the compressed passages.** -/
theorem compress_cablePass' {H N L₁ L₂ : C} (P₁ : H ⊗ L₁ ⟶ L₁ ⊗ H) (P₂ : H ⊗ L₂ ⟶ L₂ ⊗ H) (ι : N ⟶ H)
    (iso : ι ≫ D.adjoint ι = 𝟙 N)
    (nat₁ : ((D.adjoint ι ≫ ι) ▷ L₁) ≫ P₁ = P₁ ≫ (L₁ ◁ (D.adjoint ι ≫ ι)))
    (nat₂ : ((D.adjoint ι ≫ ι) ▷ L₂) ≫ P₂ = P₂ ≫ (L₂ ◁ (D.adjoint ι ≫ ι))) :
    compressPass (D := D) (cablePass' P₁ P₂) ι =
      cablePass' (compressPass (D := D) P₁ ι) (compressPass (D := D) P₂ ι) := by
  have hm := cablePass'_move (compress_move P₁ ι iso nat₁) (compress_move P₂ ι iso nat₂)
  rw [show compressPass (D := D) (cablePass' P₁ P₂) ι =
      (ι ▷ (L₁ ⊗ L₂)) ≫ cablePass' P₁ P₂ ≫ ((L₁ ⊗ L₂) ◁ D.adjoint ι) from rfl, ← Category.assoc, hm,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, iso, MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem compress_cablePass'_nat {H N L₁ L₂ : C} (P₁ : H ⊗ L₁ ⟶ L₁ ⊗ H) (P₂ : H ⊗ L₂ ⟶ L₂ ⊗ H) (ι : N ⟶ H)
    (nat₁ : ((D.adjoint ι ≫ ι) ▷ L₁) ≫ P₁ = P₁ ≫ (L₁ ◁ (D.adjoint ι ≫ ι)))
    (nat₂ : ((D.adjoint ι ≫ ι) ▷ L₂) ≫ P₂ = P₂ ≫ (L₂ ◁ (D.adjoint ι ≫ ι))) :
    ((D.adjoint ι ≫ ι) ▷ (L₁ ⊗ L₂)) ≫ cablePass' P₁ P₂ =
      cablePass' P₁ P₂ ≫ ((L₁ ⊗ L₂) ◁ (D.adjoint ι ≫ ι)) :=
  cablePass'_move nat₁ nat₂

/-- **The compressed passage through the unit is the passage through the unit.** -/
theorem compress_unitPass {H N : C} (ι : N ⟶ H) (iso : ι ≫ D.adjoint ι = 𝟙 N) :
    compressPass (D := D) ((ρ_ H).hom ≫ (λ_ H).inv) ι = (ρ_ N).hom ≫ (λ_ N).inv := by
  unfold compressPass
  simp only [Category.assoc]
  rw [MonoidalCategory.rightUnitor_naturality_assoc, ← MonoidalCategory.leftUnitor_inv_naturality,
    reassoc_of% iso]

end CompressPassed

section CableTwo

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- The cable of the passages of two objects `U`, `V` through `L`: `V` passes first. -/
abbrev cableTwo {U V L : C} (left : U ⊗ L ⟶ L ⊗ U) (right : V ⊗ L ⟶ L ⊗ V) : (U ⊗ V) ⊗ L ⟶ L ⊗ (U ⊗ V) :=
  (α_ U V L).hom ≫ (U ◁ right) ≫ (α_ U L V).inv ≫ (left ▷ V) ≫ (α_ L U V).hom

theorem cableTwo_move_right {U V V' L : C} (a : U ⊗ L ⟶ L ⊗ U) {P : V ⊗ L ⟶ L ⊗ V} {P' : V' ⊗ L ⟶ L ⊗ V'}
    {x : V' ⟶ V} (h : (x ▷ L) ≫ P = P' ≫ (L ◁ x)) :
    ((U ◁ x) ▷ L) ≫ cableTwo a P = cableTwo a P' ≫ (L ◁ (U ◁ x)) := by
  simp only [cableTwo, Category.assoc]
  rw [MonoidalCategory.associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, MonoidalCategory.associator_naturality_right]

theorem cableTwo_move_left {U U' V L : C} {P : U ⊗ L ⟶ L ⊗ U} {P' : U' ⊗ L ⟶ L ⊗ U'} (b : V ⊗ L ⟶ L ⊗ V)
    {x : U' ⟶ U} (h : (x ▷ L) ≫ P = P' ≫ (L ◁ x)) :
    ((x ▷ V) ▷ L) ≫ cableTwo P b = cableTwo P' b ≫ (L ◁ (x ▷ V)) := by
  simp only [cableTwo, Category.assoc]
  rw [MonoidalCategory.associator_naturality_left_assoc, ← whisker_exchange_assoc,
    MonoidalCategory.associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    MonoidalCategory.associator_naturality_middle]

theorem compress_cableTwo_right {U H N L : C} (a : U ⊗ L ⟶ L ⊗ U) (P : H ⊗ L ⟶ L ⊗ H) (ι : N ⟶ H)
    (iso : ι ≫ D.adjoint ι = 𝟙 N) (nat : ((D.adjoint ι ≫ ι) ▷ L) ≫ P = P ≫ (L ◁ (D.adjoint ι ≫ ι))) :
    compressPass (D := D) (cableTwo a P) (U ◁ ι) = cableTwo a (compressPass (D := D) P ι) := by
  have hm := cableTwo_move_right a (compress_move P ι iso nat)
  rw [show compressPass (D := D) (cableTwo a P) (U ◁ ι) =
      ((U ◁ ι) ▷ L) ≫ cableTwo a P ≫ (L ◁ D.adjoint (U ◁ ι)) from rfl, ← Category.assoc, hm, Category.assoc,
    D.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, iso,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem compress_cableTwo_left {V H N L : C} (P : H ⊗ L ⟶ L ⊗ H) (b : V ⊗ L ⟶ L ⊗ V) (ι : N ⟶ H)
    (iso : ι ≫ D.adjoint ι = 𝟙 N) (nat : ((D.adjoint ι ≫ ι) ▷ L) ≫ P = P ≫ (L ◁ (D.adjoint ι ≫ ι))) :
    compressPass (D := D) (cableTwo P b) (ι ▷ V) = cableTwo (compressPass (D := D) P ι) b := by
  have hm := cableTwo_move_left b (compress_move P ι iso nat)
  rw [show compressPass (D := D) (cableTwo P b) (ι ▷ V) =
      ((ι ▷ V) ▷ L) ≫ cableTwo P b ≫ (L ◁ D.adjoint (ι ▷ V)) from rfl, ← Category.assoc, hm, Category.assoc,
    D.adjoint_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, iso, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem cableTwo_nat_right {U H N L : C} (a : U ⊗ L ⟶ L ⊗ U) (P : H ⊗ L ⟶ L ⊗ H) (ι : N ⟶ H)
    (nat : ((D.adjoint ι ≫ ι) ▷ L) ≫ P = P ≫ (L ◁ (D.adjoint ι ≫ ι))) :
    ((D.adjoint (U ◁ ι) ≫ (U ◁ ι)) ▷ L) ≫ cableTwo a P = cableTwo a P ≫ (L ◁ (D.adjoint (U ◁ ι) ≫ (U ◁ ι))) := by
  rw [D.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp]
  exact cableTwo_move_right a nat

theorem cableTwo_nat_left {V H N L : C} (P : H ⊗ L ⟶ L ⊗ H) (b : V ⊗ L ⟶ L ⊗ V) (ι : N ⟶ H)
    (nat : ((D.adjoint ι ≫ ι) ▷ L) ≫ P = P ≫ (L ◁ (D.adjoint ι ≫ ι))) :
    ((D.adjoint (ι ▷ V) ≫ (ι ▷ V)) ▷ L) ≫ cableTwo P b = cableTwo P b ≫ (L ◁ (D.adjoint (ι ▷ V) ≫ (ι ▷ V))) := by
  rw [D.adjoint_whiskerRight, ← comp_whiskerRight]
  exact cableTwo_move_left b nat

/-- **A Yang–Baxter relation from the naturality of the inverse passage**: if `s` is self-adjoint and natural
for the cable of `r^*`, then `r` braids with `s`. -/
theorem braid_of_adjoint_natural {X N : C} (r : X ⊗ N ⟶ N ⊗ X) (s : N ⊗ N ⟶ N ⊗ N) (hs : D.adjoint s = s)
    (h : (s ▷ X) ≫ cableOf (D.adjoint r) = cableOf (D.adjoint r) ≫ (X ◁ s)) :
    (r ▷ N) ≫ cableTwo s r = cableTwo r s ≫ (N ◁ r) := by
  have h' := congrArg D.adjoint h
  simp only [cableOf, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, D.adjoint_associator,
    adjoint_associator_inv, D.adjoint_adjoint, hs, Category.assoc] at h'
  have h2 := congrArg (fun f => (α_ X N N).hom ≫ f ≫ (α_ N N X).hom) h'
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at h2
  simp only [cableTwo, Category.assoc]
  exact h2

theorem coord_cableTwo {U V Y : Coord} (left : U ⊗ Y ⟶ Y ⊗ U) (right : V ⊗ Y ⟶ Y ⊗ V) :
    Coord.mat (cableTwo left right) = successiveCablePassage (Coord.mat left) (Coord.mat right) :=
  coord_cable left right

end CableTwo

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- The coordinates of the host of a fine cut: a label of the first strand and a label of the second. -/
abbrev hostCoord (_c : SymPlGH.Evaluation.Odd.Fine.FineCut d) : Coord :=
  ⟨FineProbeLabel S T true × FineProbeLabel S T false⟩

/-- The centre projection `Z = sepMorW m η s` of the vacuum of a fine cut, on the carriers. -/
def cZ : c.cHost ⟶ c.cHost :=
  (λ_ c.cHost).inv ≫ ((c.cVUnit ≫ PassedCarrier.adj c.cVMul) ▷ c.cHost) ≫ (α_ c.cHost c.cHost c.cHost).hom ≫
    (c.cHost ◁ (c.cSelf ≫ c.cVMul)) ≫ c.cVMul

theorem opens_Z : c.Op (sepMorW (d.fineDagger c.R c.hV c.hp c.pass) c.vacuum.V.mul c.vacuum.V.unit c.vacuum.V.self)
    (cZ c) := by
  unfold sepMorW
  have h1 := (c.opens_VUnit.comp c.opens_VMul.adjoint).whiskerRight c.strands.hostObj
  have h2 := (c.opens_self.comp c.opens_VMul).whiskerLeft c.strands.hostObj
  have hh := (Opens.leftUnitor_inv c.strands.hostObj).comp (h1.comp ((Opens.associator _ _ _).comp
    (h2.comp c.opens_VMul)))
  exact hh

/-! ### The native centre: the vacuum of a fine cut on the native coordinates -/

/-- **The native vacuum projection** `P₀ ⊗ P₀` of a fine cut, on the labels of the two strands. -/
def natE : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
    (FineProbeLabel S T true × FineProbeLabel S T false) ℂ := PassedCarrier.mat c.cVacE

/-- **The native vacuum product** `k (P₀ ⊗ P₀ ⊗ P₀ ⊗ P₀) m_H (P₀ ⊗ P₀)` of a fine cut, with the host product
`(μ_R ⊗ μ_L)(1 ⊗ τ ⊗ 1)` of the two COPY products and the exchange. -/
def natMul : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
    ((FineProbeLabel S T true × FineProbeLabel S T false) × (FineProbeLabel S T true × FineProbeLabel S T false)) ℂ :=
  PassedCarrier.mat c.cVMul

/-- **The native vacuum unit** `k′ (1 ⊗ 1)` of a fine cut, the column of ones scaled. -/
def natUnit : Matrix (FineProbeLabel S T true × FineProbeLabel S T false) Unit ℂ := PassedCarrier.mat c.cVUnit

/-- **The native self-passage** of the vacuum of a fine cut: the cable of the exchanges of the two strands
through the host, cut by `P₀ ⊗ P₀` on both legs. -/
def natSelf : Matrix ((FineProbeLabel S T true × FineProbeLabel S T false) ×
      (FineProbeLabel S T true × FineProbeLabel S T false))
    ((FineProbeLabel S T true × FineProbeLabel S T false) × (FineProbeLabel S T true × FineProbeLabel S T false)) ℂ :=
  PassedCarrier.mat c.cSelf

/-- **The native centre projection** `Z = sepMorW m η s` of the vacuum of a fine cut. -/
def natZ : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
    (FineProbeLabel S T true × FineProbeLabel S T false) ℂ := PassedCarrier.mat (cZ c)

/-- **The native vacuum of a fine cut is a range vacuum with its centre projection** in the finite coordinate
spaces: every law of the vacuum of the fine cut holds for its native maps, the opening at the cut being
faithful. -/
def natRC : RangeCentre Coord.dagger (hostCoord c) where
  e := Coord.ofMat (natE c)
  e_idem := by
    have hh := Opens.eq c.r_pos (c.opens_vacE.comp c.opens_vacE) c.opens_vacE c.vacuum.V.e_idem
    exact congrArg PassedCarrier.mat hh
  e_adj := by
    have hh := Opens.eq c.r_pos c.opens_vacE.adjoint c.opens_vacE c.vacuum.V.e_adj
    exact congrArg PassedCarrier.mat hh
  mul := Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (natMul c)
  mul_supp := by
    have hh := Opens.eq c.r_pos ((c.opens_vacE.tensor c.opens_vacE).comp (c.opens_VMul.comp c.opens_vacE))
      c.opens_VMul c.vacuum.V.mul_supp
    exact congrArg PassedCarrier.mat hh
  unit := Coord.ofMat (X := 𝟙_ Coord) (natUnit c)
  unit_supp := by
    have hh := Opens.eq c.r_pos (c.opens_VUnit.comp c.opens_vacE) c.opens_VUnit c.vacuum.V.unit_supp
    exact congrArg PassedCarrier.mat hh
  mul_assoc := by
    have h1 := (c.opens_VMul.whiskerRight c.strands.hostObj).comp c.opens_VMul
    have h2 := (Opens.associator _ _ _).comp ((c.opens_VMul.whiskerLeft c.strands.hostObj).comp c.opens_VMul)
    have hh := Opens.eq c.r_pos h1 h2 c.vacuum.V.mul_assoc
    exact congrArg PassedCarrier.mat hh
  unit_mul := by
    have h1 := (Opens.leftUnitor_inv c.strands.hostObj).comp
      ((c.opens_VUnit.whiskerRight c.strands.hostObj).comp c.opens_VMul)
    have hh := Opens.eq c.r_pos h1 c.opens_vacE c.vacuum.V.unit_mul
    exact congrArg PassedCarrier.mat hh
  mul_unit := by
    have h1 := (Opens.rightUnitor_inv c.strands.hostObj).comp
      ((c.opens_VUnit.whiskerLeft c.strands.hostObj).comp c.opens_VMul)
    have hh := Opens.eq c.r_pos h1 c.opens_vacE c.vacuum.V.mul_unit
    exact congrArg PassedCarrier.mat hh
  special := by
    have hh := Opens.eq c.r_pos (c.opens_VMul.adjoint.comp c.opens_VMul) c.opens_vacE c.vacuum.V.special
    exact congrArg PassedCarrier.mat hh
  frobenius := by
    have h1 := (c.opens_VMul.adjoint.whiskerLeft c.strands.hostObj).comp
      ((Opens.associator_inv _ _ _).comp (c.opens_VMul.whiskerRight c.strands.hostObj))
    have hh := Opens.eq c.r_pos h1 (c.opens_VMul.comp c.opens_VMul.adjoint) c.vacuum.V.frobenius
    exact congrArg PassedCarrier.mat hh
  self := Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c) (natSelf c)
  self_supp := by
    have hh := Opens.eq c.r_pos ((c.opens_vacE.tensor c.opens_vacE).comp
      (c.opens_self.comp (c.opens_vacE.tensor c.opens_vacE))) c.opens_self c.vacuum.V.self_supp
    exact congrArg PassedCarrier.mat hh
  self_unitary := by
    have hh := Opens.eq c.r_pos (c.opens_self.comp c.opens_self.adjoint) (c.opens_vacE.tensor c.opens_vacE)
      c.vacuum.V.self_unitary
    exact congrArg PassedCarrier.mat hh
  self_adjoint := by
    have hh := Opens.eq c.r_pos c.opens_self.adjoint c.opens_self c.vacuum.V.self_adjoint
    exact congrArg PassedCarrier.mat hh
  self_mul := by
    have h1 := (c.opens_VMul.whiskerRight c.strands.hostObj).comp c.opens_self
    have h2 := (Opens.associator _ _ _).comp ((c.opens_self.whiskerLeft c.strands.hostObj).comp
      ((Opens.associator_inv _ _ _).comp ((c.opens_self.whiskerRight c.strands.hostObj).comp
        ((Opens.associator _ _ _).comp (c.opens_VMul.whiskerLeft c.strands.hostObj)))))
    have hh := Opens.eq c.r_pos h1 h2 c.vacuum.V.self_mul
    exact congrArg PassedCarrier.mat hh
  self_unit := by
    have h1 := (Opens.leftUnitor_inv c.strands.hostObj).comp
      ((c.opens_VUnit.whiskerRight c.strands.hostObj).comp c.opens_self)
    have h2 := c.opens_vacE.comp ((Opens.rightUnitor_inv c.strands.hostObj).comp
      (c.opens_VUnit.whiskerLeft c.strands.hostObj))
    have hh := Opens.eq c.r_pos h1 h2 c.vacuum.V.self_unit
    exact congrArg PassedCarrier.mat hh
  self_braid := by
    have h1 := (c.opens_self.whiskerRight c.strands.hostObj).comp ((Opens.associator _ _ _).comp
      ((c.opens_self.whiskerLeft c.strands.hostObj).comp ((Opens.associator_inv _ _ _).comp
        ((c.opens_self.whiskerRight c.strands.hostObj).comp (Opens.associator _ _ _)))))
    have h2 := (Opens.associator _ _ _).comp ((c.opens_self.whiskerLeft c.strands.hostObj).comp
      ((Opens.associator_inv _ _ _).comp ((c.opens_self.whiskerRight c.strands.hostObj).comp
        ((Opens.associator _ _ _).comp (c.opens_self.whiskerLeft c.strands.hostObj)))))
    have hh := Opens.eq c.r_pos h1 h2 c.vacuum.V.self_braid
    exact congrArg PassedCarrier.mat hh
  dB := c.vacuum.V.dB
  dB_pos := c.vacuum.V.dB_pos
  centre_adjoint := by
    have hh := Opens.eq c.r_pos (opens_Z c).adjoint (opens_Z c) c.vacuum.V.centre_adjoint
    exact congrArg PassedCarrier.mat hh
  centre_column := by
    have h1 := c.opens_VMul.adjoint.comp (((opens_Z c).whiskerLeft c.strands.hostObj).comp c.opens_VMul)
    have hh := Opens.eq c.r_pos h1 (c.opens_vacE.smul _) c.vacuum.V.centre_column
    exact congrArg PassedCarrier.mat hh

/-! ### The vacuum on its own coordinates -/

theorem natE_herm : (natE c)ᴴ = natE c := (natRC c).e_adj

theorem natE_idem : natE c * natE c = natE c := (natRC c).e_idem

/-- The dimension of the range of the native vacuum projection. -/
def vacDim : ℕ := Classical.choose (SymPlGH.Evaluation.Odd.Selection.exists_projection_isometry' (natE c)
  (natE_herm c) (natE_idem c))

/-- **An isometry onto the range of the native vacuum projection.** -/
def vacEmb : Matrix (FineProbeLabel S T true × FineProbeLabel S T false) (Fin (vacDim c)) ℂ :=
  Classical.choose (Classical.choose_spec (SymPlGH.Evaluation.Odd.Selection.exists_projection_isometry' (natE c)
    (natE_herm c) (natE_idem c)))

theorem vacEmb_iso : (vacEmb c)ᴴ * vacEmb c = 1 :=
  (Classical.choose_spec (Classical.choose_spec (SymPlGH.Evaluation.Odd.Selection.exists_projection_isometry'
    (natE c) (natE_herm c) (natE_idem c)))).1

theorem vacEmb_proj : vacEmb c * (vacEmb c)ᴴ = natE c :=
  (Classical.choose_spec (Classical.choose_spec (SymPlGH.Evaluation.Odd.Selection.exists_projection_isometry'
    (natE c) (natE_herm c) (natE_idem c)))).2

/-- The isometry onto the vacuum as an arrow of coordinate spaces. -/
abbrev vacIso : (⟨Fin (vacDim c)⟩ : Coord) ⟶ hostCoord c := Coord.ofMat (vacEmb c)

/-- **The native vacuum of a fine cut on its own coordinates**, a vacuum with its centre projection. -/
def vacCentre : VacuumCentre Coord.dagger :=
  splitCentreOf (natRC c) (vacIso c) (vacEmb_iso c) (vacEmb_proj c)

/-- The graded blocks read from the vacuum of a fine cut. -/
def vacBlocks : SymPlGH.Evaluation.Odd.Selection.VacuumBlocksRead :=
  Classical.choose (Classical.choose_spec
    (d.exists_fineCutVacuumCentre_at c.R c.hV c.hp c.pass c.full c.hk c.vacR c.vacL c.hzR c.hzL c.hmin))

/-- **The block dimension of the vacuum of a fine cut is a positive integer.** -/
theorem vacuum_dB_eq : c.vacuum.V.dB = ((vacBlocks c).dB : ℝ) :=
  Classical.choose_spec (Classical.choose_spec
    (d.exists_fineCutVacuumCentre_at c.R c.hV c.hp c.pass c.full c.hk c.vacR c.vacL c.hzR c.hzL c.hmin))

theorem vacCentre_column : Coord.dagger.adjoint (vacCentre c).mul ≫
    ((vacCentre c).obj ◁ (vacCentre c).regular.loopProj) ≫ (vacCentre c).mul =
      (((vacBlocks c).dB : ℂ))⁻¹ • 𝟙 (vacCentre c).obj := by
  have h := (vacCentre c).centre_column
  have e : ((vacCentre c).dB : ℂ) = ((vacBlocks c).dB : ℂ) := by
    change ((c.vacuum.V.dB : ℝ) : ℂ) = _
    rw [vacuum_dB_eq]
    push_cast
    rfl
  rw [e] at h
  exact h

/-- **The code of the centre of the native vacuum** (Lemma 15.17: the centre `Z` of the grade-zero algebra, with the
product multiplied by `d_B^(1/2)` and the unit divided by it): a braided commutative range vacuum of block
dimension one on the range of the centre projection. -/
def centreCodeOf : RangeCentre Coord.dagger (vacCentre c).obj :=
  (vacCentre c).toVacuumPassage.centreCode (vacBlocks c).dB (vacBlocks c).dB_pos (vacCentre c).centre_adjoint
    (vacCentre_column c)

theorem centreCodeOf_comm : (centreCodeOf c).self ≫ (centreCodeOf c).mul = (centreCodeOf c).mul :=
  (vacCentre c).toVacuumPassage.centreRangeOne_comm (vacBlocks c).dB (vacBlocks c).dB_pos
    (vacCentre c).centre_adjoint (vacCentre_column c)

/-- The centre projection in the coordinates of the vacuum. -/
def cCE : Matrix (Fin (vacDim c)) (Fin (vacDim c)) ℂ := Coord.mat (centreCodeOf c).e

/-- The product of the code of the centre in the coordinates of the vacuum. -/
def cCM : Matrix (Fin (vacDim c)) (Fin (vacDim c) × Fin (vacDim c)) ℂ := Coord.mat (centreCodeOf c).mul

/-- The unit of the code of the centre in the coordinates of the vacuum. -/
def cCU : Matrix (Fin (vacDim c)) Unit ℂ := Coord.mat (centreCodeOf c).unit

/-- The self-passage of the code of the centre in the coordinates of the vacuum. -/
def cCS : Matrix (Fin (vacDim c) × Fin (vacDim c)) (Fin (vacDim c) × Fin (vacDim c)) ℂ :=
  Coord.mat (centreCodeOf c).self

theorem centreCodeOf_e_herm : (cCE c)ᴴ = cCE c := congrArg Coord.mat (centreCodeOf c).e_adj

theorem centreCodeOf_e_idem : cCE c * cCE c = cCE c := congrArg Coord.mat (centreCodeOf c).e_idem

/-- **The number of summands of the centre**: the dimension of the range of the centre projection. -/
def zDim : ℕ := Classical.choose (SymPlGH.Evaluation.Odd.Selection.exists_projection_isometry'
  (cCE c) (centreCodeOf_e_herm c) (centreCodeOf_e_idem c))

/-- An isometry onto the centre in the coordinates of the vacuum. -/
def zEmbVac : Matrix (Fin (vacDim c)) (Fin (zDim c)) ℂ :=
  Classical.choose (Classical.choose_spec (SymPlGH.Evaluation.Odd.Selection.exists_projection_isometry'
    (cCE c) (centreCodeOf_e_herm c) (centreCodeOf_e_idem c)))

theorem zEmbVac_iso : (zEmbVac c)ᴴ * zEmbVac c = 1 :=
  (Classical.choose_spec (Classical.choose_spec (SymPlGH.Evaluation.Odd.Selection.exists_projection_isometry'
    (cCE c) (centreCodeOf_e_herm c) (centreCodeOf_e_idem c)))).1

theorem zEmbVac_proj : zEmbVac c * (zEmbVac c)ᴴ = cCE c :=
  (Classical.choose_spec (Classical.choose_spec (SymPlGH.Evaluation.Odd.Selection.exists_projection_isometry'
    (cCE c) (centreCodeOf_e_herm c) (centreCodeOf_e_idem c)))).2

/-- The isometry onto the centre as an arrow of coordinate spaces. -/
abbrev zIsoVac : (⟨Fin (zDim c)⟩ : Coord) ⟶ (vacCentre c).obj := Coord.ofMat (zEmbVac c)

/-- **The centre of the native vacuum of a fine cut on its own coordinates** `Fin (zDim c)`: a vacuum with its
centre projection, of block dimension one, braided commutative. No basis of it is claimed to be copied. -/
def centreVac : VacuumCentre Coord.dagger :=
  splitCentreOf (centreCodeOf c) (zIsoVac c) (zEmbVac_iso c) (zEmbVac_proj c)

theorem centreVac_obj : (centreVac c).obj = ⟨Fin (zDim c)⟩ := rfl

theorem centreVac_dB : (centreVac c).dB = 1 := rfl

/-- **The centre is braided commutative**: `s m = m`. -/
theorem centreVac_comm : (centreVac c).self.map ≫ (centreVac c).mul = (centreVac c).mul :=
  split_comm (centreCodeOf c).toRangePassage (zIsoVac c) (zEmbVac_iso c) (zEmbVac_proj c) (centreCodeOf_comm c)

/-! ### The centre on its own coordinates, as matrices -/

/-- **The isometry onto the centre** `Fin (zDim c) → Host₀`: its range is the range of the native centre
projection (`zEmb_proj`). -/
def zEmb : Matrix (FineProbeLabel S T true × FineProbeLabel S T false) (Fin (zDim c)) ℂ :=
  vacEmb c * zEmbVac c

/-- **The product of the centre** on its own coordinates. -/
def zMul : Matrix (Fin (zDim c)) (Fin (zDim c) × Fin (zDim c)) ℂ := Coord.mat (centreVac c).mul

/-- **The unit of the centre** on its own coordinates. -/
def zUnit : Matrix (Fin (zDim c)) Unit ℂ := Coord.mat (centreVac c).unit

/-- **The self-passage of the centre** on its own coordinates. -/
def zSelf : Matrix (Fin (zDim c) × Fin (zDim c)) (Fin (zDim c) × Fin (zDim c)) ℂ :=
  Coord.mat (centreVac c).self.map

theorem natZ_natE : natZ c * natE c = natZ c := congrArg Coord.mat (natRC c).proj_sepMorW

theorem natE_natZ : natE c * natZ c = natZ c := congrArg Coord.mat (natRC c).sepMorW_proj

theorem natZ_herm : (natZ c)ᴴ = natZ c := (natRC c).centre_adjoint

theorem natZ_idem : natZ c * natZ c = natZ c := congrArg Coord.mat (natRC c).toRangePassage.sepMorW_idem

theorem centreCodeOf_e : cCE c = (vacEmb c)ᴴ * natZ c * vacEmb c := by
  unfold cCE
  rw [show (centreCodeOf c).e = (vacCentre c).regular.loopProj from VacuumPassage.centreCode_e _ _ _ _ _]
  exact congrArg Coord.mat (split_sepMorW (natRC c).toRangePassage (vacIso c) (vacEmb_iso c) (vacEmb_proj c))

/-- **The isometry onto the centre is an isometry.** -/
theorem zEmb_iso : (zEmb c)ᴴ * zEmb c = 1 := by
  unfold zEmb
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (vacEmb c)ᴴ, vacEmb_iso, Matrix.one_mul, zEmbVac_iso]

/-- **The range of the isometry onto the centre is the range of the native centre projection**:
`zEmb zEmbᴴ = Z`. -/
theorem zEmb_proj : zEmb c * (zEmb c)ᴴ = natZ c := by
  unfold zEmb
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (zEmbVac c), zEmbVac_proj, centreCodeOf_e]
  calc vacEmb c * ((vacEmb c)ᴴ * natZ c * vacEmb c * (vacEmb c)ᴴ)
      = (vacEmb c * (vacEmb c)ᴴ) * natZ c * (vacEmb c * (vacEmb c)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = natZ c := by rw [vacEmb_proj, natE_natZ, natZ_natE]

theorem zEmbVac_absorb : (zEmbVac c)ᴴ * cCE c = (zEmbVac c)ᴴ := by
  rw [← zEmbVac_proj, ← Matrix.mul_assoc, zEmbVac_iso, Matrix.one_mul]

theorem absorb_zEmbVac : cCE c * zEmbVac c = zEmbVac c := by
  rw [← zEmbVac_proj, Matrix.mul_assoc, zEmbVac_iso, Matrix.mul_one]

/-- **The product of the centre is the native vacuum product compressed to the centre and scaled by `d_B^(1/2)`.** -/
theorem zMul_eq : zMul c = ((Real.sqrt (vacBlocks c).dB : ℝ) : ℂ) •
    ((zEmb c)ᴴ * natMul c * (zEmb c ⊗ₖ zEmb c)) := by
  have hm : cCM c = ((Real.sqrt (vacBlocks c).dB : ℝ) : ℂ) •
      (cCE c * ((vacEmb c)ᴴ * natMul c * (vacEmb c ⊗ₖ vacEmb c)) *
        (cCE c ⊗ₖ cCE c)) := by
    unfold cCM cCE
    rw [show (centreCodeOf c).mul = _ from VacuumPassage.centreCode_mul _ _ _ _ _,
      show (centreCodeOf c).e = (vacCentre c).regular.loopProj from VacuumPassage.centreCode_e _ _ _ _ _]
    rfl
  change (zEmbVac c)ᴴ * cCM c * (zEmbVac c ⊗ₖ zEmbVac c) = _
  rw [hm, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  unfold zEmb
  have h2 : (cCE c ⊗ₖ cCE c) * (zEmbVac c ⊗ₖ zEmbVac c) = zEmbVac c ⊗ₖ zEmbVac c := by
    rw [← Matrix.mul_kronecker_mul, absorb_zEmbVac]
  rw [conjTranspose_mul, Matrix.mul_kronecker_mul]
  calc (zEmbVac c)ᴴ * (cCE c * ((vacEmb c)ᴴ * natMul c * (vacEmb c ⊗ₖ vacEmb c)) * (cCE c ⊗ₖ cCE c)) *
        (zEmbVac c ⊗ₖ zEmbVac c)
      = ((zEmbVac c)ᴴ * cCE c) * ((vacEmb c)ᴴ * natMul c * (vacEmb c ⊗ₖ vacEmb c)) *
          ((cCE c ⊗ₖ cCE c) * (zEmbVac c ⊗ₖ zEmbVac c)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [zEmbVac_absorb, h2]; simp only [Matrix.mul_assoc]

/-- **The unit of the centre is the native vacuum unit compressed to the centre and divided by `d_B^(1/2)`.** -/
theorem zUnit_eq : zUnit c = (((Real.sqrt (vacBlocks c).dB : ℝ) : ℂ))⁻¹ • ((zEmb c)ᴴ * natUnit c) := by
  have hu : cCU c = (((Real.sqrt (vacBlocks c).dB : ℝ) : ℂ))⁻¹ •
      ((vacEmb c)ᴴ * natUnit c) := by
    unfold cCU
    rw [show (centreCodeOf c).unit = _ from VacuumPassage.centreCode_unit _ _ _ _ _]
    rfl
  change (zEmbVac c)ᴴ * cCU c = _
  rw [hu, Matrix.mul_smul]
  unfold zEmb
  rw [conjTranspose_mul, Matrix.mul_assoc]

/-- **The self-passage of the centre is the native self-passage compressed to the centre.** -/
theorem zSelf_eq : zSelf c = ((zEmb c)ᴴ ⊗ₖ (zEmb c)ᴴ) * natSelf c * (zEmb c ⊗ₖ zEmb c) := by
  have hs : cCS c =
      (cCE c ⊗ₖ cCE c) *
        (((vacEmb c)ᴴ ⊗ₖ (vacEmb c)ᴴ) * natSelf c * (vacEmb c ⊗ₖ vacEmb c)) *
        (cCE c ⊗ₖ cCE c) := by
    unfold cCS cCE
    rw [show (centreCodeOf c).self = _ from VacuumPassage.centreCode_self _ _ _ _ _,
      show (centreCodeOf c).e = (vacCentre c).regular.loopProj from VacuumPassage.centreCode_e _ _ _ _ _]
    rfl
  change ((zEmbVac c)ᴴ ⊗ₖ (zEmbVac c)ᴴ) * cCS c * (zEmbVac c ⊗ₖ zEmbVac c) = _
  rw [hs]
  unfold zEmb
  have h1 : ((zEmbVac c)ᴴ ⊗ₖ (zEmbVac c)ᴴ) * (cCE c ⊗ₖ cCE c) = (zEmbVac c)ᴴ ⊗ₖ (zEmbVac c)ᴴ := by
    rw [← Matrix.mul_kronecker_mul, zEmbVac_absorb]
  have h2 : (cCE c ⊗ₖ cCE c) * (zEmbVac c ⊗ₖ zEmbVac c) = zEmbVac c ⊗ₖ zEmbVac c := by
    rw [← Matrix.mul_kronecker_mul, absorb_zEmbVac]
  rw [conjTranspose_mul, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  calc ((zEmbVac c)ᴴ ⊗ₖ (zEmbVac c)ᴴ) * ((cCE c ⊗ₖ cCE c) * (((vacEmb c)ᴴ ⊗ₖ (vacEmb c)ᴴ) * natSelf c *
        (vacEmb c ⊗ₖ vacEmb c)) * (cCE c ⊗ₖ cCE c)) * (zEmbVac c ⊗ₖ zEmbVac c)
      = (((zEmbVac c)ᴴ ⊗ₖ (zEmbVac c)ᴴ) * (cCE c ⊗ₖ cCE c)) * (((vacEmb c)ᴴ ⊗ₖ (vacEmb c)ᴴ) * natSelf c *
          (vacEmb c ⊗ₖ vacEmb c)) * ((cCE c ⊗ₖ cCE c) * (zEmbVac c ⊗ₖ zEmbVac c)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]; simp only [Matrix.mul_assoc]

/-- **The centre is a special dagger Frobenius algebra** on its own coordinates. -/
theorem z_laws : SpecialDaggerFrobeniusMatrix (zMul c) (zUnit c) 1 :=
  coord_specialDaggerFrobenius (centreVac c).toFrobeniusAlgebra

/-- **The self-passage of the centre is unitary.** -/
theorem zSelf_unitary : (zSelf c)ᴴ * zSelf c = 1 ∧ zSelf c * (zSelf c)ᴴ = 1 :=
  ⟨congrArg Coord.mat (centreVac c).self.unitary_left, congrArg Coord.mat (centreVac c).self.unitary_right⟩

/-- **The self-passage of the centre is self-adjoint.** -/
theorem zSelf_herm : (zSelf c)ᴴ = zSelf c := congrArg Coord.mat (centreVac c).self_adjoint

/-- **The self-passage of the centre is an involution.** -/
theorem zSelf_sq : zSelf c * zSelf c = 1 := by
  have h := (zSelf_unitary c).1
  rwa [zSelf_herm] at h

/-- **The centre is braided commutative**: `m s = m`. -/
theorem zMul_zSelf : zMul c * zSelf c = zMul c := congrArg Coord.mat (centreVac_comm c)

/-! ### The laws of the self-passage of the centre as matrix passages -/

/-- **The self-passage of the centre is natural for the coproduct.** -/
theorem zSelf_natMul : MatrixPassNatural (zSelf c) (successiveCablePassage (zSelf c) (zSelf c)) (zMul c)ᴴ := by
  have h := coord_passNatural (vacuum_comul_natural (centreVac c).toVacuumPassage)
  rw [coord_cable] at h
  exact h

/-- **The unit of the centre passes its self-passage literally.** -/
theorem zSelf_natUnit : MatrixPassNatural unitCarrierPassage (zSelf c) (zUnit c) := by
  have h := coord_passNatural (vacuum_unit_natural (centreVac c).toVacuumPassage)
  rw [coord_unitPassage] at h
  exact h

/-- **The self-passage of the centre satisfies the Yang–Baxter relation.** -/
theorem zSelf_YB : MatrixPassNatural (successiveCablePassage (zSelf c) (zSelf c))
    (successiveCablePassage (zSelf c) (zSelf c)) (zSelf c) := by
  have h := coord_passNatural (vacuum_self_YB (centreVac c).toVacuumPassage)
  rw [coord_cable] at h
  exact h

theorem zSelf_natLetter : MatrixPassNatural (zSelf c)ᴴ (successiveCablePassage (zSelf c)ᴴ (zSelf c)ᴴ) (zMul c)ᴴ := by
  rw [zSelf_herm]; exact zSelf_natMul c

theorem zSelf_unitLetter : MatrixPassNatural unitCarrierPassage (zSelf c)ᴴ (zUnit c) := by
  rw [zSelf_herm]; exact zSelf_natUnit c

theorem natUnit_ne_zero : natUnit c ≠ 0 := by
  intro h
  have hk : c.vacuum.k' ≠ 0 := right_ne_zero_of_mul_eq_one c.vacuum.k_mul
  apply c.cHostUnit_ne_zero
  apply PassedCarrier.hom_ext
  have h2 : PassedCarrier.mat c.cVUnit = c.vacuum.k' • PassedCarrier.mat c.cHostUnit := rfl
  change PassedCarrier.mat c.cVUnit = 0 at h
  rw [h2] at h
  exact (smul_eq_zero.mp h).resolve_left hk

theorem natUnit_natZ : natZ c * natUnit c = natUnit c :=
  congrArg Coord.mat (RangeCentre.unit_sepMorW (natRC c))

/-- **The centre is not zero.** -/
theorem zDim_pos : 0 < zDim c := by
  rcases Nat.eq_zero_or_pos (zDim c) with h | h
  · exfalso
    apply natUnit_ne_zero c
    have hZ : natZ c = 0 := by
      rw [← zEmb_proj]
      ext i j
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro x _
      exact absurd x.2 (by omega)
    rw [← natUnit_natZ, hZ, Matrix.zero_mul]
  · exact h

/-! ### The passages of the fine strands through the centre -/

theorem cPass_natZ (p : Bool) :
    (c.cw (.letter p) ◁ cZ c) ≫ c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw = c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw ≫ (cZ c ▷ c.cw (.letter p)) := by
  have hn := c.vacuum.natural_sepMorW p
  rw [c.crossings_Xs p] at hn
  have h1 := ((opens_Z c).whiskerLeft ⟨.letter p⟩).comp (c.opens_pass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw)
  have h2 := (c.opens_pass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw).comp ((opens_Z c).whiskerRight ⟨.letter p⟩)
  exact Opens.eq c.r_pos h1 h2 hn

theorem cPass_natMul (p : Bool) :
    (c.cw (.letter p) ◁ c.cVMul) ≫ c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw =
      cablePass' (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw) (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw) ≫ (c.cVMul ▷ c.cw (.letter p)) := by
  have hn := c.vacuum.natural_mul p
  rw [c.crossings_Xs p] at hn
  have h1 := (c.opens_VMul.whiskerLeft ⟨.letter p⟩).comp (c.opens_pass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw)
  have h2 := (c.opens_pass p (.tensor SymPlGH.Evaluation.Odd.Fine.FineCut.hw SymPlGH.Evaluation.Odd.Fine.FineCut.hw)).comp (c.opens_VMul.whiskerRight ⟨.letter p⟩)
  exact Opens.eq c.r_pos h1 h2 hn

theorem cPass_natUnit (p : Bool) :
    (c.cw (.letter p) ◁ c.cVUnit) ≫ c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw = c.cPass p .empty ≫ (c.cVUnit ▷ c.cw (.letter p)) := by
  have hn := c.vacuum.natural_unit p
  rw [c.crossings_Xs p] at hn
  have h1 := (c.opens_VUnit.whiskerLeft ⟨.letter p⟩).comp (c.opens_pass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw)
  have h2 := (c.opens_pass p .empty).comp (c.opens_VUnit.whiskerRight ⟨.letter p⟩)
  exact Opens.eq c.r_pos h1 h2 hn

theorem cPass_unitary (p : Bool) :
    PassedCarrier.adj (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw) ≫ c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw = 𝟙 _ ∧
      c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw ≫ PassedCarrier.adj (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw) = 𝟙 _ := by
  have hu := (d.fineDetector c.R c.hV c.hp c.pass p).unitary c.strands.hostObj
  have hu' := (d.fineDetector c.R c.hV c.hp c.pass p).unitary' c.strands.hostObj
  exact ⟨Opens.eq c.r_pos ((c.opens_pass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw).adjoint.comp (c.opens_pass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw)) (Opens.id _) hu,
    Opens.eq c.r_pos ((c.opens_pass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw).comp (c.opens_pass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw).adjoint) (Opens.id _) hu'⟩

/-- The coordinates of a fine strand. -/
abbrev labCoord (_c : SymPlGH.Evaluation.Odd.Fine.FineCut d) (p : Bool) : Coord := ⟨FineProbeLabel S T p⟩

/-- The passage of a fine strand through the host, native. -/
abbrev strandHost (p : Bool) : labCoord c p ⊗ hostCoord c ⟶ hostCoord c ⊗ labCoord c p :=
  Coord.ofMat (PassedCarrier.mat (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw))

/-- **The native passage of the host through a fine strand**: the inverse of the passage of the strand through
the host. -/
abbrev hostStrand (p : Bool) : hostCoord c ⊗ labCoord c p ⟶ labCoord c p ⊗ hostCoord c :=
  Coord.dagger.adjoint (strandHost c p)

/-- The isometry onto the centre as an arrow of coordinate spaces. -/
abbrev zIso : (⟨Fin (zDim c)⟩ : Coord) ⟶ hostCoord c := zIsoVac c ≫ vacIso c

theorem zIso_iso : zIso c ≫ Coord.dagger.adjoint (zIso c) = 𝟙 _ := zEmb_iso c

theorem zIso_proj : Coord.dagger.adjoint (zIso c) ≫ zIso c = Coord.ofMat (X := hostCoord c) (natZ c) := zEmb_proj c

theorem hostStrand_natZ (p : Bool) :
    ((Coord.dagger.adjoint (zIso c) ≫ zIso c) ▷ labCoord c p) ≫ hostStrand c p =
      hostStrand c p ≫ (labCoord c p ◁ (Coord.dagger.adjoint (zIso c) ≫ zIso c)) := by
  rw [zIso_proj]
  have h : (labCoord c p ◁ Coord.ofMat (X := hostCoord c) (natZ c)) ≫ strandHost c p =
      strandHost c p ≫ (Coord.ofMat (X := hostCoord c) (natZ c) ▷ labCoord c p) :=
    congrArg PassedCarrier.mat (cPass_natZ c p)
  have h' := congrArg Coord.dagger.adjoint h
  simp only [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft, Coord.dagger.adjoint_whiskerRight] at h'
  have hz : Coord.dagger.adjoint (Coord.ofMat (X := hostCoord c) (Y := hostCoord c) (natZ c)) =
      Coord.ofMat (natZ c) := natZ_herm c
  rw [hz] at h'
  exact h'.symm

theorem hostStrand_unitary (p : Bool) :
    Coord.dagger.adjoint (hostStrand c p) ≫ hostStrand c p = 𝟙 _ ∧
      hostStrand c p ≫ Coord.dagger.adjoint (hostStrand c p) = 𝟙 _ := by
  rw [Coord.dagger.adjoint_adjoint]
  exact ⟨congrArg PassedCarrier.mat (cPass_unitary c p).2, congrArg PassedCarrier.mat (cPass_unitary c p).1⟩

/-- **The passage of the centre through a fine strand**, the native passage of the host through the strand
compressed to the centre. -/
def zStrand (p : Bool) : Matrix (FineProbeLabel S T p × Fin (zDim c)) (Fin (zDim c) × FineProbeLabel S T p) ℂ :=
  Coord.mat (compressPass (D := Coord.dagger) (hostStrand c p) (zIso c))

theorem zStrand_unitary (p : Bool) : (zStrand c p)ᴴ * zStrand c p = 1 ∧ zStrand c p * (zStrand c p)ᴴ = 1 := by
  have h := compress_unitary (hostStrand c p) (zIso c) (zIso_iso c) (hostStrand_unitary c p).1
    (hostStrand_unitary c p).2 (hostStrand_natZ c p)
  exact ⟨congrArg Coord.mat h.2, congrArg Coord.mat h.1⟩

theorem hostStrand_natMul (p : Bool) :
    (Coord.dagger.adjoint (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c) (natMul c)) ▷
        labCoord c p) ≫ cableOf (hostStrand c p) =
      hostStrand c p ≫ (labCoord c p ◁
        Coord.dagger.adjoint (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c) (natMul c))) := by
  have h : (labCoord c p ◁ Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c) (natMul c)) ≫
      strandHost c p = cablePass' (strandHost c p) (strandHost c p) ≫
        (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c) (natMul c) ▷ labCoord c p) :=
    congrArg PassedCarrier.mat (cPass_natMul c p)
  have h' := congrArg Coord.dagger.adjoint h
  simp only [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft, Coord.dagger.adjoint_whiskerRight,
    cable_adjoint] at h'
  simp only [cableOf, Category.assoc]
  exact h'.symm

theorem hostStrand_natUnit (p : Bool) :
    (Coord.ofMat (X := 𝟙_ Coord) (Y := hostCoord c) (natUnit c) ▷ labCoord c p) ≫ hostStrand c p =
      ((λ_ (labCoord c p)).hom ≫ (ρ_ (labCoord c p)).inv) ≫
        (labCoord c p ◁ Coord.ofMat (X := 𝟙_ Coord) (Y := hostCoord c) (natUnit c)) := by
  have h : (labCoord c p ◁ Coord.ofMat (X := 𝟙_ Coord) (Y := hostCoord c) (natUnit c)) ≫ strandHost c p =
      ((ρ_ (labCoord c p)).hom ≫ (λ_ (labCoord c p)).inv) ≫
        (Coord.ofMat (X := 𝟙_ Coord) (Y := hostCoord c) (natUnit c) ▷ labCoord c p) :=
    congrArg PassedCarrier.mat (cPass_natUnit c p)
  have hu : strandHost c p ≫ hostStrand c p = 𝟙 _ := by
    have h0 := (hostStrand_unitary c p).1
    rwa [Coord.dagger.adjoint_adjoint] at h0
  have h2 : ((ρ_ (labCoord c p)).hom ≫ (λ_ (labCoord c p)).inv) ≫
      (Coord.ofMat (X := 𝟙_ Coord) (Y := hostCoord c) (natUnit c) ▷ labCoord c p) ≫ hostStrand c p =
      labCoord c p ◁ Coord.ofMat (X := 𝟙_ Coord) (Y := hostCoord c) (natUnit c) := by
    rw [← Category.assoc, ← h, Category.assoc, hu, Category.comp_id]
  rw [← h2]
  simp

/-- **The passage of the centre through a fine strand is natural for the coproduct of the centre.** -/
theorem zStrand_natMul (p : Bool) :
    MatrixPassNatural (zStrand c p) (successiveCablePassage (zStrand c p) (zStrand c p)) (zMul c)ᴴ := by
  have iso2 : (zIso c ⊗ₘ zIso c) ≫ Coord.dagger.adjoint (zIso c ⊗ₘ zIso c) = 𝟙 _ := by
    rw [adjoint_tensorHom_split, tensorHom_comp_tensorHom, zIso_iso, MonoidalCategory.id_tensorHom_id]
  have h := compress_natural (hostStrand c p) (zIso c) (zIso_iso c) (hostStrand_natZ c p)
    (cableOf (hostStrand c p)) (zIso c ⊗ₘ zIso c) iso2
    (compress_cable_nat (hostStrand c p) (zIso c) (zIso_iso c) (hostStrand_natZ c p)) (hostStrand_natMul c p)
  rw [compress_cable (hostStrand c p) (zIso c) (zIso_iso c) (hostStrand_natZ c p)] at h
  have h2 := coord_passNatural h
  rw [coord_cable] at h2
  have e : (zMul c)ᴴ = ((Real.sqrt (vacBlocks c).dB : ℝ) : ℂ) •
      Coord.mat (zIso c ≫ Coord.dagger.adjoint (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c)
        (natMul c)) ≫ Coord.dagger.adjoint (zIso c ⊗ₘ zIso c)) := by
    rw [zMul_eq, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    change _ = (zEmb c ⊗ₖ zEmb c)ᴴ * (natMul c)ᴴ * zEmb c
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e]
  exact passNatural_smul _ h2

/-- **The unit of the centre passes a fine strand literally.** -/
theorem zStrand_natUnit (p : Bool) : MatrixPassNatural unitCarrierPassage (zStrand c p) (zUnit c) := by
  have iso0 : 𝟙 (𝟙_ Coord) ≫ Coord.dagger.adjoint (𝟙 (𝟙_ Coord)) = 𝟙 _ := by
    rw [Coord.dagger.adjoint_id, Category.comp_id]
  have nat0 : ((Coord.dagger.adjoint (𝟙 (𝟙_ Coord)) ≫ 𝟙 (𝟙_ Coord)) ▷ labCoord c p) ≫
      ((λ_ (labCoord c p)).hom ≫ (ρ_ (labCoord c p)).inv) =
      ((λ_ (labCoord c p)).hom ≫ (ρ_ (labCoord c p)).inv) ≫
        (labCoord c p ◁ (Coord.dagger.adjoint (𝟙 (𝟙_ Coord)) ≫ 𝟙 (𝟙_ Coord))) := by
    simp [Coord.dagger.adjoint_id]
  have h := compress_natural ((λ_ (labCoord c p)).hom ≫ (ρ_ (labCoord c p)).inv) (𝟙 (𝟙_ Coord)) iso0 nat0
    (hostStrand c p) (zIso c) (zIso_iso c) (hostStrand_natZ c p) (hostStrand_natUnit c p)
  have e0 : compressPass (D := Coord.dagger) ((λ_ (labCoord c p)).hom ≫ (ρ_ (labCoord c p)).inv) (𝟙 (𝟙_ Coord)) =
      (λ_ (labCoord c p)).hom ≫ (ρ_ (labCoord c p)).inv := by
    unfold compressPass
    simp [Coord.dagger.adjoint_id]
  rw [e0] at h
  have h2 := coord_passNatural h
  rw [coord_unitPassage] at h2
  have e : zUnit c = (((Real.sqrt (vacBlocks c).dB : ℝ) : ℂ))⁻¹ •
      Coord.mat (𝟙 (𝟙_ Coord) ≫ Coord.ofMat (X := 𝟙_ Coord) (Y := hostCoord c) (natUnit c) ≫
        Coord.dagger.adjoint (zIso c)) := by
    rw [zUnit_eq]
    congr 1
    change _ = (zEmb c)ᴴ * natUnit c * 1
    rw [Matrix.mul_one]
  rw [e]
  exact passNatural_smul _ h2

theorem cPass_natSelf (p : Bool) :
    (c.cw (.letter p) ◁ c.cSelf) ≫ cablePass' (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw)
        (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw) =
      cablePass' (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw) (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw) ≫
        (c.cSelf ▷ c.cw (.letter p)) := by
  have hn := c.vacuum.natural_self p
  rw [c.crossings_Xs p] at hn
  have h1 := (c.opens_self.whiskerLeft ⟨.letter p⟩).comp
    (c.opens_pass p (.tensor SymPlGH.Evaluation.Odd.Fine.FineCut.hw SymPlGH.Evaluation.Odd.Fine.FineCut.hw))
  have h2 := (c.opens_pass p (.tensor SymPlGH.Evaluation.Odd.Fine.FineCut.hw SymPlGH.Evaluation.Odd.Fine.FineCut.hw)).comp
    (c.opens_self.whiskerRight ⟨.letter p⟩)
  exact Opens.eq c.r_pos h1 h2 hn

theorem hostStrand_natSelf (p : Bool) :
    (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c) (natSelf c) ▷ labCoord c p) ≫
        cableOf (hostStrand c p) =
      cableOf (hostStrand c p) ≫
        (labCoord c p ◁ Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c) (natSelf c)) := by
  have h : (labCoord c p ◁ Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c)
        (natSelf c)) ≫ cablePass' (strandHost c p) (strandHost c p) =
      cablePass' (strandHost c p) (strandHost c p) ≫
        (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c) (natSelf c) ▷
          labCoord c p) :=
    congrArg PassedCarrier.mat (cPass_natSelf c p)
  have h' := congrArg Coord.dagger.adjoint h
  simp only [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft, Coord.dagger.adjoint_whiskerRight,
    cable_adjoint] at h'
  have hs : Coord.dagger.adjoint (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c)
      (natSelf c)) = Coord.ofMat (natSelf c) := (natRC c).self_adjoint
  rw [hs] at h'
  simp only [cableOf, Category.assoc] at h' ⊢
  exact h'.symm

/-- **The passages of the centre through a strand satisfy the Yang–Baxter relation with the self-passage.** -/
theorem zStrand_YB (p : Bool) : MatrixPassNatural (successiveCablePassage (zStrand c p) (zStrand c p))
    (successiveCablePassage (zStrand c p) (zStrand c p)) (zSelf c) := by
  have iso2 : (zIso c ⊗ₘ zIso c) ≫ Coord.dagger.adjoint (zIso c ⊗ₘ zIso c) = 𝟙 _ := by
    rw [adjoint_tensorHom_split, tensorHom_comp_tensorHom, zIso_iso, MonoidalCategory.id_tensorHom_id]
  have nat2 := compress_cable_nat (hostStrand c p) (zIso c) (zIso_iso c) (hostStrand_natZ c p)
  have h := compress_natural (cableOf (hostStrand c p)) (zIso c ⊗ₘ zIso c) iso2 nat2
    (cableOf (hostStrand c p)) (zIso c ⊗ₘ zIso c) iso2 nat2 (hostStrand_natSelf c p)
  rw [compress_cable (hostStrand c p) (zIso c) (zIso_iso c) (hostStrand_natZ c p)] at h
  have h2 := coord_passNatural h
  rw [coord_cable] at h2
  have e : zSelf c = Coord.mat ((zIso c ⊗ₘ zIso c) ≫
      Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c) (natSelf c) ≫
        Coord.dagger.adjoint (zIso c ⊗ₘ zIso c)) := by
    rw [zSelf_eq]
    change _ = (zEmb c ⊗ₖ zEmb c)ᴴ * natSelf c * (zEmb c ⊗ₖ zEmb c)
    rw [conjTranspose_kronecker]
  rw [e]
  exact h2

/-! ### The passage of the fine reference through the centre -/

/-- The compressed passage of the fine reference through the host of the cut. -/
abbrev hostRef : Matrix ((FineProbeLabel S T true × FineProbeLabel S T false) × Fin c.k)
    (Fin c.k × (FineProbeLabel S T true × FineProbeLabel S T false)) ℂ :=
  d.codeFamily.compPass ((d.strandCarrier true).tensor (d.strandCarrier false)) c.sort c.R.ι

theorem hostRef_unitary : (hostRef c)ᴴ * hostRef c = 1 ∧ hostRef c * (hostRef c)ᴴ = 1 :=
  d.codeFamily.compPass_unitary _ c.sort c.R.ι c.R.iso (c.R.comm _)

theorem hostRef_natZ : hostRef c * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ natZ c) =
    (natZ c ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * hostRef c :=
  (matrixCarrierNaturality_iff_block _ _ _).mpr fun a b =>
    CodeFamily.Carrier.Hom.compPass c.R (PassedCarrier.nat (cZ c)) a b

/-- The coordinates of the fine reference. -/
abbrev refCoord (c₀ : SymPlGH.Evaluation.Odd.Fine.FineCut d) : Coord := ⟨Fin c₀.k⟩

/-- The passage of the fine reference through the host, as an arrow. -/
abbrev refHost : refCoord c ⊗ hostCoord c ⟶ hostCoord c ⊗ refCoord c := Coord.ofMat (hostRef c)

/-- The passage of the host through the fine reference, the inverse of `refHost`. -/
abbrev hostRefPass : hostCoord c ⊗ refCoord c ⟶ refCoord c ⊗ hostCoord c := Coord.dagger.adjoint (refHost c)

theorem hostRefPass_unitary :
    Coord.dagger.adjoint (hostRefPass c) ≫ hostRefPass c = 𝟙 _ ∧
      hostRefPass c ≫ Coord.dagger.adjoint (hostRefPass c) = 𝟙 _ := by
  rw [Coord.dagger.adjoint_adjoint]
  exact ⟨(hostRef_unitary c).1, (hostRef_unitary c).2⟩

theorem hostRefPass_natZ :
    ((Coord.dagger.adjoint (zIso c) ≫ zIso c) ▷ refCoord c) ≫ hostRefPass c =
      hostRefPass c ≫ (refCoord c ◁ (Coord.dagger.adjoint (zIso c) ≫ zIso c)) := by
  rw [zIso_proj]
  show (hostRef c)ᴴ * (natZ c ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) =
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ natZ c) * (hostRef c)ᴴ
  have h := congrArg conjTranspose (hostRef_natZ c)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    natZ_herm] at h
  exact h.symm

theorem hostRefPass_natMul :
    (Coord.dagger.adjoint (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c) (natMul c)) ▷
        refCoord c) ≫ cableOf (hostRefPass c) =
      hostRefPass c ≫ (refCoord c ◁
        Coord.dagger.adjoint (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c) (natMul c))) := by
  have h := compPass_coproductNatural_of_hom c.R ((d.strandCarrier true).tensor (d.strandCarrier false))
    (PassedCarrier.nat c.cVMul)
  change MatrixPassNatural (Coord.mat (hostRefPass c))
    (successiveCablePassage (Coord.mat (hostRefPass c)) (Coord.mat (hostRefPass c)))
    (Coord.mat (Coord.dagger.adjoint (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c)
      (natMul c)))) at h
  rw [← coord_cable] at h
  exact h

theorem hostRefPass_natUnit :
    (Coord.ofMat (X := 𝟙_ Coord) (Y := hostCoord c) (natUnit c) ▷ refCoord c) ≫ hostRefPass c =
      ((λ_ (refCoord c)).hom ≫ (ρ_ (refCoord c)).inv) ≫
        (refCoord c ◁ Coord.ofMat (X := 𝟙_ Coord) (Y := hostCoord c) (natUnit c)) := by
  have h := compPass_unitNatural c.R ((d.strandCarrier true).tensor (d.strandCarrier false))
    (PassedCarrier.nat c.cVUnit)
  rw [← coord_unitPassage (refCoord c)] at h
  exact h

theorem refHost_natRef :
    (Coord.dagger.adjoint (Coord.ofMat (X := refCoord c ⊗ refCoord c) (Y := refCoord c)
        (d.codeFamily.compMulOf c.sort c.R.ι)) ▷ hostCoord c) ≫ cableOf (refHost c) =
      refHost c ≫ (hostCoord c ◁ Coord.dagger.adjoint (Coord.ofMat (X := refCoord c ⊗ refCoord c)
        (Y := refCoord c) (d.codeFamily.compMulOf c.sort c.R.ι))) := by
  have h := compPass_natK c.R ((d.strandCarrier true).tensor (d.strandCarrier false))
  change MatrixPassNatural (Coord.mat (refHost c))
    (successiveCablePassage (Coord.mat (refHost c)) (Coord.mat (refHost c))) _ at h
  rw [← coord_cable] at h
  exact h

theorem refHost_unitRef :
    (Coord.ofMat (X := 𝟙_ Coord) (Y := refCoord c) c.R.unitCol ▷ hostCoord c) ≫ refHost c =
      ((λ_ (hostCoord c)).hom ≫ (ρ_ (hostCoord c)).inv) ≫
        (hostCoord c ◁ Coord.ofMat (X := 𝟙_ Coord) (Y := refCoord c) c.R.unitCol) := by
  have h := compPass_unitK c.R ((d.strandCarrier true).tensor (d.strandCarrier false))
  rw [← coord_unitPassage (hostCoord c)] at h
  exact h

/-- The coproduct-dual of the fine reference: its product as an arrow. -/
abbrev refMulArrow : refCoord c ⊗ refCoord c ⟶ refCoord c :=
  Coord.ofMat (X := refCoord c ⊗ refCoord c) (Y := refCoord c) (d.codeFamily.compMulOf c.sort c.R.ι)

/-- The unit of the fine reference as an arrow. -/
abbrev refUnitArrow : 𝟙_ Coord ⟶ refCoord c := Coord.ofMat (X := 𝟙_ Coord) (Y := refCoord c) c.R.unitCol

/-- The coordinates of the centre. -/
abbrev zCoord : Coord := ⟨Fin (zDim c)⟩

/-- The passage of the centre through the fine reference, as an arrow. -/
abbrev zRefAdj : (⟨Fin (zDim c)⟩ : Coord) ⊗ refCoord c ⟶ refCoord c ⊗ (⟨Fin (zDim c)⟩ : Coord) :=
  compressPass (D := Coord.dagger) (hostRefPass c) (zIso c)

/-- **The passage of the fine reference through the centre**: the inverse of the compression to the centre of
the passage of the host through the fine reference. -/
def zRef : Matrix (Fin (zDim c) × Fin c.k) (Fin c.k × Fin (zDim c)) ℂ :=
  Coord.mat (Coord.dagger.adjoint (zRefAdj c))

theorem zRef_conjTranspose : (zRef c)ᴴ = Coord.mat (zRefAdj c) := conjTranspose_conjTranspose _

theorem zRef_unitary : (zRef c)ᴴ * zRef c = 1 ∧ zRef c * (zRef c)ᴴ = 1 := by
  have h := compress_unitary (hostRefPass c) (zIso c) (zIso_iso c) (hostRefPass_unitary c).1
    (hostRefPass_unitary c).2 (hostRefPass_natZ c)
  rw [zRef_conjTranspose]
  exact ⟨congrArg Coord.mat h.1, congrArg Coord.mat h.2⟩

/-- **The centre passes the fine reference naturally for its coproduct.** -/
theorem zRef_natMul : MatrixPassNatural (zRef c)ᴴ (successiveCablePassage (zRef c)ᴴ (zRef c)ᴴ) (zMul c)ᴴ := by
  have iso2 : (zIso c ⊗ₘ zIso c) ≫ Coord.dagger.adjoint (zIso c ⊗ₘ zIso c) = 𝟙 _ := by
    rw [adjoint_tensorHom_split, tensorHom_comp_tensorHom, zIso_iso, MonoidalCategory.id_tensorHom_id]
  have h := compress_natural (hostRefPass c) (zIso c) (zIso_iso c) (hostRefPass_natZ c)
    (cableOf (hostRefPass c)) (zIso c ⊗ₘ zIso c) iso2
    (compress_cable_nat (hostRefPass c) (zIso c) (zIso_iso c) (hostRefPass_natZ c)) (hostRefPass_natMul c)
  rw [compress_cable (hostRefPass c) (zIso c) (zIso_iso c) (hostRefPass_natZ c)] at h
  have h2 := coord_passNatural h
  rw [coord_cable] at h2
  have e : (zMul c)ᴴ = ((Real.sqrt (vacBlocks c).dB : ℝ) : ℂ) •
      Coord.mat (zIso c ≫ Coord.dagger.adjoint (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c)
        (natMul c)) ≫ Coord.dagger.adjoint (zIso c ⊗ₘ zIso c)) := by
    rw [zMul_eq, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    change _ = (zEmb c ⊗ₖ zEmb c)ᴴ * (natMul c)ᴴ * zEmb c
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, zRef_conjTranspose]
  exact passNatural_smul _ h2

/-- **The unit of the centre passes the fine reference literally.** -/
theorem zRef_natUnit : MatrixPassNatural unitCarrierPassage (zRef c)ᴴ (zUnit c) := by
  have iso0 : 𝟙 (𝟙_ Coord) ≫ Coord.dagger.adjoint (𝟙 (𝟙_ Coord)) = 𝟙 _ := by
    rw [Coord.dagger.adjoint_id, Category.comp_id]
  have nat0 : ((Coord.dagger.adjoint (𝟙 (𝟙_ Coord)) ≫ 𝟙 (𝟙_ Coord)) ▷ refCoord c) ≫
      ((λ_ (refCoord c)).hom ≫ (ρ_ (refCoord c)).inv) =
      ((λ_ (refCoord c)).hom ≫ (ρ_ (refCoord c)).inv) ≫
        (refCoord c ◁ (Coord.dagger.adjoint (𝟙 (𝟙_ Coord)) ≫ 𝟙 (𝟙_ Coord))) := by
    simp [Coord.dagger.adjoint_id]
  have h := compress_natural ((λ_ (refCoord c)).hom ≫ (ρ_ (refCoord c)).inv) (𝟙 (𝟙_ Coord)) iso0 nat0
    (hostRefPass c) (zIso c) (zIso_iso c) (hostRefPass_natZ c) (hostRefPass_natUnit c)
  have e0 : compressPass (D := Coord.dagger) ((λ_ (refCoord c)).hom ≫ (ρ_ (refCoord c)).inv) (𝟙 (𝟙_ Coord)) =
      (λ_ (refCoord c)).hom ≫ (ρ_ (refCoord c)).inv := by
    unfold compressPass
    simp [Coord.dagger.adjoint_id]
  rw [e0] at h
  have h2 := coord_passNatural h
  rw [coord_unitPassage] at h2
  have e : zUnit c = (((Real.sqrt (vacBlocks c).dB : ℝ) : ℂ))⁻¹ •
      Coord.mat (𝟙 (𝟙_ Coord) ≫ Coord.ofMat (X := 𝟙_ Coord) (Y := hostCoord c) (natUnit c) ≫
        Coord.dagger.adjoint (zIso c)) := by
    rw [zUnit_eq]
    congr 1
    change _ = (zEmb c)ᴴ * natUnit c * 1
    rw [Matrix.mul_one]
  rw [e, zRef_conjTranspose]
  exact passNatural_smul _ h2

/-- **The fine reference passes the centre naturally for its coproduct.** -/
theorem zRef_passMul : MatrixPassNatural (zRef c) (successiveCablePassage (zRef c) (zRef c))
    (d.codeFamily.compMulOf c.sort c.R.ι)ᴴ := by
  have hg : (hostCoord c ◁ refMulArrow c) ≫ hostRefPass c =
      cablePass' (hostRefPass c) (hostRefPass c) ≫ (refMulArrow c ▷ hostCoord c) := by
    have h := congrArg Coord.dagger.adjoint (refHost_natRef c)
    simp only [cableOf, Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft,
      Coord.dagger.adjoint_whiskerRight, Coord.dagger.adjoint_associator,
      adjoint_associator_inv (D := Coord.dagger), Coord.dagger.adjoint_adjoint, Category.assoc] at h
    simp only [cablePass', Category.assoc]
    exact h.symm
  have h1 := compress_passed (D := Coord.dagger) (cablePass' (hostRefPass c) (hostRefPass c)) (hostRefPass c)
    (zIso c) hg
  rw [compress_cablePass' (hostRefPass c) (hostRefPass c) (zIso c) (zIso_iso c) (hostRefPass_natZ c)
    (hostRefPass_natZ c)] at h1
  have h2 := congrArg Coord.dagger.adjoint h1
  simp only [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft, Coord.dagger.adjoint_whiskerRight,
    cable_adjoint] at h2
  have h3 : (Coord.dagger.adjoint (refMulArrow c) ▷ _) ≫ cableOf (Coord.dagger.adjoint (zRefAdj c)) =
      Coord.dagger.adjoint (zRefAdj c) ≫ (_ ◁ Coord.dagger.adjoint (refMulArrow c)) := by
    simp only [cableOf, Category.assoc] at h2 ⊢
    exact h2.symm
  have h4 := coord_passNatural h3
  rw [coord_cable] at h4
  exact h4

/-- **The unit of the fine reference passes the centre literally.** -/
theorem zRef_refUnit : MatrixPassNatural unitCarrierPassage (zRef c) c.R.unitCol := by
  have hu : refHost c ≫ hostRefPass c = 𝟙 _ := by
    have h0 := (hostRefPass_unitary c).1
    rwa [Coord.dagger.adjoint_adjoint] at h0
  have hg : (hostCoord c ◁ refUnitArrow c) ≫ hostRefPass c = ((ρ_ (hostCoord c)).hom ≫ (λ_ (hostCoord c)).inv) ≫
      (refUnitArrow c ▷ hostCoord c) := by
    have h := refHost_unitRef c
    have h' : ((ρ_ (hostCoord c)).hom ≫ (λ_ (hostCoord c)).inv) ≫ (refUnitArrow c ▷ hostCoord c) ≫ refHost c ≫
        hostRefPass c = (hostCoord c ◁ refUnitArrow c) ≫ hostRefPass c := by
      rw [reassoc_of% h]; simp
    rw [← h', hu, Category.comp_id]
  have h1 := compress_passed (D := Coord.dagger) ((ρ_ (hostCoord c)).hom ≫ (λ_ (hostCoord c)).inv)
    (hostRefPass c) (zIso c) hg
  rw [compress_unitPass (zIso c) (zIso_iso c)] at h1
  have hq : zRefAdj c ≫ Coord.dagger.adjoint (zRefAdj c) = 𝟙 _ :=
    (compress_unitary (hostRefPass c) (zIso c) (zIso_iso c) (hostRefPass_unitary c).1
      (hostRefPass_unitary c).2 (hostRefPass_natZ c)).2
  have h3 : (refUnitArrow c ▷ _) ≫ Coord.dagger.adjoint (zRefAdj c) =
      ((λ_ (⟨Fin (zDim c)⟩ : Coord)).hom ≫ (ρ_ (⟨Fin (zDim c)⟩ : Coord)).inv) ≫ (_ ◁ refUnitArrow c) := by
    have h' : ((ρ_ (⟨Fin (zDim c)⟩ : Coord)).hom ≫ (λ_ (⟨Fin (zDim c)⟩ : Coord)).inv) ≫ (refUnitArrow c ▷ _) ≫
        Coord.dagger.adjoint (zRefAdj c) = (_ ◁ refUnitArrow c) := by
      rw [← Category.assoc, ← h1, Category.assoc, hq, Category.comp_id]
    rw [← h']
    simp
  have h4 := coord_passNatural h3
  rw [coord_unitPassage] at h4
  exact h4

/-! ### The braid of the self-passage of the centre with the passage of the fine reference -/

theorem hostHost_natSelf :
    successiveCarrierPassage (hostRef c) (hostRef c) * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ natSelf c) =
      (natSelf c ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * successiveCarrierPassage (hostRef c) (hostRef c) := by
  rw [← CodeFamily.compPass_tensor c.R]
  exact (matrixCarrierNaturality_iff_block _ _ _).mpr fun a b =>
    CodeFamily.Carrier.Hom.compPass c.R (PassedCarrier.nat c.cSelf) a b

theorem refHost_natSelf :
    (refCoord c ◁ Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c) (natSelf c)) ≫
        cablePass' (refHost c) (refHost c) =
      cablePass' (refHost c) (refHost c) ≫
        (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c) (natSelf c) ▷ refCoord c) := by
  have e := coord_cablePassMat (refHost c) (refHost c)
  apply Coord.hom_ext
  rw [Coord.mat_comp, Coord.mat_comp, e]
  exact hostHost_natSelf c

theorem hostRefPass_natSelf :
    (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c) (natSelf c) ▷ refCoord c) ≫
        cableOf (hostRefPass c) =
      cableOf (hostRefPass c) ≫
        (refCoord c ◁ Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c) (natSelf c)) := by
  have h := congrArg Coord.dagger.adjoint (refHost_natSelf c)
  simp only [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft, Coord.dagger.adjoint_whiskerRight,
    cable_adjoint] at h
  have hs : Coord.dagger.adjoint (Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c)
      (natSelf c)) = Coord.ofMat (natSelf c) := (natRC c).self_adjoint
  rw [hs] at h
  simp only [cableOf, Category.assoc] at h ⊢
  exact h.symm

/-- **The self-passage of the centre braids with the passage of the fine reference.** -/
theorem zSelf_braid : MatrixPassNatural (successiveCablePassage (zRef c) (zSelf c))
    (successiveCablePassage (zSelf c) (zRef c)) (zRef c) := by
  have iso2 : (zIso c ⊗ₘ zIso c) ≫ Coord.dagger.adjoint (zIso c ⊗ₘ zIso c) = 𝟙 _ := by
    rw [adjoint_tensorHom_split, tensorHom_comp_tensorHom, zIso_iso, MonoidalCategory.id_tensorHom_id]
  have nat2 := compress_cable_nat (hostRefPass c) (zIso c) (zIso_iso c) (hostRefPass_natZ c)
  have h := compress_natural (cableOf (hostRefPass c)) (zIso c ⊗ₘ zIso c) iso2 nat2
    (cableOf (hostRefPass c)) (zIso c ⊗ₘ zIso c) iso2 nat2 (hostRefPass_natSelf c)
  rw [compress_cable (hostRefPass c) (zIso c) (zIso_iso c) (hostRefPass_natZ c)] at h
  have es : (zIso c ⊗ₘ zIso c) ≫
      Coord.ofMat (X := hostCoord c ⊗ hostCoord c) (Y := hostCoord c ⊗ hostCoord c) (natSelf c) ≫
        Coord.dagger.adjoint (zIso c ⊗ₘ zIso c) = (centreVac c).self.map := by
    apply Coord.hom_ext
    change _ = zSelf c
    rw [zSelf_eq]
    change (zEmb c ⊗ₖ zEmb c)ᴴ * natSelf c * (zEmb c ⊗ₖ zEmb c) = _
    rw [conjTranspose_kronecker]
  rw [es] at h
  have hb := braid_of_adjoint_natural (D := Coord.dagger) (Coord.dagger.adjoint (zRefAdj c)) (centreVac c).self.map
    (centreVac c).self_adjoint (by rw [Coord.dagger.adjoint_adjoint]; exact h)
  have h4 := coord_passNatural hb
  erw [coord_cableTwo, coord_cableTwo] at h4
  exact h4

/-! ### The braid of the passages of a strand with the passage of the fine reference -/

/-- The passage of the fine reference through a fine strand, as an arrow. -/
abbrev refStrandArrow (p : Bool) : refCoord c ⊗ labCoord c p ⟶ labCoord c p ⊗ refCoord c :=
  Coord.ofMat (d.strandPassages c.R p)

theorem strandHost_natRef (p : Bool) :
    (refCoord c ◁ strandHost c p) ≫ cablePass' (refHost c) (refStrandArrow c p) =
      cablePass' (refStrandArrow c p) (refHost c) ≫ (strandHost c p ▷ refCoord c) := by
  apply Coord.hom_ext
  rw [Coord.mat_comp, Coord.mat_comp, coord_cablePassMat, coord_cablePassMat]
  have h : d.codeFamily.compPass (((d.strandCarrier true).tensor (d.strandCarrier false)).tensor
      (d.strandCarrier p)) c.sort c.R.ι *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ Coord.mat (strandHost c p)) =
      (Coord.mat (strandHost c p) ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) *
        d.codeFamily.compPass ((d.strandCarrier p).tensor ((d.strandCarrier true).tensor (d.strandCarrier false)))
          c.sort c.R.ι :=
    (matrixCarrierNaturality_iff_block _ _ _).mpr fun a b =>
      CodeFamily.Carrier.Hom.compPass c.R (PassedCarrier.nat (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw)) a b
  rw [CodeFamily.compPass_tensor c.R ((d.strandCarrier true).tensor (d.strandCarrier false)) (d.strandCarrier p),
    CodeFamily.compPass_tensor c.R (d.strandCarrier p) ((d.strandCarrier true).tensor (d.strandCarrier false))] at h
  exact h

theorem refHost_natStrand (p : Bool) :
    (refHost c ▷ labCoord c p) ≫ cableTwo (hostStrand c p) (refStrandArrow c p) =
      cableTwo (refStrandArrow c p) (hostStrand c p) ≫ (labCoord c p ◁ refHost c) := by
  have hu : strandHost c p ≫ hostStrand c p = 𝟙 _ := by
    have h0 := (hostStrand_unitary c p).1
    rwa [Coord.dagger.adjoint_adjoint] at h0
  have hu' : hostStrand c p ≫ strandHost c p = 𝟙 _ := by
    have h0 := (hostStrand_unitary c p).2
    rwa [Coord.dagger.adjoint_adjoint] at h0
  have h := strandHost_natRef c p
  have h2 : (refCoord c ◁ hostStrand c p) ≫ cablePass' (refStrandArrow c p) (refHost c) =
      cablePass' (refHost c) (refStrandArrow c p) ≫ (hostStrand c p ▷ refCoord c) := by
    calc (refCoord c ◁ hostStrand c p) ≫ cablePass' (refStrandArrow c p) (refHost c)
        = (refCoord c ◁ hostStrand c p) ≫ cablePass' (refStrandArrow c p) (refHost c) ≫
            ((strandHost c p ≫ hostStrand c p) ▷ refCoord c) := by rw [hu, id_whiskerRight, Category.comp_id]
      _ = (refCoord c ◁ hostStrand c p) ≫ ((refCoord c ◁ strandHost c p) ≫ cablePass' (refHost c) (refStrandArrow c p)) ≫
            (hostStrand c p ▷ refCoord c) := by rw [comp_whiskerRight, ← reassoc_of% h]; simp only [Category.assoc]
      _ = _ := by rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hu', MonoidalCategory.whiskerLeft_id,
            Category.id_comp]
  have key := congrArg (fun f => (α_ (refCoord c) (hostCoord c) (labCoord c p)).hom ≫ f ≫
    (α_ (labCoord c p) (hostCoord c) (refCoord c)).hom) h2
  simp only [cablePass', Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at key
  simp only [cableTwo, Category.assoc]
  exact key.symm

/-- **The passages of a strand braid with the passage of the fine reference through the centre.** -/
theorem zStrand_braid (p : Bool) : MatrixPassNatural (successiveCablePassage (d.strandPassages c.R p) (zStrand c p))
    (successiveCablePassage (zStrand c p) (d.strandPassages c.R p)) (zRef c) := by
  have isoR : (refCoord c ◁ zIso c) ≫ Coord.dagger.adjoint (refCoord c ◁ zIso c) = 𝟙 _ := by
    rw [Coord.dagger.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, zIso_iso,
      MonoidalCategory.whiskerLeft_id]
  have isoL : (zIso c ▷ refCoord c) ≫ Coord.dagger.adjoint (zIso c ▷ refCoord c) = 𝟙 _ := by
    rw [Coord.dagger.adjoint_whiskerRight, ← comp_whiskerRight, zIso_iso, id_whiskerRight]
  have h := compress_natural (cableTwo (refStrandArrow c p) (hostStrand c p)) (refCoord c ◁ zIso c) isoR
    (cableTwo_nat_right (refStrandArrow c p) (hostStrand c p) (zIso c) (hostStrand_natZ c p))
    (cableTwo (hostStrand c p) (refStrandArrow c p)) (zIso c ▷ refCoord c) isoL
    (cableTwo_nat_left (hostStrand c p) (refStrandArrow c p) (zIso c) (hostStrand_natZ c p)) (refHost_natStrand c p)
  rw [compress_cableTwo_right (refStrandArrow c p) (hostStrand c p) (zIso c) (zIso_iso c) (hostStrand_natZ c p),
    compress_cableTwo_left (hostStrand c p) (refStrandArrow c p) (zIso c) (zIso_iso c) (hostStrand_natZ c p)] at h
  have er : (refCoord c ◁ zIso c) ≫ refHost c ≫ Coord.dagger.adjoint (zIso c ▷ refCoord c) =
      Coord.dagger.adjoint (zRefAdj c) := by
    simp only [zRefAdj, compressPass, Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft,
      Coord.dagger.adjoint_whiskerRight, Coord.dagger.adjoint_adjoint, Category.assoc]
  rw [er] at h
  have h2 := coord_passNatural h
  erw [coord_cableTwo, coord_cableTwo] at h2
  exact h2

/-! ### The strand letters: their product and unit pass the centre -/

theorem cPass_flipMul (p : Bool) :
    (c.cMul p ▷ c.cHost) ≫ c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw =
      cableTwo (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw) (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw) ≫
        (c.cHost ◁ c.cMul p) := by
  have hn := c.crossings.flipMul p c.strands.hostObj
  unfold DetectorPassage.MulFlip DetectorPassage.cablePass at hn
  simp only [cableTwo, Category.assoc]
  cases p
  · have h1 := ((c.opens_mul false).whiskerRight c.strands.hostObj).comp
      (c.opens_pass false SymPlGH.Evaluation.Odd.Fine.FineCut.hw)
    have h2 := (Opens.associator _ _ _).comp (((c.opens_pass false SymPlGH.Evaluation.Odd.Fine.FineCut.hw).whiskerLeft _).comp
      ((Opens.associator_inv _ _ _).comp (((c.opens_pass false SymPlGH.Evaluation.Odd.Fine.FineCut.hw).whiskerRight _).comp
        ((Opens.associator _ _ _).comp ((c.opens_mul false).whiskerLeft c.strands.hostObj)))))
    have hh := Opens.eq c.r_pos h1 h2 (by simp only [Category.assoc] at hn ⊢; exact hn)
    exact hh
  · have h1 := ((c.opens_mul true).whiskerRight c.strands.hostObj).comp
      (c.opens_pass true SymPlGH.Evaluation.Odd.Fine.FineCut.hw)
    have h2 := (Opens.associator _ _ _).comp (((c.opens_pass true SymPlGH.Evaluation.Odd.Fine.FineCut.hw).whiskerLeft _).comp
      ((Opens.associator_inv _ _ _).comp (((c.opens_pass true SymPlGH.Evaluation.Odd.Fine.FineCut.hw).whiskerRight _).comp
        ((Opens.associator _ _ _).comp ((c.opens_mul true).whiskerLeft c.strands.hostObj)))))
    have hh := Opens.eq c.r_pos h1 h2 (by simp only [Category.assoc] at hn ⊢; exact hn)
    exact hh

theorem cPass_flipUnit (p : Bool) :
    (λ_ c.cHost).inv ≫ (c.cUnit p ▷ c.cHost) ≫ c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw =
      (ρ_ c.cHost).inv ≫ (c.cHost ◁ c.cUnit p) := by
  have hn := c.crossings.flipUnit p c.strands.hostObj
  unfold DetectorPassage.UnitFlip at hn
  cases p
  · have h1 := (Opens.leftUnitor_inv c.strands.hostObj).comp (((c.opens_unit false).whiskerRight c.strands.hostObj).comp
      (c.opens_pass false SymPlGH.Evaluation.Odd.Fine.FineCut.hw))
    have h2 := (Opens.rightUnitor_inv c.strands.hostObj).comp ((c.opens_unit false).whiskerLeft c.strands.hostObj)
    exact Opens.eq c.r_pos h1 h2 hn
  · have h1 := (Opens.leftUnitor_inv c.strands.hostObj).comp (((c.opens_unit true).whiskerRight c.strands.hostObj).comp
      (c.opens_pass true SymPlGH.Evaluation.Odd.Fine.FineCut.hw))
    have h2 := (Opens.rightUnitor_inv c.strands.hostObj).comp ((c.opens_unit true).whiskerLeft c.strands.hostObj)
    exact Opens.eq c.r_pos h1 h2 hn

/-- The product of a fine strand as an arrow. -/
abbrev labMul (p : Bool) : labCoord c p ⊗ labCoord c p ⟶ labCoord c p :=
  Coord.ofMat (X := labCoord c p ⊗ labCoord c p) (Y := labCoord c p) (coordinateCopy (C := FineProbeLabel S T p))ᴴ

/-- The unit of a fine strand as an arrow. -/
abbrev labUnit (p : Bool) : 𝟙_ Coord ⟶ labCoord c p :=
  Coord.ofMat (X := 𝟙_ Coord) (Y := labCoord c p) (onesCol (FineProbeLabel S T p))

theorem hostStrand_mulPassed (p : Bool) :
    (hostCoord c ◁ labMul c p) ≫ hostStrand c p =
      cablePass' (hostStrand c p) (hostStrand c p) ≫ (labMul c p ▷ hostCoord c) := by
  have hF : (labMul c p ▷ hostCoord c) ≫ strandHost c p =
      cableTwo (strandHost c p) (strandHost c p) ≫ (hostCoord c ◁ labMul c p) :=
    congrArg PassedCarrier.mat (cPass_flipMul c p)
  have hu : strandHost c p ≫ hostStrand c p = 𝟙 _ := by
    have h0 := (hostStrand_unitary c p).1
    rwa [Coord.dagger.adjoint_adjoint] at h0
  have hu' : hostStrand c p ≫ strandHost c p = 𝟙 _ := by
    have h0 := (hostStrand_unitary c p).2
    rwa [Coord.dagger.adjoint_adjoint] at h0
  have hadj : Coord.dagger.adjoint (cablePass' (hostStrand c p) (hostStrand c p)) =
      cableTwo (strandHost c p) (strandHost c p) := by
    rw [cable_adjoint (D := Coord.dagger), Coord.dagger.adjoint_adjoint]
  have hcu : cablePass' (hostStrand c p) (hostStrand c p) ≫ cableTwo (strandHost c p) (strandHost c p) = 𝟙 _ := by
    have hu2 : hostStrand c p ≫ Coord.dagger.adjoint (hostStrand c p) = 𝟙 _ := (hostStrand_unitary c p).2
    rw [← hadj]; exact cable_unitary' (D := Coord.dagger) hu2 hu2
  calc (hostCoord c ◁ labMul c p) ≫ hostStrand c p
      = (cablePass' (hostStrand c p) (hostStrand c p) ≫ cableTwo (strandHost c p) (strandHost c p)) ≫
          (hostCoord c ◁ labMul c p) ≫ hostStrand c p := by rw [hcu, Category.id_comp]
    _ = cablePass' (hostStrand c p) (hostStrand c p) ≫ ((labMul c p ▷ hostCoord c) ≫ strandHost c p) ≫
          hostStrand c p := by rw [hF]; simp only [Category.assoc]
    _ = _ := by rw [Category.assoc, hu, Category.comp_id]

/-- **The passage of the centre through a fine strand, inverted, is natural for the coproduct of the strand.** -/
theorem zStrand_natLetter (p : Bool) : MatrixPassNatural (zStrand c p)ᴴ
    (successiveCablePassage (zStrand c p)ᴴ (zStrand c p)ᴴ) (coordinateCopy (C := FineProbeLabel S T p)) := by
  have h1 := compress_passed (D := Coord.dagger) (cablePass' (hostStrand c p) (hostStrand c p)) (hostStrand c p)
    (zIso c) (hostStrand_mulPassed c p)
  rw [compress_cablePass' (hostStrand c p) (hostStrand c p) (zIso c) (zIso_iso c) (hostStrand_natZ c p)
    (hostStrand_natZ c p)] at h1
  set Q := compressPass (D := Coord.dagger) (hostStrand c p) (zIso c)
  have h2 := congrArg Coord.dagger.adjoint h1
  rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_comp, cable_adjoint (D := Coord.dagger),
    Coord.dagger.adjoint_whiskerLeft, Coord.dagger.adjoint_whiskerRight] at h2
  have h3 : (Coord.dagger.adjoint (labMul c p) ▷ _) ≫ cableTwo (Coord.dagger.adjoint Q) (Coord.dagger.adjoint Q) =
      Coord.dagger.adjoint Q ≫ (_ ◁ Coord.dagger.adjoint (labMul c p)) := by
    simp only [cableTwo, Category.assoc] at h2 ⊢
    exact h2.symm
  have h4 := coord_passNatural h3
  erw [coord_cableTwo] at h4
  have e : Coord.mat (Coord.dagger.adjoint (labMul c p)) = coordinateCopy (C := FineProbeLabel S T p) :=
    conjTranspose_conjTranspose _
  rw [e] at h4
  exact h4

/-- **The unit of a fine strand passes the centre literally.** -/
theorem zStrand_unitLetter (p : Bool) :
    MatrixPassNatural unitCarrierPassage (zStrand c p)ᴴ (onesCol (FineProbeLabel S T p)) := by
  have hu : strandHost c p ≫ hostStrand c p = 𝟙 _ := by
    have h0 := (hostStrand_unitary c p).1
    rwa [Coord.dagger.adjoint_adjoint] at h0
  have hF : (λ_ (hostCoord c)).inv ≫ (labUnit c p ▷ hostCoord c) ≫ strandHost c p =
      (ρ_ (hostCoord c)).inv ≫ (hostCoord c ◁ labUnit c p) :=
    congrArg PassedCarrier.mat (cPass_flipUnit c p)
  have hg : (hostCoord c ◁ labUnit c p) ≫ hostStrand c p =
      ((ρ_ (hostCoord c)).hom ≫ (λ_ (hostCoord c)).inv) ≫ (labUnit c p ▷ hostCoord c) := by
    have h' : ((ρ_ (hostCoord c)).hom ≫ (λ_ (hostCoord c)).inv) ≫ (labUnit c p ▷ hostCoord c) ≫ strandHost c p ≫
        hostStrand c p = (hostCoord c ◁ labUnit c p) ≫ hostStrand c p := by
      simp only [Category.assoc]
      rw [reassoc_of% hF]
      simp
    rw [← h', hu, Category.comp_id]
  have h1 := compress_passed (D := Coord.dagger) ((ρ_ (hostCoord c)).hom ≫ (λ_ (hostCoord c)).inv)
    (hostStrand c p) (zIso c) hg
  rw [compress_unitPass (zIso c) (zIso_iso c)] at h1
  have hq : compressPass (D := Coord.dagger) (hostStrand c p) (zIso c) ≫
      Coord.dagger.adjoint (compressPass (D := Coord.dagger) (hostStrand c p) (zIso c)) = 𝟙 _ :=
    (compress_unitary (hostStrand c p) (zIso c) (zIso_iso c) (hostStrand_unitary c p).1
      (hostStrand_unitary c p).2 (hostStrand_natZ c p)).2
  have h3 : (labUnit c p ▷ _) ≫ Coord.dagger.adjoint (compressPass (D := Coord.dagger) (hostStrand c p) (zIso c)) =
      ((λ_ (zCoord c)).hom ≫ (ρ_ (zCoord c)).inv) ≫ (_ ◁ labUnit c p) := by
    have h' : ((ρ_ (zCoord c)).hom ≫ (λ_ (zCoord c)).inv) ≫ (labUnit c p ▷ _) ≫
        Coord.dagger.adjoint (compressPass (D := Coord.dagger) (hostStrand c p) (zIso c)) = (_ ◁ labUnit c p) := by
      rw [← Category.assoc, ← h1, Category.assoc, hq, Category.comp_id]
    rw [← h']
    simp
  have h4 := coord_passNatural h3
  rw [coord_unitPassage] at h4
  exact h4

/-! ### The norm of the native vacuum unit -/

theorem natUnit_apply (x : FineProbeLabel S T true × FineProbeLabel S T false) : natUnit c x () = c.vacuum.k' := by
  have hm : PassedCarrier.mat c.cHostUnit = ((onesCol (FineProbeLabel S T true)) ⊗ₖ
      (onesCol (FineProbeLabel S T false))) * Coord.permMatrix (Equiv.punitProd Unit).symm := rfl
  have h2 : natUnit c = c.vacuum.k' • PassedCarrier.mat c.cHostUnit := rfl
  rw [h2, hm, Coord.mul_permMatrix]
  obtain ⟨a, b⟩ := x
  change c.vacuum.k' * ((onesCol (FineProbeLabel S T true) ⊗ₖ onesCol (FineProbeLabel S T false)) (a, b)
    ((Equiv.punitProd Unit).symm ())) = c.vacuum.k'
  simp [onesCol, kroneckerMap_apply]

theorem vacuum_k'_real : star c.vacuum.k' = c.vacuum.k' := by
  have hk : c.vacuum.k' = ((c.vacuum.k : ℂ))⁻¹ := eq_inv_of_mul_eq_one_right c.vacuum.k_mul
  rw [hk, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- **The squared norm of the native vacuum unit**: `‖k′ (1 ⊗ 1)‖² = |Lab_R| |Lab_L| / (s_R s_L)`. -/
theorem natUnit_normSq : ((natUnit c)ᴴ * natUnit c) () () =
    ((Fintype.card (FineProbeLabel S T true) : ℂ) * (Fintype.card (FineProbeLabel S T false) : ℂ)) *
      ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ))⁻¹ := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, natUnit_apply, vacuum_k'_real, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, nsmul_eq_mul]
  rw [← sq, c.vacuum_k'_sq]
  push_cast
  ring

end FineCut

end SymPlGH.Paper.Section15
