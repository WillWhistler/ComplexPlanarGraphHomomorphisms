module

public import SymPlGH.Paper.Section15StepsSymmetryCalculusIdentity
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.44(iii): the calculus of the objects of grade zero cut by `e`

Given the objects with the numbering adjoined (`Data`) and a family `Gen` of maps of bimodules between words cut by
`e` (the maps of `𝔉'` together with the structural maps), the maps of the calculus (`IsMor`) are those generated
from `Gen` and the identities by composition, the balanced tensor, adjoints and linear combinations. The words with
these maps form a `ℂ`-linear monoidal dagger category (`Obj`, `Obj.ncMonoidalDagger`): composition is the matrix
product, the identity of a word is the projection `idw`, the tensor product is the concatenation with the balanced
tensor of maps, the associator and the unitors are the identifications of equal words, the adjoint is the conjugate
transpose; the trace is a faithful positive functional on every word (`Obj.rowState`) and the spaces of maps are
finite-dimensional.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps.NumberedCalculus

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

/-- **The data of the calculus**: the objects with the numbering adjoined, and the generating maps (the maps of
`𝔉'` and the structural maps), maps of bimodules between words cut by `e`. -/
structure NCalc where
  D : Data
  Gen : ∀ U V : List D.ι, Set (Matrix (wordSpace D V) (wordSpace D U) ℂ)
  gen_bimod : ∀ {U V : List D.ι} {f : Matrix (wordSpace D V) (wordSpace D U) ℂ}, f ∈ Gen U V → Bimod D f
  gen_cut : ∀ {U V : List D.ι} {f : Matrix (wordSpace D V) (wordSpace D U) ℂ}, f ∈ Gen U V →
    idw D V * f = f ∧ f * idw D U = f

variable (Cc : NCalc)

/-- **The maps of the calculus**: generated from the generating maps and the identities by composition, the balanced
tensor, adjoints and linear combinations. -/
inductive IsMor : {U V : List Cc.D.ι} → Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ → Prop
  | gen {U V : List Cc.D.ι} {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ} : f ∈ Cc.Gen U V → IsMor f
  | idw (U : List Cc.D.ι) : IsMor (idw Cc.D U)
  | comp {U V W : List Cc.D.ι} {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ}
      {g : Matrix (wordSpace Cc.D W) (wordSpace Cc.D V) ℂ} : IsMor f → IsMor g → IsMor (g * f)
  | bTens {U U' V V' : List Cc.D.ι} {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ}
      {g : Matrix (wordSpace Cc.D V') (wordSpace Cc.D U') ℂ} : IsMor f → IsMor g → IsMor (bTens Cc.D f g)
  | adj {U V : List Cc.D.ι} {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ} : IsMor f → IsMor fᴴ
  | add {U V : List Cc.D.ι} {f g : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ} : IsMor f → IsMor g →
      IsMor (f + g)
  | smul {U V : List Cc.D.ι} (c : ℂ) {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ} : IsMor f → IsMor (c • f)
  | zero {U V : List Cc.D.ι} : IsMor (0 : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ)

variable {Cc}

section Laws

variable {D : Data}

theorem bimod_adj {U V : List D.ι} {f : Matrix (wordSpace D V) (wordSpace D U) ℂ} (hf : Bimod D f) :
    Bimod D fᴴ := by
  refine ⟨leftLin_adj D.alg hf.1, fun n => ?_⟩
  have ej : ∀ j, fᴴ * (wordR D V j)ᴴ = (wordR D U j)ᴴ * fᴴ := by
    intro j
    have := congrArg Matrix.conjTranspose (hf.2 j)
    simpa only [Matrix.conjTranspose_mul] using this.symm
  have hn : ∀ W : List D.ι, wordR D W n = ∑ j, star (D.alg.sR n j) • (wordR D W j)ᴴ := by
    intro W
    have := congrArg Matrix.conjTranspose ((wordR_isRAct D W).adj n)
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum] at this
    rw [this]; simp only [Matrix.conjTranspose_smul]
  rw [hn V, hn U]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ej]

theorem bimod_add {U V : List D.ι} {f g : Matrix (wordSpace D V) (wordSpace D U) ℂ} (hf : Bimod D f)
    (hg : Bimod D g) : Bimod D (f + g) :=
  ⟨fun x => by rw [Matrix.add_mul, Matrix.mul_add, hf.1 x, hg.1 x],
    fun n => by rw [Matrix.add_mul, Matrix.mul_add, hf.2 n, hg.2 n]⟩

theorem bimod_smul {U V : List D.ι} (c : ℂ) {f : Matrix (wordSpace D V) (wordSpace D U) ℂ} (hf : Bimod D f) :
    Bimod D (c • f) :=
  ⟨fun x => by rw [Matrix.smul_mul, Matrix.mul_smul, hf.1 x], fun n => by rw [Matrix.smul_mul, Matrix.mul_smul, hf.2 n]⟩

theorem bimod_zero {U V : List D.ι} : Bimod D (0 : Matrix (wordSpace D V) (wordSpace D U) ℂ) :=
  ⟨fun x => by rw [Matrix.zero_mul, Matrix.mul_zero], fun n => by rw [Matrix.zero_mul, Matrix.mul_zero]⟩

theorem bimod_mul {U V W : List D.ι} {f : Matrix (wordSpace D V) (wordSpace D U) ℂ}
    {g : Matrix (wordSpace D W) (wordSpace D V) ℂ} (hf : Bimod D f) (hg : Bimod D g) : Bimod D (g * f) :=
  ⟨leftLin_mul hf.1 hg.1, fun n => by rw [Matrix.mul_assoc, hf.2 n, ← Matrix.mul_assoc, hg.2 n, Matrix.mul_assoc]⟩

theorem bTens_add_left {U U' V V' : List D.ι} (f f' : Matrix (wordSpace D V) (wordSpace D U) ℂ)
    (g : Matrix (wordSpace D V') (wordSpace D U') ℂ) : bTens D (f + f') g = bTens D f g + bTens D f' g := by
  simp only [bTens, Matrix.add_kronecker, asc_add, Matrix.add_mul, join_add]

theorem bTens_add_right {U U' V V' : List D.ι} (f : Matrix (wordSpace D V) (wordSpace D U) ℂ)
    (g g' : Matrix (wordSpace D V') (wordSpace D U') ℂ) : bTens D f (g + g') = bTens D f g + bTens D f g' := by
  simp only [bTens, carry_add, Matrix.mul_add, join_add]

theorem bTens_smul_left {U U' V V' : List D.ι} (c : ℂ) (f : Matrix (wordSpace D V) (wordSpace D U) ℂ)
    (g : Matrix (wordSpace D V') (wordSpace D U') ℂ) : bTens D (c • f) g = c • bTens D f g := by
  simp only [bTens, Matrix.smul_kronecker, asc_smul, Matrix.smul_mul, join_smul]

theorem bTens_smul_right {U U' V V' : List D.ι} (c : ℂ) (f : Matrix (wordSpace D V) (wordSpace D U) ℂ)
    (g : Matrix (wordSpace D V') (wordSpace D U') ℂ) : bTens D f (c • g) = c • bTens D f g := by
  simp only [bTens, carry_smul, Matrix.mul_smul, join_smul]

theorem tens_zero_left {U U' V V' : List D.ι} (g : Matrix (wordSpace D V') (wordSpace D U') ℂ) :
    bTens D (0 : Matrix (wordSpace D V) (wordSpace D U) ℂ) g = 0 := by
  have := bTens_smul_left (D := D) 0 (0 : Matrix (wordSpace D V) (wordSpace D U) ℂ) g
  simpa using this

theorem tens_zero_right {U U' V V' : List D.ι} (f : Matrix (wordSpace D V) (wordSpace D U) ℂ) :
    bTens D f (0 : Matrix (wordSpace D V') (wordSpace D U') ℂ) = 0 := by
  have := bTens_smul_right (D := D) 0 f (0 : Matrix (wordSpace D V') (wordSpace D U') ℂ)
  simpa using this

end Laws

/-- **The maps of the calculus are maps of bimodules absorbing the identities.** -/
theorem isMor_props {U V : List Cc.D.ι} {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ} (hf : IsMor Cc f) :
    Bimod Cc.D f ∧ idw Cc.D V * f = f ∧ f * idw Cc.D U = f := by
  induction hf with
  | gen h => exact ⟨Cc.gen_bimod h, Cc.gen_cut h⟩
  | idw U => exact ⟨bimod_idw U, idw_idem U, idw_idem U⟩
  | comp _ _ ihf ihg => exact ⟨bimod_mul ihf.1 ihg.1, by rw [← Matrix.mul_assoc, ihg.2.1],
      by rw [Matrix.mul_assoc, ihf.2.2]⟩
  | @bTens U U' V V' f g _ _ ihf ihg =>
    refine ⟨Bimod.bTens ihf.1 ihg.1, ?_, ?_⟩
    · rw [← tens_idw, bTens_mul ihf.1 ihg.1.1 (bimod_idw V').1, ihf.2.1, ihg.2.1]
    · rw [← tens_idw, bTens_mul (bimod_idw U) (bimod_idw U').1 ihg.1.1, ihf.2.2, ihg.2.2]
  | @adj U V f _ ih =>
    refine ⟨bimod_adj ih.1, ?_, ?_⟩
    · rw [← idw_herm U, ← Matrix.conjTranspose_mul, ih.2.2]
    · rw [← idw_herm V, ← Matrix.conjTranspose_mul, ih.2.1]
  | add _ _ ihf ihg => exact ⟨bimod_add ihf.1 ihg.1, by rw [Matrix.mul_add, ihf.2.1, ihg.2.1],
      by rw [Matrix.add_mul, ihf.2.2, ihg.2.2]⟩
  | smul c _ ih => exact ⟨bimod_smul c ih.1, by rw [Matrix.mul_smul, ih.2.1], by rw [Matrix.smul_mul, ih.2.2]⟩
  | zero => exact ⟨bimod_zero, Matrix.mul_zero _, Matrix.zero_mul _⟩

variable (Cc) in
/-- **The space of the maps of the calculus** between two words. -/
def mors (U V : List Cc.D.ι) : Submodule ℂ (Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ) where
  carrier := {f | IsMor Cc f}
  add_mem' := IsMor.add
  zero_mem' := IsMor.zero
  smul_mem' c _ h := IsMor.smul c h

variable (Cc) in
/-- **The words in the objects**, the objects of the calculus. -/
@[ext]
structure Obj where
  word : List Cc.D.ι

namespace Obj

instance : SmallCategory (Obj Cc) where
  Hom X Y := mors Cc X.word Y.word
  id X := ⟨idw Cc.D X.word, IsMor.idw _⟩
  comp f g := ⟨g.1 * f.1, IsMor.comp f.2 g.2⟩
  id_comp f := Subtype.ext (isMor_props f.2).2.2
  comp_id f := Subtype.ext (isMor_props f.2).2.1
  assoc f g h := Subtype.ext (Matrix.mul_assoc h.1 g.1 f.1).symm

instance : Preadditive (Obj Cc) where
  homGroup X Y := inferInstanceAs (AddCommGroup (mors Cc X.word Y.word))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.mul_add g.1 f.1 f'.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.add_mul g.1 g'.1 f.1)

instance : Linear ℂ (Obj Cc) where
  homModule X Y := inferInstanceAs (Module ℂ (mors Cc X.word Y.word))
  smul_comp _ _ _ c f g := Subtype.ext (Matrix.mul_smul g.1 c f.1)
  comp_smul _ _ _ f c g := Subtype.ext (Matrix.smul_mul c g.1 f.1)

@[simp] theorem id_val (X : Obj Cc) : (𝟙 X : X ⟶ X).1 = idw Cc.D X.word := rfl

@[simp] theorem ncomp_val {X Y Z : Obj Cc} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = g.1 * f.1 := rfl

/-- The concatenation of two words. -/
abbrev balObj (X Y : Obj Cc) : Obj Cc := ⟨X.word ++ Y.word⟩

/-- **The balanced tensor of two maps**, on the concatenated words. -/
def balHom {X Y Z W : Obj Cc} (f : X ⟶ Y) (g : Z ⟶ W) : balObj X Z ⟶ balObj Y W :=
  ⟨bTens Cc.D f.1 g.1, IsMor.bTens f.2 g.2⟩

theorem tensorHom_id (X Y : Obj Cc) : balHom (𝟙 X) (𝟙 Y) = 𝟙 (balObj X Y) :=
  Subtype.ext (tens_idw X.word Y.word)

theorem tensorHom_comp {X Y Z U V W : Obj Cc} (f : X ⟶ Y) (g : Y ⟶ Z) (p : U ⟶ V) (q : V ⟶ W) :
    balHom (f ≫ g) (p ≫ q) = balHom f p ≫ balHom g q :=
  Subtype.ext (bTens_mul (isMor_props f.2).1 (isMor_props p.2).1.1 (isMor_props q.2).1.1).symm

/-- The associator: the identification of the two concatenations of three words. -/
def assocIso (X Y Z : Obj Cc) : balObj (balObj X Y) Z ≅ balObj X (balObj Y Z) :=
  eqToIso (Obj.ext (List.append_assoc X.word Y.word Z.word))

/-- The left unitor. -/
def leftUnitIso (X : Obj Cc) : balObj ⟨[]⟩ X ≅ X := eqToIso (Obj.ext (List.nil_append X.word))

/-- The right unitor. -/
def rightUnitIso (X : Obj Cc) : balObj X ⟨[]⟩ ≅ X := eqToIso (Obj.ext (List.append_nil X.word))

theorem comp_eqToHom_apply {X Y Z : Obj Cc} (f : X ⟶ Y) (h : Y = Z) (z : wordSpace Cc.D Z.word)
    (x : wordSpace Cc.D X.word) :
    (f ≫ eqToHom h).1 z x = f.1 (cast (congrArg (fun W : Obj Cc => wordSpace Cc.D W.word) h.symm) z) x := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

theorem eqToHom_comp_apply {X Y Z : Obj Cc} (h : X = Y) (f : Y ⟶ Z) (z : wordSpace Cc.D Z.word)
    (x : wordSpace Cc.D X.word) :
    (eqToHom h ≫ f).1 z x = f.1 z (cast (congrArg (fun W : Obj Cc => wordSpace Cc.D W.word) h) x) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  rfl

theorem cast_obj {X Y : Obj Cc} (h : X = Y) (p : wordSpace Cc.D X.word) :
    cast (congrArg (fun W : Obj Cc => wordSpace Cc.D W.word) h) p =
      (p.1, Equiv.cast (congrArg (fun W : Obj Cc => wordOf Cc.D.X W.word) h) p.2) := by
  subst h
  rfl

theorem assocIso_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj Cc} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    balHom (balHom f₁ f₂) f₃ ≫ (assocIso Y₁ Y₂ Y₃).hom =
      (assocIso X₁ X₂ X₃).hom ≫ balHom f₁ (balHom f₂ f₃) := by
  apply Subtype.ext
  ext ⟨g, y⟩ ⟨g', x⟩
  simp only [assocIso, eqToIso.hom]
  rw [comp_eqToHom_apply, eqToHom_comp_apply, cast_obj, cast_obj]
  change bTens Cc.D (bTens Cc.D f₁.1 f₂.1) f₃.1 _ (g', x) = bTens Cc.D f₁.1 (bTens Cc.D f₂.1 f₃.1) (g, y) _
  rw [bTens_assoc f₁.1 (isMor_props f₂.2).1.1 (isMor_props f₃.2).1.1]
  have hX : Equiv.cast (congrArg (fun W : Obj Cc => wordOf Cc.D.X W.word)
      (Obj.ext (List.append_assoc X₁.word X₂.word X₃.word) : balObj (balObj X₁ X₂) X₃ = _)) =
      wordAssoc Cc.D.X X₁.word X₂.word X₃.word := equivCast_assoc _ _ _ _
  have hY : Equiv.cast (congrArg (fun W : Obj Cc => wordOf Cc.D.X W.word)
      (Obj.ext (List.append_assoc Y₁.word Y₂.word Y₃.word) : balObj (balObj Y₁ Y₂) Y₃ = _).symm) =
      (wordAssoc Cc.D.X Y₁.word Y₂.word Y₃.word).symm := by
    rw [← equivCast_assoc, Equiv.cast_symm]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  rw [hX, hY, Equiv.apply_symm_apply]
  all_goals (apply Obj.ext; simp)

theorem leftUnitIso_natural {X Y : Obj Cc} (f : X ⟶ Y) :
    balHom (𝟙 (⟨[]⟩ : Obj Cc)) f ≫ (leftUnitIso Y).hom = (leftUnitIso X).hom ≫ f := by
  apply Subtype.ext
  have h := tens_nil_left (isMor_props f.2).1.1 (isMor_props f.2).2.1
  ext y x
  simp only [leftUnitIso, eqToIso.hom]
  rw [comp_eqToHom_apply, eqToHom_comp_apply]
  change bTens Cc.D (idw Cc.D []) f.1 _ x = f.1 y _
  rw [h]
  rfl

theorem rightUnitIso_natural {X Y : Obj Cc} (f : X ⟶ Y) :
    balHom f (𝟙 (⟨[]⟩ : Obj Cc)) ≫ (rightUnitIso Y).hom = (rightUnitIso X).hom ≫ f := by
  apply Subtype.ext
  have h := tens_nil_right (isMor_props f.2).2.2
  ext ⟨g, y⟩ ⟨g', x⟩
  simp only [rightUnitIso, eqToIso.hom]
  rw [comp_eqToHom_apply, eqToHom_comp_apply, cast_obj, cast_obj]
  change bTens Cc.D f.1 (idw Cc.D []) _ (g', x) = f.1 (g, y) _
  rw [h]
  have hX : Equiv.cast (congrArg (fun W : Obj Cc => wordOf Cc.D.X W.word)
      (Obj.ext (List.append_nil X.word) : balObj X ⟨[]⟩ = X)) = wordNil Cc.D.X X.word := equivCast_nil _ _
  have hY : Equiv.cast (congrArg (fun W : Obj Cc => wordOf Cc.D.X W.word)
      (Obj.ext (List.append_nil Y.word) : balObj Y ⟨[]⟩ = Y).symm) = (wordNil Cc.D.X Y.word).symm := by
    rw [← equivCast_nil, Equiv.cast_symm]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  rw [hX, hY, Equiv.apply_symm_apply]
  all_goals (apply Obj.ext; simp)

theorem tensorHom_eqToHom {X X' Y Y' : Obj Cc} (h : X = X') (k : Y = Y') :
    balHom (eqToHom h) (eqToHom k) = eqToHom (congrArg₂ balObj h k) := by
  subst h k
  simpa only [eqToHom_refl] using tensorHom_id X Y

instance : MonoidalCategoryStruct (Obj Cc) where
  tensorObj := balObj
  whiskerLeft := fun X {_ _} f => balHom (𝟙 X) f
  whiskerRight := fun {_ _} f Y => balHom f (𝟙 Y)
  tensorHom := balHom
  tensorUnit := ⟨[]⟩
  associator := assocIso
  leftUnitor := leftUnitIso
  rightUnitor := rightUnitIso

/-- **The calculus is a monoidal category**: the tensor product concatenates words and takes balanced tensors of
maps, the coherence maps are the identifications of equal words. -/
instance : MonoidalCategory (Obj Cc) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} f₁ f₂ g₁ g₂ => (tensorHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := assocIso_natural)
    (leftUnitor_naturality := leftUnitIso_natural)
    (rightUnitor_naturality := rightUnitIso_natural)
    (pentagon := fun W X Y Z => by
      change balHom (assocIso W X Y).hom (𝟙 Z) ≫ (assocIso W (balObj X Y) Z).hom ≫
        balHom (𝟙 W) (assocIso X Y Z).hom =
        (assocIso (balObj W X) Y Z).hom ≫ (assocIso W X (balObj Y Z)).hom
      simp only [assocIso, eqToIso.hom, ← eqToHom_refl, tensorHom_eqToHom, eqToHom_trans])
    (triangle := fun X Y => by
      change (assocIso X ⟨[]⟩ Y).hom ≫ balHom (𝟙 X) (leftUnitIso Y).hom = balHom (rightUnitIso X).hom (𝟙 Y)
      simp only [assocIso, leftUnitIso, rightUnitIso, eqToIso.hom, ← eqToHom_refl, tensorHom_eqToHom,
        eqToHom_trans])

@[simp] theorem tensorObj_word (X Y : Obj Cc) : (X ⊗ Y).word = X.word ++ Y.word := rfl

theorem tensorUnit_eq : 𝟙_ (Obj Cc) = ⟨[]⟩ := rfl

@[simp] theorem tensorHom_val {X Y Z W : Obj Cc} (f : X ⟶ Y) (g : Z ⟶ W) : (f ⊗ₘ g).1 = bTens Cc.D f.1 g.1 := rfl

@[simp] theorem whiskerLeft_val (X : Obj Cc) {Y Z : Obj Cc} (f : Y ⟶ Z) :
    (X ◁ f).1 = bTens Cc.D (idw Cc.D X.word) f.1 := rfl

@[simp] theorem whiskerRight_val {X Y : Obj Cc} (f : X ⟶ Y) (Z : Obj Cc) :
    (f ▷ Z).1 = bTens Cc.D f.1 (idw Cc.D Z.word) := rfl

theorem associator_hom (X Y Z : Obj Cc) :
    (α_ X Y Z).hom = eqToHom (Obj.ext (List.append_assoc X.word Y.word Z.word)) := rfl

theorem leftUnitor_hom (X : Obj Cc) : (λ_ X).hom = eqToHom (Obj.ext (List.nil_append X.word)) := rfl

theorem rightUnitor_hom (X : Obj Cc) : (ρ_ X).hom = eqToHom (Obj.ext (List.append_nil X.word)) := rfl

instance : MonoidalPreadditive (Obj Cc) where
  whiskerLeft_zero := fun {X _ _} => Subtype.ext (tens_zero_right _)
  zero_whiskerRight := fun {X _ _} => Subtype.ext (tens_zero_left _)
  whiskerLeft_add := fun {X _ _} f g => Subtype.ext (bTens_add_right _ f.1 g.1)
  add_whiskerRight := fun {X _ _} f g => Subtype.ext (bTens_add_left f.1 g.1 _)

instance : MonoidalLinear ℂ (Obj Cc) where
  whiskerLeft_smul := fun X {_ _} c f => Subtype.ext (bTens_smul_right c _ f.1)
  smul_whiskerRight := fun c {_ _} f Z => Subtype.ext (bTens_smul_left c f.1 _)

/-- The conjugate transpose of the maps of the calculus. -/
def adjointMap (X Y : Obj Cc) : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X) where
  toFun f := ⟨f.1ᴴ, IsMor.adj f.2⟩
  map_add' f g := Subtype.ext (Matrix.conjTranspose_add f.1 g.1)
  map_smul' c f := Subtype.ext (Matrix.conjTranspose_smul c f.1)

theorem adjointMap_eqToHom {X Y : Obj Cc} (h : X = Y) : adjointMap X Y (eqToHom h) = eqToHom h.symm := by
  subst h
  exact Subtype.ext (idw_herm X.word)

variable (Cc) in
/-- **The calculus is a monoidal dagger category** with the conjugate transpose. -/
def ncMonoidalDagger : SymPlGH.MonoidalDagger (Obj Cc) where
  adjoint := adjointMap _ _
  adjoint_adjoint f := Subtype.ext (Matrix.conjTranspose_conjTranspose f.1)
  adjoint_comp f g := Subtype.ext (Matrix.conjTranspose_mul g.1 f.1)
  adjoint_id X := Subtype.ext (idw_herm X.word)
  adjoint_whiskerLeft X _ _ f := Subtype.ext (by
    change (bTens Cc.D (idw Cc.D X.word) f.1)ᴴ = bTens Cc.D (idw Cc.D X.word) f.1ᴴ
    rw [tens_adj (bimod_idw X.word) (isMor_props f.2).1.1, idw_herm])
  adjoint_whiskerRight f Z := Subtype.ext (by
    change (bTens Cc.D f.1 (idw Cc.D Z.word))ᴴ = bTens Cc.D f.1ᴴ (idw Cc.D Z.word)
    rw [tens_adj (isMor_props f.2).1 (bimod_idw Z.word).1, idw_herm])
  adjoint_associator X Y Z := adjointMap_eqToHom (Obj.ext (List.append_assoc X.word Y.word Z.word))
  adjoint_leftUnitor X := adjointMap_eqToHom (Obj.ext (List.nil_append X.word))
  adjoint_rightUnitor X := adjointMap_eqToHom (Obj.ext (List.append_nil X.word))

@[simp] theorem monoidalDagger_adjoint_val {X Y : Obj Cc} (f : X ⟶ Y) :
    ((ncMonoidalDagger Cc).adjoint f).1 = f.1ᴴ := rfl

variable (Cc) in
/-- **The trace is a faithful positive functional** on the maps of a word to itself. -/
def rowState (X : Obj Cc) : (ncMonoidalDagger Cc).toComplexDagger.RowState X where
  functional :=
    { toFun := fun f => Matrix.trace f.1
      map_add' := fun f g => Matrix.trace_add f.1 g.1
      map_smul' := fun c f => Matrix.trace_smul c f.1 }
  hermitian a := Matrix.trace_conjTranspose a.1
  positive Y f := by
    change 0 ≤ (Matrix.trace (f.1ᴴ * f.1)).re
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  faithful Y f hf := Subtype.ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hf)

/-- **The maps between two words form a finite-dimensional space.** -/
theorem finiteDimensional (X Y : Obj Cc) : FiniteDimensional ℂ (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional ℂ (mors Cc X.word Y.word))

end Obj

end SymPlGH.Paper.Section15Steps.NumberedCalculus
