module

public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order

/-!
# The category of code diagrams (Section 13)

Section 13.

The code diagrams of a family of codes of Section 13 (`FrobCodeFamily.IsDiagram`) are the arrows of a `ℂ`-linear
monoidal dagger category whose objects are the words in the codes:

* the coordinates of appended words are reassociated letter by letter (`wordAssoc`, `wordNil`); these are the
  identifications of equal words (`equivCast_assoc`, `equivCast_nil`), along which the Kronecker product of maps of
  words is associative and unital (`wordKron_assoc`, `wordKron_one_left`, `wordKron_one_right`); it is
  multiplicative and compatible with the adjoint (`wordKron_mul`, `wordKron_conjTranspose`);
* the identity of a word is the projection onto the codes (`wordProj`); every code diagram absorbs it on both sides
  (`FrobCodeFamily.wordProj_mul`, `FrobCodeFamily.mul_wordProj`);
* `F.Diag`: composition is the product of matrices, the tensor product is the concatenation of words and the
  Kronecker product of diagrams, the associator and the unitors are the identifications of equal words, and the
  adjoint is the conjugate transpose (`FrobCodeFamily.Diag.monoidalDagger`);
* the trace is a faithful positive functional on every word (`FrobCodeFamily.Diag.rowState`), the arrows between two
  words form a finite-dimensional space, and the closed diagrams are the scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix
open scoped Matrix Kronecker ComplexOrder

/-! ### Appended words -/

section Words

variable {σ : Type} (X : σ → Type)

/-- The coordinates of a word appended to an appended word, reassociated letter by letter. -/
def wordAssoc : ∀ u v w : List σ, wordOf X (u ++ v ++ w) ≃ wordOf X (u ++ (v ++ w))
  | [], _, _ => Equiv.refl _
  | _ :: u, v, w => Equiv.prodCongr (Equiv.refl _) (wordAssoc u v w)

/-- The coordinates of a word followed by the empty word, letter by letter. -/
def wordNil : ∀ w : List σ, wordOf X (w ++ []) ≃ wordOf X w
  | [] => Equiv.refl _
  | _ :: w => Equiv.prodCongr (Equiv.refl _) (wordNil w)

/-- The cast of a cons word is the product of the identity and the cast of the tail. -/
theorem equivCast_cons (s : σ) {l l' : List σ} (h : l = l') (h' : wordOf X (s :: l) = wordOf X (s :: l')) :
    Equiv.cast h' = Equiv.prodCongr (Equiv.refl (X s)) (Equiv.cast (congrArg (wordOf X) h)) := by
  subst h
  exact Equiv.ext fun _ => rfl

/-- **The reassociation is the identification of equal words.** -/
theorem equivCast_assoc : ∀ u v w : List σ,
    Equiv.cast (congrArg (wordOf X) (List.append_assoc u v w)) = wordAssoc X u v w
  | [], _, _ => Equiv.ext fun _ => rfl
  | s :: u, v, w => by
    show _ = Equiv.prodCongr (Equiv.refl (X s)) (wordAssoc X u v w)
    rw [← equivCast_assoc u v w]
    exact equivCast_cons X s (List.append_assoc u v w) _

/-- **The removal of the empty word is the identification of equal words.** -/
theorem equivCast_nil : ∀ w : List σ, Equiv.cast (congrArg (wordOf X) (List.append_nil w)) = wordNil X w
  | [] => Equiv.ext fun _ => rfl
  | s :: w => by
    show _ = Equiv.prodCongr (Equiv.refl (X s)) (wordNil X w)
    rw [← equivCast_nil w]
    exact equivCast_cons X s (List.append_nil w) _

/-- **Appending is associative on coordinates.** -/
theorem wordAppend_assoc : ∀ (u v w : List σ) (x : wordOf X (u ++ v ++ w)),
    (wordAppend X u v (wordAppend X (u ++ v) w x).1).1 = (wordAppend X u (v ++ w) (wordAssoc X u v w x)).1 ∧
    (wordAppend X u v (wordAppend X (u ++ v) w x).1).2 =
      (wordAppend X v w (wordAppend X u (v ++ w) (wordAssoc X u v w x)).2).1 ∧
    (wordAppend X (u ++ v) w x).2 = (wordAppend X v w (wordAppend X u (v ++ w) (wordAssoc X u v w x)).2).2
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | _ :: u, v, w, x => by
    obtain ⟨h1, h2, h3⟩ := wordAppend_assoc u v w x.2
    exact ⟨congrArg (Prod.mk x.1) h1, h2, h3⟩

/-- **Appending the empty word is the identity on coordinates.** -/
theorem wordAppend_nil : ∀ (w : List σ) (x : wordOf X (w ++ [])), (wordAppend X w [] x).1 = wordNil X w x
  | [], _ => rfl
  | _ :: w, x => congrArg (Prod.mk x.1) (wordAppend_nil w x.2)

/-- The word associator with a single first letter is the identity. -/
theorem wordAssoc_single (s : σ) (v w : List σ) : wordAssoc X [s] v w = Equiv.refl _ :=
  Equiv.ext fun _ => rfl

/-- The nil unitor of a single letter is the identity. -/
theorem wordNil_single (s : σ) : wordNil X [s] = Equiv.refl _ :=
  Equiv.ext fun _ => rfl

variable {X} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- The identity matrix on the empty word has entry one. -/
theorem one_wordOf_nil (a b : wordOf X []) : (1 : Matrix (wordOf X []) (wordOf X []) ℂ) a b = 1 := by
  cases a
  cases b
  exact Matrix.one_apply_eq _

/-- **The Kronecker product of maps of words is multiplicative.** -/
theorem wordKron_mul {u v w u' v' w' : List σ} (f : Matrix (wordOf X v) (wordOf X u) ℂ)
    (f' : Matrix (wordOf X w) (wordOf X v) ℂ) (g : Matrix (wordOf X v') (wordOf X u') ℂ)
    (g' : Matrix (wordOf X w') (wordOf X v') ℂ) :
    wordKron f' g' * wordKron f g = wordKron (f' * f) (g' * g) := by
  simp only [wordKron]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

/-- The conjugate transpose of a word Kronecker product is the word Kronecker product of the
    conjugate transposes. -/
theorem wordKron_conjTranspose {v w v' w' : List σ} (f : Matrix (wordOf X v) (wordOf X w) ℂ)
    (g : Matrix (wordOf X v') (wordOf X w') ℂ) : (wordKron f g)ᴴ = wordKron fᴴ gᴴ := by
  simp only [wordKron, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

/-- The word Kronecker product is additive in the first factor. -/
theorem wordKron_add_left {v w v' w' : List σ} (f f' : Matrix (wordOf X v) (wordOf X w) ℂ)
    (g : Matrix (wordOf X v') (wordOf X w') ℂ) : wordKron (f + f') g = wordKron f g + wordKron f' g := by
  ext i j
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.add_apply, add_mul]

/-- The word Kronecker product is additive in the second factor. -/
theorem wordKron_add_right {v w v' w' : List σ} (f : Matrix (wordOf X v) (wordOf X w) ℂ)
    (g g' : Matrix (wordOf X v') (wordOf X w') ℂ) : wordKron f (g + g') = wordKron f g + wordKron f g' := by
  ext i j
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.add_apply, mul_add]

/-- The word Kronecker product is homogeneous in the first factor. -/
theorem wordKron_smul_left {v w v' w' : List σ} (c : ℂ) (f : Matrix (wordOf X v) (wordOf X w) ℂ)
    (g : Matrix (wordOf X v') (wordOf X w') ℂ) : wordKron (c • f) g = c • wordKron f g := by
  ext i j
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The word Kronecker product is homogeneous in the second factor. -/
theorem wordKron_smul_right {v w v' w' : List σ} (c : ℂ) (f : Matrix (wordOf X v) (wordOf X w) ℂ)
    (g : Matrix (wordOf X v') (wordOf X w') ℂ) : wordKron f (c • g) = c • wordKron f g := by
  ext i j
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    mul_left_comm]

/-- The word Kronecker product with zero first factor is zero. -/
theorem wordKron_zero_left {v w v' w' : List σ} (g : Matrix (wordOf X v') (wordOf X w') ℂ) :
    wordKron (0 : Matrix (wordOf X v) (wordOf X w) ℂ) g = 0 := by
  ext i j
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, zero_mul]

/-- The word Kronecker product with zero second factor is zero. -/
theorem wordKron_zero_right {v w v' w' : List σ} (f : Matrix (wordOf X v) (wordOf X w) ℂ) :
    wordKron f (0 : Matrix (wordOf X v') (wordOf X w') ℂ) = 0 := by
  ext i j
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, mul_zero]

/-- **The empty word is a left unit for the Kronecker product.** -/
theorem wordKron_one_left {w w' : List σ} (g : Matrix (wordOf X w') (wordOf X w) ℂ) :
    wordKron (1 : Matrix (wordOf X []) (wordOf X []) ℂ) g = g := by
  ext y x
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, one_wordOf_nil, one_mul]
  rfl

/-- **The empty word is a right unit for the Kronecker product**, up to the removal of the empty word. -/
theorem wordKron_one_right {w w' : List σ} (f : Matrix (wordOf X w') (wordOf X w) ℂ) :
    wordKron f (1 : Matrix (wordOf X []) (wordOf X []) ℂ) = f.submatrix (wordNil X w') (wordNil X w) := by
  ext y x
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, wordAppend_nil, one_wordOf_nil, mul_one]

/-- **The Kronecker product of maps of words is associative**, up to the reassociation of the coordinates. -/
theorem wordKron_assoc {u v w u' v' w' : List σ} (f : Matrix (wordOf X u') (wordOf X u) ℂ)
    (g : Matrix (wordOf X v') (wordOf X v) ℂ) (h : Matrix (wordOf X w') (wordOf X w) ℂ) :
    wordKron (wordKron f g) h =
      (wordKron f (wordKron g h)).submatrix (wordAssoc X u' v' w') (wordAssoc X u v w) := by
  ext y x
  obtain ⟨y1, y2, y3⟩ := wordAppend_assoc X u' v' w' y
  obtain ⟨x1, x2, x3⟩ := wordAppend_assoc X u v w x
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [y1, y2, y3, x1, x2, x3, mul_assoc]

end Words

/-! ### The identities of words -/

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- The multiplication generator of sort `s` is the multiplication of the code reindexed by words. -/
theorem mulGen_eq (s : σ) :
    F.mulGen s = (F.code s).m.submatrix (wordOne (fun t => (F.code t).H) s) (wordTwo (fun t => (F.code t).H) s s) := by
  rw [mulGen, (F.code s).supp.output, (F.code s).mul_input]

/-- The unit generator of sort `s` is the unit of the code reindexed by words. -/
theorem unitGen_eq (s : σ) :
    F.unitGen s =
      ((F.code s).η.submatrix (wordOne (fun t => (F.code t).H) s) id : Matrix (F.word [s]) (F.word []) ℂ) := by
  rw [unitGen, (F.code s).supp.unitSupport]

/-- The projection generators are self-adjoint. -/
theorem projGen_conjTranspose (s : σ) : (F.projGen s)ᴴ = F.projGen s := by
  rw [projGen, Matrix.conjTranspose_submatrix, (F.code s).adj]

/-- The Kronecker product of two code projections is idempotent. -/
theorem kron_proj_idem (s t : σ) :
    ((F.code s).P ⊗ₖ (F.code t).P) * ((F.code s).P ⊗ₖ (F.code t).P) = (F.code s).P ⊗ₖ (F.code t).P := by
  rw [← Matrix.mul_kronecker_mul, (F.code s).idem, (F.code t).idem]

/-- The projection of the empty word is the identity. -/
theorem wordProj_nil : F.wordProj [] = 1 := rfl

/-- The projection of `s :: w` is the word Kronecker product of the code projection and the
    projection of `w`. -/
theorem wordProj_cons (s : σ) (w : List σ) : F.wordProj (s :: w) = wordKron (F.projGen s) (F.wordProj w) := rfl

/-- The projection of a one-letter word is the code projection. -/
theorem wordProj_single (s : σ) : F.wordProj [s] = F.projGen s := by
  rw [wordProj_cons, wordProj_nil, wordKron_one_right, wordNil_single]
  rfl

/-- The projection of a two-letter word is the Kronecker product of the code projections. -/
theorem wordProj_pair (s t : σ) :
    F.wordProj [s, t] = ((F.code s).P ⊗ₖ (F.code t).P).submatrix (wordTwo (fun u => (F.code u).H) s t)
      (wordTwo (fun u => (F.code u).H) s t) := by
  rw [wordProj_cons, wordProj_single]
  ext a b
  rfl

/-- **The identity of a concatenated word** is the Kronecker product of the identities. -/
theorem wordProj_append : ∀ v v' : List σ, F.wordProj (v ++ v') = wordKron (F.wordProj v) (F.wordProj v')
  | [], _ => (wordKron_one_left _).symm
  | s :: v, v' => by
    show wordKron (F.projGen s) (F.wordProj (v ++ v')) =
      wordKron (wordKron (F.projGen s) (F.wordProj v)) (F.wordProj v')
    rw [wordProj_append v v', wordKron_assoc, wordAssoc_single, Equiv.coe_refl, Matrix.submatrix_id_id]

/-- Word projections are self-adjoint. -/
theorem wordProj_conjTranspose : ∀ w : List σ, (F.wordProj w)ᴴ = F.wordProj w
  | [] => Matrix.conjTranspose_one
  | s :: w => by
    rw [wordProj_cons, wordKron_conjTranspose, wordProj_conjTranspose w, projGen_conjTranspose]

/-- **Every code diagram absorbs the identities of its words.** -/
theorem isDiagram_cut {w w' : List σ} {f : Matrix (F.word w') (F.word w) ℂ} (hf : F.IsDiagram f) :
    F.wordProj w' * f = f ∧ f * F.wordProj w = f := by
  induction hf with
  | mul s =>
    rw [mulGen_eq, wordProj_single, wordProj_pair, projGen]
    exact ⟨by rw [Matrix.submatrix_mul_equiv, (F.code s).supp.output],
      by rw [Matrix.submatrix_mul_equiv, (F.code s).mul_input]⟩
  | unit s =>
    refine ⟨?_, by rw [wordProj_nil, Matrix.mul_one]⟩
    rw [wordProj_single]
    have e := Matrix.submatrix_mul_equiv (F.code s).P ((F.code s).P * (F.code s).η)
      (wordOne (fun t => (F.code t).H) s) (wordOne (fun t => (F.code t).H) s) id
    rw [← Matrix.mul_assoc, (F.code s).idem] at e
    exact e
  | proj s =>
    rw [wordProj_single, projGen]
    exact ⟨by rw [Matrix.submatrix_mul_equiv, (F.code s).idem], by rw [Matrix.submatrix_mul_equiv, (F.code s).idem]⟩
  | cross s t =>
    rw [crossGen, wordProj_pair, wordProj_pair]
    refine ⟨?_, ?_⟩
    · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, ← F.T_support, Matrix.mul_assoc, kron_proj_idem]
    · rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc, kron_proj_idem]
  | empty => exact ⟨Matrix.one_mul _, Matrix.mul_one _⟩
  | zero => exact ⟨Matrix.mul_zero _, Matrix.zero_mul _⟩
  | comp _ _ ihf ihg => exact ⟨by rw [← Matrix.mul_assoc, ihg.1], by rw [Matrix.mul_assoc, ihf.2]⟩
  | kron _ _ ihf ihg =>
    exact ⟨by rw [wordProj_append, wordKron_mul, ihf.1, ihg.1], by rw [wordProj_append, wordKron_mul, ihf.2, ihg.2]⟩
  | @adjoint w w' f _ ih =>
    refine ⟨?_, ?_⟩
    · rw [← F.wordProj_conjTranspose w, ← Matrix.conjTranspose_mul, ih.2]
    · rw [← F.wordProj_conjTranspose w', ← Matrix.conjTranspose_mul, ih.1]
  | add _ _ ihf ihg => exact ⟨by rw [Matrix.mul_add, ihf.1, ihg.1], by rw [Matrix.add_mul, ihf.2, ihg.2]⟩
  | smul c _ ih => exact ⟨by rw [Matrix.mul_smul, ih.1], by rw [Matrix.smul_mul, ih.2]⟩

/-- The target word projection fixes a diagram. -/
theorem wordProj_mul {w w' : List σ} {f : Matrix (F.word w') (F.word w) ℂ} (hf : F.IsDiagram f) :
    F.wordProj w' * f = f :=
  (F.isDiagram_cut hf).1

/-- The source word projection fixes a diagram. -/
theorem mul_wordProj {w w' : List σ} {f : Matrix (F.word w') (F.word w) ℂ} (hf : F.IsDiagram f) :
    f * F.wordProj w = f :=
  (F.isDiagram_cut hf).2

/-! ### The category -/

/-- **The words in the codes**, the objects of the category of code diagrams. -/
@[ext]
structure Diag (_F : FrobCodeFamily σ) where
  /-- The letters of the word. -/
  word : List σ

namespace Diag

variable {F}

/-- **The category of code diagrams** (Section 13): the code diagrams between two words, composed as matrices, with
the projection onto the codes as the identity. -/
instance : SmallCategory F.Diag where
  Hom X Y := F.diagrams X.word Y.word
  id X := ⟨F.wordProj X.word, F.isDiagram_wordProj X.word⟩
  comp f g := ⟨g.1 * f.1, IsDiagram.comp f.2 g.2⟩
  id_comp f := Subtype.ext (F.mul_wordProj f.2)
  comp_id f := Subtype.ext (F.wordProj_mul f.2)
  assoc f g h := Subtype.ext (Matrix.mul_assoc h.1 g.1 f.1).symm

instance : Preadditive F.Diag where
  homGroup X Y := inferInstanceAs (AddCommGroup (F.diagrams X.word Y.word))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.mul_add g.1 f.1 f'.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.add_mul g.1 g'.1 f.1)

instance : Linear ℂ F.Diag where
  homModule X Y := inferInstanceAs (Module ℂ (F.diagrams X.word Y.word))
  smul_comp _ _ _ c f g := Subtype.ext (Matrix.mul_smul g.1 c f.1)
  comp_smul _ _ _ f c g := Subtype.ext (Matrix.smul_mul c g.1 f.1)

/-- Code diagrams are determined by their matrices. -/
theorem hom_ext {X Y : F.Diag} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- The matrix of the identity diagram is the word projection. -/
@[simp] theorem id_val (X : F.Diag) : (𝟙 X : X ⟶ X).1 = F.wordProj X.word := rfl

/-- The matrix of a composite diagram is the product of the matrices. -/
@[simp] theorem comp_val {X Y Z : F.Diag} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = g.1 * f.1 := rfl

/-- The matrix of a sum of diagrams is the sum. -/
@[simp] theorem add_val {X Y : F.Diag} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl

/-- The matrix of a scalar multiple of a diagram is the scalar multiple. -/
@[simp] theorem smul_val {X Y : F.Diag} (c : ℂ) (f : X ⟶ Y) : (c • f).1 = c • f.1 := rfl

/-- The matrix of the zero diagram is zero. -/
@[simp] theorem zero_val {X Y : F.Diag} : (0 : X ⟶ Y).1 = 0 := rfl

/-- The arrow of a code diagram. -/
def ofDiagram {X Y : F.Diag} (f : Matrix (F.word Y.word) (F.word X.word) ℂ) (hf : F.IsDiagram f) : X ⟶ Y :=
  ⟨f, hf⟩

/-- The matrix of the diagram built from a matrix is the matrix. -/
@[simp] theorem ofDiagram_val {X Y : F.Diag} (f : Matrix (F.word Y.word) (F.word X.word) ℂ) (hf : F.IsDiagram f) :
    (ofDiagram f hf).1 = f := rfl

/-! ### The tensor product -/

/-- The concatenation of two words. -/
abbrev tensorObj (X Y : F.Diag) : F.Diag := ⟨X.word ++ Y.word⟩

/-- **The Kronecker product of two code diagrams**, on the concatenated words. -/
def tensorHom {X Y Z W : F.Diag} (f : X ⟶ Y) (g : Z ⟶ W) : tensorObj X Z ⟶ tensorObj Y W :=
  ⟨wordKron f.1 g.1, IsDiagram.kron f.2 g.2⟩

/-- The tensor product of identity diagrams is the identity. -/
theorem tensorHom_id (X Y : F.Diag) : tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  Subtype.ext (F.wordProj_append X.word Y.word).symm

/-- The tensor product of diagrams preserves composites. -/
theorem tensorHom_comp {X Y Z U V W : F.Diag} (f : X ⟶ Y) (g : Y ⟶ Z) (p : U ⟶ V) (q : V ⟶ W) :
    tensorHom (f ≫ g) (p ≫ q) = tensorHom f p ≫ tensorHom g q :=
  Subtype.ext (wordKron_mul f.1 g.1 p.1 q.1).symm

/-- The associator: the identification of the two concatenations of three words. -/
def assocIso (X Y Z : F.Diag) : tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  eqToIso (Diag.ext (List.append_assoc X.word Y.word Z.word))

/-- The left unitor: the identification of a word preceded by the empty word. -/
def leftUnitIso (X : F.Diag) : tensorObj ⟨[]⟩ X ≅ X :=
  eqToIso (Diag.ext (List.nil_append X.word))

/-- The right unitor: the identification of a word followed by the empty word. -/
def rightUnitIso (X : F.Diag) : tensorObj X ⟨[]⟩ ≅ X :=
  eqToIso (Diag.ext (List.append_nil X.word))

/-- The entry of a diagram followed by a transport at `(z, x)` is the entry of the diagram at the
    cast row `z`. -/
theorem comp_eqToHom_apply {X Y Z : F.Diag} (f : X ⟶ Y) (h : Y = Z) (z : F.word Z.word) (x : F.word X.word) :
    (f ≫ eqToHom h).1 z x = f.1 (cast (congrArg (fun W : F.Diag => F.word W.word) h.symm) z) x := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

/-- The entry of a transport followed by a diagram at `(z, x)` is the entry of the diagram at the
    cast column `x`. -/
theorem eqToHom_comp_apply {X Y Z : F.Diag} (h : X = Y) (f : Y ⟶ Z) (z : F.word Z.word) (x : F.word X.word) :
    (eqToHom h ≫ f).1 z x = f.1 z (cast (congrArg (fun W : F.Diag => F.word W.word) h) x) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- The associator of code diagrams is natural. -/
theorem assocIso_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : F.Diag} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ (assocIso Y₁ Y₂ Y₃).hom =
      (assocIso X₁ X₂ X₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  apply Subtype.ext
  ext y x
  simp only [assocIso, eqToIso.hom]
  rw [comp_eqToHom_apply, eqToHom_comp_apply]
  change wordKron (wordKron f₁.1 f₂.1) f₃.1 _ x = wordKron f₁.1 (wordKron f₂.1 f₃.1) y _
  rw [wordKron_assoc, ← equivCast_assoc, ← equivCast_assoc]
  simp only [Matrix.submatrix_apply, Equiv.cast_apply, cast_cast]
  rfl

/-- The left unitor of code diagrams is natural. -/
theorem leftUnitIso_natural {X Y : F.Diag} (f : X ⟶ Y) :
    tensorHom (𝟙 (⟨[]⟩ : F.Diag)) f ≫ (leftUnitIso Y).hom = (leftUnitIso X).hom ≫ f := by
  apply Subtype.ext
  ext y x
  simp only [leftUnitIso, eqToIso.hom]
  rw [comp_eqToHom_apply, eqToHom_comp_apply]
  change wordKron (F.wordProj []) f.1 _ x = f.1 y _
  rw [wordProj_nil, wordKron_one_left]
  rfl

/-- The right unitor of code diagrams is natural. -/
theorem rightUnitIso_natural {X Y : F.Diag} (f : X ⟶ Y) :
    tensorHom f (𝟙 (⟨[]⟩ : F.Diag)) ≫ (rightUnitIso Y).hom = (rightUnitIso X).hom ≫ f := by
  apply Subtype.ext
  ext y x
  simp only [rightUnitIso, eqToIso.hom]
  rw [comp_eqToHom_apply, eqToHom_comp_apply]
  change wordKron f.1 (F.wordProj []) _ x = f.1 y _
  rw [wordProj_nil, wordKron_one_right, ← equivCast_nil, ← equivCast_nil]
  simp only [Matrix.submatrix_apply, Equiv.cast_apply, cast_cast]
  rfl

/-- The tensor product of two transports is the transport along the tensored equality. -/
theorem tensorHom_eqToHom {X X' Y Y' : F.Diag} (h : X = X') (k : Y = Y') :
    tensorHom (eqToHom h) (eqToHom k) = eqToHom (congrArg₂ tensorObj h k) := by
  subst h k
  simpa only [eqToHom_refl] using tensorHom_id X Y

instance : MonoidalCategoryStruct F.Diag where
  tensorObj := tensorObj
  whiskerLeft := fun X {_ _} f => tensorHom (𝟙 X) f
  whiskerRight := fun {_ _} f Y => tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := ⟨[]⟩
  associator := assocIso
  leftUnitor := leftUnitIso
  rightUnitor := rightUnitIso

/-- **The code diagrams form a monoidal category**: the tensor product concatenates words, the coherence maps are
the identifications of equal words. -/
instance : MonoidalCategory F.Diag :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} f₁ f₂ g₁ g₂ => (tensorHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := assocIso_natural)
    (leftUnitor_naturality := leftUnitIso_natural)
    (rightUnitor_naturality := rightUnitIso_natural)
    (pentagon := fun W X Y Z => by
      change tensorHom (assocIso W X Y).hom (𝟙 Z) ≫ (assocIso W (tensorObj X Y) Z).hom ≫
        tensorHom (𝟙 W) (assocIso X Y Z).hom =
        (assocIso (tensorObj W X) Y Z).hom ≫ (assocIso W X (tensorObj Y Z)).hom
      simp only [assocIso, eqToIso.hom, ← eqToHom_refl, tensorHom_eqToHom, eqToHom_trans])
    (triangle := fun X Y => by
      change (assocIso X ⟨[]⟩ Y).hom ≫ tensorHom (𝟙 X) (leftUnitIso Y).hom = tensorHom (rightUnitIso X).hom (𝟙 Y)
      simp only [assocIso, leftUnitIso, rightUnitIso, eqToIso.hom, ← eqToHom_refl, tensorHom_eqToHom,
        eqToHom_trans])

/-- The word of a tensor product is the concatenation of words. -/
@[simp] theorem tensorObj_word (X Y : F.Diag) : (X ⊗ Y).word = X.word ++ Y.word := rfl

/-- The tensor unit of the diagrams is the empty word. -/
theorem tensorUnit_eq : 𝟙_ F.Diag = ⟨[]⟩ := rfl

/-- The matrix of a tensor product of diagrams is the word Kronecker product. -/
@[simp] theorem tensorHom_val {X Y Z W : F.Diag} (f : X ⟶ Y) (g : Z ⟶ W) : (f ⊗ₘ g).1 = wordKron f.1 g.1 := rfl

/-- The matrix of a left whiskering is the word Kronecker product with the word projection. -/
@[simp] theorem whiskerLeft_val (X : F.Diag) {Y Z : F.Diag} (f : Y ⟶ Z) :
    (X ◁ f).1 = wordKron (F.wordProj X.word) f.1 := rfl

/-- The matrix of a right whiskering is the word Kronecker product with the word projection. -/
@[simp] theorem whiskerRight_val {X Y : F.Diag} (f : X ⟶ Y) (Z : F.Diag) :
    (f ▷ Z).1 = wordKron f.1 (F.wordProj Z.word) := rfl

/-- The associator of code diagrams is a transport along associativity of concatenation. -/
theorem associator_hom (X Y Z : F.Diag) :
    (α_ X Y Z).hom = eqToHom (Diag.ext (List.append_assoc X.word Y.word Z.word)) := rfl

/-- The inverse associator of code diagrams is a transport along associativity of concatenation. -/
theorem associator_inv (X Y Z : F.Diag) :
    (α_ X Y Z).inv = eqToHom (Diag.ext (List.append_assoc X.word Y.word Z.word)).symm := rfl

/-- The left unitor of code diagrams is a transport. -/
theorem leftUnitor_hom (X : F.Diag) : (λ_ X).hom = eqToHom (Diag.ext (List.nil_append X.word)) := rfl

/-- The inverse left unitor of code diagrams is a transport. -/
theorem leftUnitor_inv (X : F.Diag) : (λ_ X).inv = eqToHom (Diag.ext (List.nil_append X.word)).symm := rfl

/-- The right unitor of code diagrams is a transport. -/
theorem rightUnitor_hom (X : F.Diag) : (ρ_ X).hom = eqToHom (Diag.ext (List.append_nil X.word)) := rfl

/-- The inverse right unitor of code diagrams is a transport. -/
theorem rightUnitor_inv (X : F.Diag) : (ρ_ X).inv = eqToHom (Diag.ext (List.append_nil X.word)).symm := rfl

instance : MonoidalPreadditive F.Diag where
  whiskerLeft_zero := fun {X _ _} => Subtype.ext (wordKron_zero_right (F.wordProj X.word))
  zero_whiskerRight := fun {X _ _} => Subtype.ext (wordKron_zero_left (F.wordProj X.word))
  whiskerLeft_add := fun {X _ _} f g => Subtype.ext (wordKron_add_right (F.wordProj X.word) f.1 g.1)
  add_whiskerRight := fun {X _ _} f g => Subtype.ext (wordKron_add_left f.1 g.1 (F.wordProj X.word))

instance : MonoidalLinear ℂ F.Diag where
  whiskerLeft_smul := fun X {_ _} c f => Subtype.ext (wordKron_smul_right c (F.wordProj X.word) f.1)
  smul_whiskerRight := fun c {_ _} f Z => Subtype.ext (wordKron_smul_left c f.1 (F.wordProj Z.word))

/-! ### The adjoint -/

/-- The conjugate transpose of code diagrams. -/
def adjointMap (X Y : F.Diag) : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X) where
  toFun f := ⟨f.1ᴴ, IsDiagram.adjoint f.2⟩
  map_add' f g := Subtype.ext (Matrix.conjTranspose_add f.1 g.1)
  map_smul' c f := Subtype.ext (Matrix.conjTranspose_smul c f.1)

/-- The matrix of the adjoint diagram is the conjugate transpose. -/
@[simp] theorem adjointMap_val {X Y : F.Diag} (f : X ⟶ Y) : (adjointMap X Y f).1 = f.1ᴴ := rfl

/-- The adjoint of a transport is the reverse transport. -/
theorem adjointMap_eqToHom {X Y : F.Diag} (h : X = Y) : adjointMap X Y (eqToHom h) = eqToHom h.symm := by
  subst h
  exact Subtype.ext (F.wordProj_conjTranspose X.word)

variable (F) in
/-- **The code diagrams form a monoidal dagger category** with the conjugate transpose. -/
def monoidalDagger : SymPlGH.MonoidalDagger F.Diag where
  adjoint := adjointMap _ _
  adjoint_adjoint f := Subtype.ext (Matrix.conjTranspose_conjTranspose f.1)
  adjoint_comp f g := Subtype.ext (Matrix.conjTranspose_mul g.1 f.1)
  adjoint_id X := Subtype.ext (F.wordProj_conjTranspose X.word)
  adjoint_whiskerLeft X _ _ f := Subtype.ext (by
    change (wordKron (F.wordProj X.word) f.1)ᴴ = wordKron (F.wordProj X.word) f.1ᴴ
    rw [wordKron_conjTranspose, F.wordProj_conjTranspose])
  adjoint_whiskerRight f Z := Subtype.ext (by
    change (wordKron f.1 (F.wordProj Z.word))ᴴ = wordKron f.1ᴴ (F.wordProj Z.word)
    rw [wordKron_conjTranspose, F.wordProj_conjTranspose])
  adjoint_associator X Y Z := adjointMap_eqToHom (Diag.ext (List.append_assoc X.word Y.word Z.word))
  adjoint_leftUnitor X := adjointMap_eqToHom (Diag.ext (List.nil_append X.word))
  adjoint_rightUnitor X := adjointMap_eqToHom (Diag.ext (List.append_nil X.word))

/-- The matrix of the adjoint of a code diagram is the conjugate transpose. -/
@[simp] theorem monoidalDagger_adjoint_val {X Y : F.Diag} (f : X ⟶ Y) :
    ((monoidalDagger F).adjoint f).1 = f.1ᴴ := rfl

/-! ### Positivity, finiteness and the closed diagrams -/

variable (F) in
/-- **The trace is a faithful positive functional** on the endomorphisms of a word. -/
def rowState (X : F.Diag) : (monoidalDagger F).toComplexDagger.RowState X where
  functional :=
    { toFun := fun f => Matrix.trace f.1
      map_add' := fun f g => Matrix.trace_add f.1 g.1
      map_smul' := fun c f => Matrix.trace_smul c f.1 }
  hermitian a := Matrix.trace_conjTranspose a.1
  positive Y f := by
    change 0 ≤ (Matrix.trace (f.1ᴴ * f.1)).re
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  faithful Y f hf := Subtype.ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hf)

/-- **The code diagrams between two words form a finite-dimensional space.** -/
theorem finiteDimensional (X Y : F.Diag) : FiniteDimensional ℂ (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional ℂ (F.diagrams X.word Y.word))

/-- The value of a closed diagram. -/
def closedValue (f : 𝟙_ F.Diag ⟶ 𝟙_ F.Diag) : ℂ := f.1 () ()

/-- **The closed diagrams are the scalars.** -/
theorem eq_closedValue_smul (f : 𝟙_ F.Diag ⟶ 𝟙_ F.Diag) : f = closedValue f • 𝟙 _ := by
  apply Subtype.ext
  ext ⟨⟩ ⟨⟩
  change f.1 () () = (f.1 () () • (1 : Matrix Unit Unit ℂ)) () ()
  simp

/-- **The empty word is not a zero object.** -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ F.Diag) ≠ 0 := by
  intro h
  have := congrArg (fun f : 𝟙_ F.Diag ⟶ 𝟙_ F.Diag => f.1 () ()) h
  change (1 : Matrix Unit Unit ℂ) () () = (0 : Matrix Unit Unit ℂ) () () at this
  simp at this

end Diag

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
