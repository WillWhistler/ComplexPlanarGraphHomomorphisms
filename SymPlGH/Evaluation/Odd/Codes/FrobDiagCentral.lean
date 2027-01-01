module

public import SymPlGH.Evaluation.Odd.Codes.FrobDiagCat
public import SymPlGH.Decision.Spaces.Sharp.WordCat
public import SymPlGH.Decision.Spaces.Fibres.SwapSymmetry
public import SymPlGH.Core.SuccessivePassageMatrixPlacement
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Tensor.Symmetry.SuperCoords

/-!
# The codes are central symmetric letters of the code diagrams (Section 13)

Section 13 (finitely many codes with unitary self and mixed passages, the braid
relations, opposite passages inverse, naturality for the products, units and their adjoints), Section 43
(central symmetric letters and their conjugates), Section 15 (with the symmetry by cabling).

In the category of code diagrams `F.Diag` the one-letter words are central symmetric letters:

* the half-braiding of the letter `a` past a word is the crossing of `a` with each letter of the word in turn
  (`FrobCodeFamily.hb`); it is compatible with the tensor product of words and with the unit (`hb_tensor`,
  `hb_unit`), and on one letter it is the crossing of the two codes (`hb_letter`);
* the crossings of two letters are inverse to the opposite crossings and unitary (`sym_inv`, `sym_unitary`): the
  opposite passages are inverse on the codes and the passages are unitary;
* the passage of a code through another, and of a pair of codes through a code, is natural for the product, the unit
  and the crossings of the passing codes (`mul_crossPair`, `unit_cross`, `crossPair_sym`): these are the passage laws
  of the family and its braid relations, read in the coordinates of the words; inverting the passages gives the
  naturality of the half-braidings for every code diagram (`hb_natural`);
* so the letters are central symmetric letters (`FrobCodeFamily.centralLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.Tensor.Symmetry (mul_submatrix_id)
open scoped Matrix Kronecker

/-! ### Coordinates of short words -/

section Coordinates

variable {σ : Type} (X : σ → Type)

/-- The coordinates of a three-letter word, nested to the right. -/
def wordThree (s t u : σ) : wordOf X [s, t, u] ≃ X s × (X t × X u) :=
  Equiv.prodCongr (Equiv.refl _) (wordTwo X t u)

variable {X} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- The word Kronecker product of a one-letter and a two-letter matrix is the Kronecker product
    reindexed by three-letter coordinates. -/
theorem wordKron_one_two {s s' t t' u u' : σ} (A : Matrix (X s) (X s') ℂ)
    (B : Matrix (X t × X u) (X t' × X u') ℂ) :
    wordKron (A.submatrix (wordOne X s) (wordOne X s')) (B.submatrix (wordTwo X t u) (wordTwo X t' u')) =
      (A ⊗ₖ B).submatrix (wordThree X s t u) (wordThree X s' t' u') := rfl

/-- The word Kronecker product of a two-letter and a one-letter matrix is the reassociated
    Kronecker product reindexed by three-letter coordinates. -/
theorem wordKron_two_one {s s' t t' u u' : σ} (A : Matrix (X s × X t) (X s' × X t') ℂ)
    (B : Matrix (X u) (X u') ℂ) :
    wordKron (A.submatrix (wordTwo X s t) (wordTwo X s' t')) (B.submatrix (wordOne X u) (wordOne X u')) =
      ((A ⊗ₖ B).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
        (wordThree X s t u) (wordThree X s' t' u') := rfl

/-- The word Kronecker product of a one-to-two-letter and a one-letter matrix is the
    column-reassociated Kronecker product reindexed by two- and three-letter coordinates. -/
theorem wordKron_onetwo_one {s s' s'' u u' : σ} (A : Matrix (X s) (X s' × X s'') ℂ) (B : Matrix (X u) (X u') ℂ) :
    wordKron (A.submatrix (wordOne X s) (wordTwo X s' s'')) (B.submatrix (wordOne X u) (wordOne X u')) =
      ((A ⊗ₖ B).submatrix id (Equiv.prodAssoc _ _ _).symm).submatrix (wordTwo X s u) (wordThree X s' s'' u') :=
  rfl

/-- The word Kronecker product of a one-letter and a one-to-two-letter matrix is the Kronecker
    product reindexed by two- and three-letter coordinates. -/
theorem wordKron_one_onetwo {u u' s s' s'' : σ} (B : Matrix (X u) (X u') ℂ) (A : Matrix (X s) (X s' × X s'') ℂ) :
    wordKron (B.submatrix (wordOne X u) (wordOne X u')) (A.submatrix (wordOne X s) (wordTwo X s' s'')) =
      (B ⊗ₖ A).submatrix (wordTwo X u s) (wordThree X u' s' s'') := rfl

/-- The word Kronecker product of a state and a one-letter matrix is the Kronecker product
    reindexed by two-letter rows and one-letter columns. -/
theorem wordKron_unit_one {t u u' : σ} (A : Matrix (X t) Unit ℂ) (B : Matrix (X u) (X u') ℂ) :
    wordKron (A.submatrix (wordOne X t) (id : wordOf X [] → Unit)) (B.submatrix (wordOne X u) (wordOne X u')) =
      (A ⊗ₖ B).submatrix (wordTwo X t u) ((wordOne X u').trans (Equiv.punitProd _).symm) := rfl

/-- The word Kronecker product of a one-letter matrix and a state is the Kronecker product
    reindexed by two-letter rows and one-letter columns. -/
theorem wordKron_one_unit {u u' t : σ} (B : Matrix (X u) (X u') ℂ) (A : Matrix (X t) Unit ℂ) :
    wordKron (B.submatrix (wordOne X u) (wordOne X u')) (A.submatrix (wordOne X t) (id : wordOf X [] → Unit)) =
      (B ⊗ₖ A).submatrix (wordTwo X u t) ((wordOne X u').trans (Equiv.prodPUnit _).symm) := rfl

end Coordinates

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- The cabled crossing of a letter past a word: the crossing of the letter with each letter of the word in turn. -/
def crossWord (a : σ) : ∀ w : List σ, Matrix (F.word (w ++ [a])) (F.word (a :: w)) ℂ
  | [] => F.wordProj [a]
  | c :: w =>
    (id (wordKron (F.wordProj [c]) (crossWord a w)) : Matrix (F.word (c :: (w ++ [a]))) (F.word (c :: a :: w)) ℂ) *
      (id (wordKron (F.crossGen a c) (F.wordProj w)) : Matrix (F.word (c :: a :: w)) (F.word (a :: c :: w)) ℂ)

/-- The crossing of a letter with a word is a diagram. -/
theorem isDiagram_crossWord (a : σ) : ∀ w : List σ, F.IsDiagram (F.crossWord a w)
  | [] => F.isDiagram_wordProj [a]
  | c :: w => IsDiagram.comp (IsDiagram.kron (IsDiagram.cross a c) (F.isDiagram_wordProj w))
      (IsDiagram.kron (F.isDiagram_wordProj [c]) (isDiagram_crossWord a w))

/-- The word of one letter. -/
abbrev letter (a : σ) : F.Diag := ⟨[a]⟩

/-- **The crossing of two letters**: the crossing of the two codes, cut to the codes. -/
def sym (a c : σ) : F.letter a ⊗ F.letter c ⟶ F.letter c ⊗ F.letter a :=
  Diag.ofDiagram (F.crossGen a c) (IsDiagram.cross a c)

/-- **The half-braiding of a letter past a word**: the cabled crossing. -/
def hb (a : σ) (Y : F.Diag) : F.letter a ⊗ Y ⟶ Y ⊗ F.letter a :=
  Diag.ofDiagram (F.crossWord a Y.word) (F.isDiagram_crossWord a Y.word)

/-- The half-braiding of a code with the empty word is the identity. -/
theorem hb_nil (a : σ) : F.hb a (𝟙_ F.Diag) = 𝟙 _ := rfl

/-- The half-braiding of a code with `c :: Z` is the self-crossing with `c` followed by the
    half-braiding with `Z`. -/
theorem hb_cons (a c : σ) (Z : F.Diag) :
    F.hb a (F.letter c ⊗ Z) = (α_ (F.letter a) (F.letter c) Z).inv ≫ (F.sym a c ▷ Z) ≫
      (α_ (F.letter c) (F.letter a) Z).hom ≫ (F.letter c ◁ F.hb a Z) := by
  rw [show (α_ (F.letter a) (F.letter c) Z).inv = 𝟙 _ from rfl,
    show (α_ (F.letter c) (F.letter a) Z).hom = 𝟙 _ from rfl, Category.id_comp, Category.id_comp]
  rfl

/-- The half-braiding with `𝟙 ⊗ Y` is the half-braiding with `Y` conjugated by unitors. -/
theorem hb_unit_left (a : σ) (Y : F.Diag) :
    F.hb a (𝟙_ _ ⊗ Y) = (F.letter a ◁ (λ_ Y).hom) ≫ F.hb a Y ≫ ((λ_ Y).inv ▷ F.letter a) := by
  rw [show (λ_ Y).hom = 𝟙 _ from rfl, show (λ_ Y).inv = 𝟙 _ from rfl, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  rfl

/-- The half-braiding with `𝟙 ⊗ Y'` satisfies the hexagon form. -/
theorem hb_tensor_nil (a : σ) (Y' : F.Diag) :
    F.hb a (𝟙_ _ ⊗ Y') =
      (α_ _ _ _).inv ≫ F.hb a (𝟙_ _) ▷ Y' ≫ (α_ _ _ _).hom ≫ (𝟙_ _) ◁ F.hb a Y' ≫ (α_ _ _ _).inv := by
  rw [hb_unit_left, hb_nil]
  simp only [Diag.associator_hom, Diag.leftUnitor_hom, Diag.associator_inv, Diag.leftUnitor_inv,
    MonoidalCategory.id_whiskerLeft, MonoidalCategory.id_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- The hexagon form of the half-braiding passes from `W ⊗ Y'` to `(c ⊗ W) ⊗ Y'`. -/
theorem hb_tensor_cons (a c : σ) (W Y' : F.Diag)
    (ih : F.hb a (W ⊗ Y') = (α_ _ _ _).inv ≫ F.hb a W ▷ Y' ≫ (α_ _ _ _).hom ≫ W ◁ F.hb a Y' ≫ (α_ _ _ _).inv) :
    F.hb a ((F.letter c ⊗ W) ⊗ Y') = (α_ _ _ _).inv ≫ F.hb a (F.letter c ⊗ W) ▷ Y' ≫ (α_ _ _ _).hom ≫
      (F.letter c ⊗ W) ◁ F.hb a Y' ≫ (α_ _ _ _).inv := by
  rw [show F.hb a ((F.letter c ⊗ W) ⊗ Y') = F.hb a (F.letter c ⊗ (W ⊗ Y')) from rfl, hb_cons, hb_cons, ih]
  simp only [Diag.associator_hom, Diag.associator_inv, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whisker_assoc, MonoidalCategory.tensor_whiskerLeft,
    MonoidalCategory.whiskerRight_tensor, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- **The half-braidings are compatible with the tensor product of words.** -/
theorem hb_tensor (a : σ) (Y Y' : F.Diag) :
    F.hb a (Y ⊗ Y') = (α_ _ _ _).inv ≫ F.hb a Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ F.hb a Y' ≫ (α_ _ _ _).inv := by
  obtain ⟨w⟩ := Y
  induction w generalizing Y' with
  | nil => exact F.hb_tensor_nil a Y'
  | cons c w ih => exact F.hb_tensor_cons a c ⟨w⟩ Y' (ih Y')

/-- **The half-braiding past one letter is the crossing of the two letters.** -/
theorem hb_letter (a b : σ) : F.hb a (F.letter b) = F.sym a b := by
  have h := F.hb_cons a b (𝟙_ _)
  rw [hb_nil, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerRight_id, Diag.associator_hom,
    Diag.associator_inv, Diag.rightUnitor_hom, Diag.rightUnitor_inv] at h
  simp only [Category.assoc, Category.comp_id, eqToHom_trans_assoc, eqToHom_trans] at h
  refine h.trans ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The half-braiding of a code with the unit is the composite of unitors. -/
theorem hb_unit (a : σ) : F.hb a (𝟙_ F.Diag) = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [hb_nil, Diag.rightUnitor_hom, Diag.leftUnitor_inv, eqToHom_trans]
  rfl

/-- **The half-braidings are unitary when the crossings of letters are unitary on both sides.** -/
theorem hb_unitary_of_sym
    (hs : ∀ c e : σ, (Diag.monoidalDagger F).adjoint (F.sym c e) ≫ F.sym c e = 𝟙 _ ∧
      F.sym c e ≫ (Diag.monoidalDagger F).adjoint (F.sym c e) = 𝟙 _) (b : σ) (Y : F.Diag) :
    (Diag.monoidalDagger F).adjoint (F.hb b Y) ≫ F.hb b Y = 𝟙 _ ∧
      F.hb b Y ≫ (Diag.monoidalDagger F).adjoint (F.hb b Y) = 𝟙 _ := by
  let d : SymPlGH.MonoidalDagger F.Diag := Diag.monoidalDagger F
  obtain ⟨w⟩ := Y
  induction w with
  | nil =>
    rw [show (⟨[]⟩ : F.Diag) = 𝟙_ _ from rfl, hb_nil, d.adjoint_id]
    exact ⟨Category.id_comp _, Category.id_comp _⟩
  | cons c w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    change d.adjoint (F.hb b (F.letter c ⊗ ⟨w⟩)) ≫ F.hb b (F.letter c ⊗ ⟨w⟩) = 𝟙 _ ∧
      F.hb b (F.letter c ⊗ ⟨w⟩) ≫ d.adjoint (F.hb b (F.letter c ⊗ ⟨w⟩)) = 𝟙 _
    have ea : ∀ X Y Z : F.Diag, d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
      rw [← d.adjoint_associator, d.adjoint_adjoint]
    rw [hb_cons]
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, ea,
      Category.assoc, Iso.hom_inv_id_assoc]
    constructor
    · rw [← MonoidalCategory.comp_whiskerRight_assoc, (hs b c).1, MonoidalCategory.id_whiskerRight,
        Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, ih1]
      exact MonoidalCategory.whiskerLeft_id _ _
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih2, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, (hs b c).2,
        MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-! ### The crossings of two letters -/

/-- The cut self-crossings in both directions compose to the projection. -/
theorem cross_cross (a c : σ) :
    F.T c a * ((F.code c).P ⊗ₖ (F.code a).P) * (F.T a c * ((F.code a).P ⊗ₖ (F.code c).P)) =
      (F.code a).P ⊗ₖ (F.code c).P := by
  rw [F.opposite a c, Matrix.mul_assoc, ← Matrix.mul_assoc ((F.code c).P ⊗ₖ (F.code a).P), ← F.T_support a c,
    Matrix.mul_assoc, F.kron_proj_idem, ← Matrix.mul_assoc, (F.laws a c).iso, Matrix.one_mul]

/-- The cut self-crossing of two codes is a coisometry onto the swapped projection. -/
theorem cross_adjoint (a c : σ) :
    F.T a c * ((F.code a).P ⊗ₖ (F.code c).P) * (F.T a c * ((F.code a).P ⊗ₖ (F.code c).P))ᴴ =
      (F.code c).P ⊗ₖ (F.code a).P := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, (F.code a).adj, (F.code c).adj, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((F.code a).P ⊗ₖ (F.code c).P) ((F.code a).P ⊗ₖ (F.code c).P), F.kron_proj_idem,
    ← Matrix.mul_assoc, F.T_support, Matrix.mul_assoc, (F.laws a c).coiso, Matrix.mul_one]

/-- The cut self-crossing is an isometry onto the projection. -/
theorem cross_adjoint' (a c : σ) :
    (F.T a c * ((F.code a).P ⊗ₖ (F.code c).P))ᴴ * (F.T a c * ((F.code a).P ⊗ₖ (F.code c).P)) =
      (F.code a).P ⊗ₖ (F.code c).P := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, (F.code a).adj, (F.code c).adj, Matrix.mul_assoc,
    ← Matrix.mul_assoc (F.T a c)ᴴ, (F.laws a c).iso, Matrix.one_mul, F.kron_proj_idem]

/-- **The crossing of two letters is inverse to the opposite crossing.** -/
theorem sym_inv (a c : σ) : F.sym a c ≫ F.sym c a = 𝟙 _ := by
  apply Subtype.ext
  change F.crossGen c a * F.crossGen a c = F.wordProj [a, c]
  rw [crossGen, crossGen, Matrix.submatrix_mul_equiv, F.cross_cross, wordProj_pair]

/-- **The crossings of two letters are unitary.** -/
theorem sym_unitary (a c : σ) : (Diag.monoidalDagger F).adjoint (F.sym a c) ≫ F.sym a c = 𝟙 _ := by
  apply Subtype.ext
  change F.crossGen a c * (F.crossGen a c)ᴴ = F.wordProj [c, a]
  rw [crossGen, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, F.cross_adjoint, wordProj_pair]

/-- The self-crossing of two codes is an isometry. -/
theorem sym_unitary' (a c : σ) : F.sym a c ≫ (Diag.monoidalDagger F).adjoint (F.sym a c) = 𝟙 _ := by
  apply Subtype.ext
  change (F.crossGen a c)ᴴ * F.crossGen a c = F.wordProj [a, c]
  rw [crossGen, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, F.cross_adjoint', wordProj_pair]

/-- The half-braiding of a code with every word is unitary. -/
theorem hb_unitary (b : σ) (Y : F.Diag) :
    (Diag.monoidalDagger F).adjoint (F.hb b Y) ≫ F.hb b Y = 𝟙 _ ∧
      F.hb b Y ≫ (Diag.monoidalDagger F).adjoint (F.hb b Y) = 𝟙 _ :=
  F.hb_unitary_of_sym (fun c e => ⟨F.sym_unitary c e, F.sym_unitary' c e⟩) b Y

/-! ### The crossing of a pair of letters past a letter -/

/-- The crossing of a two-letter word past a letter: the second letter crosses first. -/
def crossPair (a s t : σ) : (F.letter s ⊗ F.letter t) ⊗ F.letter a ⟶ F.letter a ⊗ (F.letter s ⊗ F.letter t) :=
  (F.letter s ◁ F.sym t a) ≫ (F.sym s a ▷ F.letter t)

/-- The half-braiding with a two-letter word is the composite of the self-crossings. -/
theorem hb_pair (a s t : σ) :
    F.hb a (F.letter s ⊗ F.letter t) = (F.sym a s ▷ F.letter t) ≫ (F.letter s ◁ F.sym a t) := by
  rw [hb_cons, hb_letter, show (α_ (F.letter a) (F.letter s) (F.letter t)).inv = 𝟙 _ from rfl,
    show (α_ (F.letter s) (F.letter a) (F.letter t)).hom = 𝟙 _ from rfl, Category.id_comp, Category.id_comp]

/-- The inverse pair crossing followed by the half-braiding is the identity. -/
theorem crossPair_hb (a s t : σ) : F.crossPair a s t ≫ F.hb a (F.letter s ⊗ F.letter t) = 𝟙 _ := by
  have h1 : F.sym s a ▷ F.letter t ≫ F.sym a s ▷ F.letter t = 𝟙 ((F.letter s ⊗ F.letter a) ⊗ F.letter t) := by
    rw [← MonoidalCategory.comp_whiskerRight, sym_inv]
    exact MonoidalCategory.id_whiskerRight _ _
  have h2 : F.letter s ◁ F.sym t a ≫ F.letter s ◁ F.sym a t = 𝟙 (F.letter s ⊗ (F.letter t ⊗ F.letter a)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, sym_inv]
    exact MonoidalCategory.whiskerLeft_id _ _
  rw [hb_pair, crossPair, Category.assoc, reassoc_of% h1]
  exact h2

/-- The half-braiding followed by the inverse pair crossing is the identity. -/
theorem hb_crossPair (a s t : σ) : F.hb a (F.letter s ⊗ F.letter t) ≫ F.crossPair a s t = 𝟙 _ := by
  have h1 : F.letter s ◁ F.sym a t ≫ F.letter s ◁ F.sym t a = 𝟙 (F.letter s ⊗ (F.letter a ⊗ F.letter t)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, sym_inv]
    exact MonoidalCategory.whiskerLeft_id _ _
  have h2 : F.sym a s ▷ F.letter t ≫ F.sym s a ▷ F.letter t = 𝟙 ((F.letter a ⊗ F.letter s) ⊗ F.letter t) := by
    rw [← MonoidalCategory.comp_whiskerRight, sym_inv]
    exact MonoidalCategory.id_whiskerRight _ _
  rw [hb_pair, crossPair, Category.assoc, reassoc_of% h1]
  exact h2

/-! ### The passage laws in the coordinates of the codes -/

/-- The projection onto the passed code passes through the passage of a pair of codes. -/
theorem carrier_succ (a s t : σ) :
    ((F.code a).P ⊗ₖ (1 : Matrix ((F.code s).H × (F.code t).H) ((F.code s).H × (F.code t).H) ℂ)) *
        (successiveCablePassage (F.T s a) (F.T t a) * (((F.code s).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P)) =
      successiveCablePassage (F.T s a) (F.T t a) * (((F.code s).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P) := by
  rw [← Matrix.mul_assoc, ← successiveCablePassage_carrierNaturality (F.T s a) (F.T t a) (F.T s a) (F.T t a)
    (F.code a).P (F.carrier s a) (F.carrier t a), Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    (F.code a).idem]

/-- The projections onto all three codes pass through the passage of a pair of codes. -/
theorem proj_succ (a s t : σ) :
    ((F.code a).P ⊗ₖ ((F.code s).P ⊗ₖ (F.code t).P)) *
        (successiveCablePassage (F.T s a) (F.T t a) * (((F.code s).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P)) =
      successiveCablePassage (F.T s a) (F.T t a) * (((F.code s).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P) := by
  have hk := MatrixPassNatural.kronecker (F.laws s a).support (F.laws t a).support
  unfold MatrixPassNatural at hk
  rw [show (F.code a).P ⊗ₖ ((F.code s).P ⊗ₖ (F.code t).P) =
      ((F.code a).P ⊗ₖ (1 : Matrix ((F.code s).H × (F.code t).H) ((F.code s).H × (F.code t).H) ℂ)) *
        ((1 : Matrix (F.code a).H (F.code a).H ℂ) ⊗ₖ ((F.code s).P ⊗ₖ (F.code t).P)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (successiveCablePassage _ _), ← hk, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, F.kron_proj_idem, Matrix.one_mul, F.carrier_succ]

/-- **The passage of a code past another is natural for its product** (the passage law `mul`), cut to the codes. -/
theorem passMul (a t : σ) :
    F.T t a * ((F.code t).P ⊗ₖ (F.code a).P) * ((F.code t).m ⊗ₖ (F.code a).P) =
      ((F.code a).P ⊗ₖ (F.code t).m) * (successiveCablePassage (F.T t a) (F.T t a) *
        (((F.code t).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P)) := by
  have hm := (F.laws t a).mul
  unfold MatrixPassNatural at hm
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, (F.code t).supp.output, (F.code a).idem,
    show (F.code t).m ⊗ₖ (F.code a).P = ((F.code t).m ⊗ₖ (1 : Matrix (F.code a).H (F.code a).H ℂ)) *
      (((F.code t).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P) by
      rw [← Matrix.mul_kronecker_mul, (F.code t).mul_input, Matrix.one_mul],
    ← Matrix.mul_assoc, hm, Matrix.mul_assoc,
    show (F.code a).P ⊗ₖ (F.code t).m = ((1 : Matrix (F.code a).H (F.code a).H ℂ) ⊗ₖ (F.code t).m) *
      ((F.code a).P ⊗ₖ (1 : Matrix ((F.code t).H × (F.code t).H) ((F.code t).H × (F.code t).H) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    Matrix.mul_assoc, F.carrier_succ]

/-- **The passage of a code past another is natural for its unit** (the passage law `unit`), cut to the codes. -/
theorem passUnit (a t : σ) :
    F.T t a * ((F.code t).P ⊗ₖ (F.code a).P) * ((F.code t).η ⊗ₖ (F.code a).P) =
      ((F.code a).P ⊗ₖ (F.code t).η).submatrix id (Equiv.prodComm Unit (F.code a).H) := by
  have hu := (F.laws t a).unit
  unfold MatrixPassNatural at hu
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, (F.code t).supp.unitSupport, (F.code a).idem,
    show (F.code t).η ⊗ₖ (F.code a).P = ((F.code t).η ⊗ₖ (1 : Matrix (F.code a).H (F.code a).H ℂ)) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ (F.code a).P) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    ← Matrix.mul_assoc, hu]
  ext ⟨i, j⟩ ⟨⟨⟩, h⟩
  simp [Matrix.mul_apply, unitCarrierPassage, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply,
    mul_comm]

/-- **The crossings are natural for the crossings** (the braid relations), cut to the codes. -/
theorem pass_cross (a s t : σ) :
    ((F.code a).P ⊗ₖ (F.T s t * ((F.code s).P ⊗ₖ (F.code t).P))) *
        (successiveCablePassage (F.T s a) (F.T t a) * (((F.code s).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P)) =
      successiveCablePassage (F.T t a) (F.T s a) * (((F.code t).P ⊗ₖ (F.code s).P) ⊗ₖ (F.code a).P) *
        ((F.T s t * ((F.code s).P ⊗ₖ (F.code t).P)) ⊗ₖ (F.code a).P) := by
  have hb := (probeHalfBraid_iff_cableNatural (F.T s t) (F.T s a) (F.T t a)).mp (F.braid s t a)
  unfold MatrixPassNatural at hb
  rw [Matrix.mul_assoc (successiveCablePassage (F.T t a) (F.T s a)), ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_assoc ((F.code t).P ⊗ₖ (F.code s).P), ← F.T_support s t, Matrix.mul_assoc, F.kron_proj_idem,
    (F.code a).idem,
    show (F.T s t * ((F.code s).P ⊗ₖ (F.code t).P)) ⊗ₖ (F.code a).P =
      (F.T s t ⊗ₖ (1 : Matrix (F.code a).H (F.code a).H ℂ)) * (((F.code s).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc (successiveCablePassage (F.T t a) (F.T s a)), hb, Matrix.mul_assoc,
    show (F.code a).P ⊗ₖ (F.T s t * ((F.code s).P ⊗ₖ (F.code t).P)) =
      ((1 : Matrix (F.code a).H (F.code a).H ℂ) ⊗ₖ F.T s t) * ((F.code a).P ⊗ₖ ((F.code s).P ⊗ₖ (F.code t).P)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    Matrix.mul_assoc, F.proj_succ]

/-- The passage of a pair of codes past a code in the coordinates of the codes. -/
theorem cross_pair_h (a s t : σ) :
    ((F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) ⊗ₖ (F.code t).P).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * ((F.code s).P ⊗ₖ (F.T t a * ((F.code t).P ⊗ₖ (F.code a).P))) =
      (successiveCablePassage (F.T s a) (F.T t a) * (((F.code s).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P)).submatrix
        id (Equiv.prodAssoc _ _ _).symm := by
  have hMt : ((F.code a).P ⊗ₖ (F.code t).P) * (F.T t a * ((F.code t).P ⊗ₖ (F.code a).P)) =
      F.T t a * ((F.code t).P ⊗ₖ (F.code a).P) := by
    rw [← Matrix.mul_assoc, ← F.T_support t a, Matrix.mul_assoc, F.kron_proj_idem]
  have hQ : ((F.code s).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P =
      ((F.code s).P ⊗ₖ ((F.code t).P ⊗ₖ (F.code a).P)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [← Matrix.kronecker_assoc', Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  rw [show (F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) ⊗ₖ (F.code t).P =
      (F.T s a ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) * (((F.code s).P ⊗ₖ (F.code a).P) ⊗ₖ (F.code t).P) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    Matrix.submatrix_mul _ _ _ (Equiv.prodAssoc _ _ _).symm _ (Equiv.bijective _), Matrix.kronecker_assoc',
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, (F.code s).idem, hMt, successiveCablePassage_eq_placements,
    Matrix.mul_assoc, ← mul_submatrix_id]
  congr 1
  rw [hQ, Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id,
    Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-! ### The product, the unit and the crossings as arrows -/

/-- The product of a code, as an arrow of the code diagrams. -/
def mul (t : σ) : F.letter t ⊗ F.letter t ⟶ F.letter t := Diag.ofDiagram (F.mulGen t) (IsDiagram.mul t)

/-- The unit of a code, as an arrow of the code diagrams. -/
def unit (t : σ) : 𝟙_ F.Diag ⟶ F.letter t := Diag.ofDiagram (F.unitGen t) (IsDiagram.unit t)

/-- The word projection of a letter is the code projection. -/
theorem wordProj_letter (a : σ) : F.wordProj (F.letter a).word = F.projGen a := F.wordProj_single a

/-- The matrix of the self-crossing of two codes is the cut self-crossing `T a c * (P ⊗ₖ P)`,
    reindexed by two-letter coordinates. -/
theorem sym_val (a c : σ) :
    (F.sym a c).1 = (F.T a c * ((F.code a).P ⊗ₖ (F.code c).P)).submatrix (wordTwo (fun u => (F.code u).H) c a)
      (wordTwo (fun u => (F.code u).H) a c) := rfl

/-- The matrix of the multiplication of `t` whiskered on the right by a letter is the reassociated
    Kronecker product of the multiplication with the code projection of the letter, reindexed by
    word coordinates. -/
theorem mul_whiskerRight_val (t a : σ) :
    (F.mul t ▷ F.letter a).1 = (((F.code t).m ⊗ₖ (F.code a).P).submatrix id (Equiv.prodAssoc _ _ _).symm).submatrix
      (wordTwo (fun u => (F.code u).H) t a) (wordThree (fun u => (F.code u).H) t t a) := by
  rw [Diag.whiskerRight_val, show (F.mul t).1 = F.mulGen t from rfl, mulGen_eq,
    F.wordProj_letter, projGen]
  exact wordKron_onetwo_one _ _

/-- The matrix of the multiplication of `t` whiskered on the left by a letter is the Kronecker
    product of the code projection of the letter with the multiplication, reindexed by word
    coordinates. -/
theorem whiskerLeft_mul_val (a t : σ) :
    (F.letter a ◁ F.mul t).1 = ((F.code a).P ⊗ₖ (F.code t).m).submatrix (wordTwo (fun u => (F.code u).H) a t)
      (wordThree (fun u => (F.code u).H) a t t) := by
  rw [Diag.whiskerLeft_val, show (F.mul t).1 = F.mulGen t from rfl, mulGen_eq,
    F.wordProj_letter, projGen]
  exact wordKron_one_onetwo _ _

/-- The matrix of the unit of `t` whiskered on the right by a letter is the Kronecker product of
    the unit with the code projection of the letter, reindexed by word coordinates. -/
theorem unit_whiskerRight_val (t a : σ) :
    (F.unit t ▷ F.letter a).1 = ((F.code t).η ⊗ₖ (F.code a).P).submatrix (wordTwo (fun u => (F.code u).H) t a)
      ((wordOne (fun u => (F.code u).H) a).trans (Equiv.punitProd _).symm) := by
  rw [Diag.whiskerRight_val, show (F.unit t).1 = F.unitGen t from rfl, unitGen_eq,
    F.wordProj_letter, projGen]
  exact wordKron_unit_one _ _

/-- The matrix of the unit of `t` whiskered on the left by a letter is the Kronecker product of the
    code projection of the letter with the unit, reindexed by word coordinates. -/
theorem whiskerLeft_unit_val (a t : σ) :
    (F.letter a ◁ F.unit t).1 = ((F.code a).P ⊗ₖ (F.code t).η).submatrix (wordTwo (fun u => (F.code u).H) a t)
      ((wordOne (fun u => (F.code u).H) a).trans (Equiv.prodPUnit _).symm) := by
  rw [Diag.whiskerLeft_val, show (F.unit t).1 = F.unitGen t from rfl, unitGen_eq,
    F.wordProj_letter, projGen]
  exact wordKron_one_unit _ _

/-- The matrix of a left-whiskered self-crossing is the Kronecker product of the code projection of
    `a` with the cut self-crossing of `s` and `t`, reindexed by three-letter coordinates. -/
theorem whiskerLeft_sym_val (a s t : σ) :
    (F.letter a ◁ F.sym s t).1 = ((F.code a).P ⊗ₖ (F.T s t * ((F.code s).P ⊗ₖ (F.code t).P))).submatrix
      (wordThree (fun u => (F.code u).H) a t s) (wordThree (fun u => (F.code u).H) a s t) := by
  rw [Diag.whiskerLeft_val, F.sym_val, F.wordProj_letter, projGen]
  exact wordKron_one_two _ _

/-- The matrix of a right-whiskered self-crossing is the reassociated Kronecker product of the cut
    self-crossing of `s` and `t` with the code projection of `a`, reindexed by three-letter
    coordinates. -/
theorem sym_whiskerRight_val (s t a : σ) :
    (F.sym s t ▷ F.letter a).1 = (((F.T s t * ((F.code s).P ⊗ₖ (F.code t).P)) ⊗ₖ (F.code a).P).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
        (wordThree (fun u => (F.code u).H) t s a) (wordThree (fun u => (F.code u).H) s t a) := by
  rw [Diag.whiskerRight_val, F.sym_val, F.wordProj_letter, projGen]
  exact wordKron_two_one _ _

/-- The matrix of the pair crossing is the successive cable passage of `T s a` and `T t a`, cut by
    the code projections and reindexed by three-letter coordinates. -/
theorem crossPair_val (a s t : σ) :
    (F.crossPair a s t).1 = ((successiveCablePassage (F.T s a) (F.T t a) *
      (((F.code s).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P)).submatrix id (Equiv.prodAssoc _ _ _).symm).submatrix
        (wordThree (fun u => (F.code u).H) a s t) (wordThree (fun u => (F.code u).H) s t a) := by
  rw [crossPair, Diag.comp_val, F.whiskerLeft_sym_val, F.sym_whiskerRight_val]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    (congrArg (fun M => Matrix.submatrix M (wordThree (fun u => (F.code u).H) a s t)
      (wordThree (fun u => (F.code u).H) s t a)) (F.cross_pair_h a s t))

/-- **The passage of a code is natural for the product of the passing code.** -/
theorem mul_crossPair (a t : σ) :
    (F.mul t ▷ F.letter a) ≫ F.sym t a = F.crossPair a t t ≫ (F.letter a ◁ F.mul t) := by
  apply Subtype.ext
  rw [Diag.comp_val, Diag.comp_val, F.sym_val, F.mul_whiskerRight_val, F.whiskerLeft_mul_val, F.crossPair_val]
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    ((congrArg (fun M => Matrix.submatrix M (wordTwo (fun u => (F.code u).H) a t)
      (wordThree (fun u => (F.code u).H) t t a)) ?_).trans (Matrix.submatrix_mul_equiv _ _ _ _ _).symm)
  rw [mul_submatrix_id, mul_submatrix_id, F.passMul]

/-- **The passage of a code is natural for the unit of the passing code.** -/
theorem unit_cross (a t : σ) : (F.unit t ▷ F.letter a) ≫ F.sym t a = F.letter a ◁ F.unit t := by
  apply Subtype.ext
  rw [Diag.comp_val, F.sym_val, F.unit_whiskerRight_val, F.whiskerLeft_unit_val]
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_
  rw [F.passUnit]
  rfl

/-- **The passage of a pair of codes is natural for their crossing** (the braid relation). -/
theorem crossPair_sym (a s t : σ) :
    F.crossPair a s t ≫ (F.letter a ◁ F.sym s t) = (F.sym s t ▷ F.letter a) ≫ F.crossPair a t s := by
  apply Subtype.ext
  rw [Diag.comp_val, Diag.comp_val, F.whiskerLeft_sym_val, F.sym_whiskerRight_val, F.crossPair_val,
    F.crossPair_val]
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    ((congrArg (fun M => Matrix.submatrix M (wordThree (fun u => (F.code u).H) a t s)
      (wordThree (fun u => (F.code u).H) s t a)) ?_).trans (Matrix.submatrix_mul_equiv _ _ _ _ _).symm)
  rw [mul_submatrix_id, F.pass_cross]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

/-! ### Naturality of the half-braidings -/

/-- The half-braiding is natural for the multiplications. -/
theorem hb_natural_mul (a t : σ) :
    F.letter a ◁ F.mul t ≫ F.hb a (F.letter t) = F.hb a (F.letter t ⊗ F.letter t) ≫ F.mul t ▷ F.letter a := by
  rw [hb_letter]
  symm
  calc F.hb a (F.letter t ⊗ F.letter t) ≫ F.mul t ▷ F.letter a
      = F.hb a (F.letter t ⊗ F.letter t) ≫ (F.mul t ▷ F.letter a ≫ F.sym t a) ≫ F.sym a t := by
        rw [Category.assoc, F.sym_inv, Category.comp_id]
    _ = F.letter a ◁ F.mul t ≫ F.sym a t := by
        rw [F.mul_crossPair, Category.assoc, reassoc_of% (F.hb_crossPair a t t)]

/-- The half-braiding is natural for the units. -/
theorem hb_natural_unit (a t : σ) :
    F.letter a ◁ F.unit t ≫ F.hb a (F.letter t) = F.hb a (𝟙_ _) ≫ F.unit t ▷ F.letter a := by
  rw [hb_letter, hb_nil, Category.id_comp, ← F.unit_cross, Category.assoc, F.sym_inv, Category.comp_id]

/-- The half-braiding is natural for the self-crossings. -/
theorem hb_natural_sym (a s t : σ) :
    F.letter a ◁ F.sym s t ≫ F.hb a (F.letter t ⊗ F.letter s) =
      F.hb a (F.letter s ⊗ F.letter t) ≫ F.sym s t ▷ F.letter a := by
  symm
  calc F.hb a (F.letter s ⊗ F.letter t) ≫ F.sym s t ▷ F.letter a
      = F.hb a (F.letter s ⊗ F.letter t) ≫ (F.sym s t ▷ F.letter a ≫ F.crossPair a t s) ≫
          F.hb a (F.letter t ⊗ F.letter s) := by
        rw [Category.assoc, F.crossPair_hb, Category.comp_id]
    _ = F.letter a ◁ F.sym s t ≫ F.hb a (F.letter t ⊗ F.letter s) := by
        rw [← F.crossPair_sym, Category.assoc, reassoc_of% (F.hb_crossPair a s t)]

/-- The half-braiding is natural for all code diagrams. -/
theorem hb_natural_diagram (a : σ) {w w' : List σ} {g : Matrix (F.word w') (F.word w) ℂ} (hg : F.IsDiagram g) :
    F.letter a ◁ (Diag.ofDiagram g hg : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) ≫ F.hb a ⟨w'⟩ =
      F.hb a ⟨w⟩ ≫ (Diag.ofDiagram g hg : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) ▷ F.letter a := by
  induction hg with
  | mul s => exact F.hb_natural_mul a s
  | unit s => exact F.hb_natural_unit a s
  | proj s =>
    rw [show (Diag.ofDiagram (F.projGen s) (IsDiagram.proj s) : (⟨[s]⟩ : F.Diag) ⟶ ⟨[s]⟩) = 𝟙 _ from
      Subtype.ext (F.wordProj_single s).symm, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Category.comp_id]
  | cross s t => exact F.hb_natural_sym a s t
  | empty =>
    rw [show (Diag.ofDiagram (1 : Matrix (F.word []) (F.word []) ℂ) IsDiagram.empty : (⟨[]⟩ : F.Diag) ⟶ ⟨[]⟩) =
      𝟙 _ from rfl, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Category.comp_id]
  | @zero w w' =>
    rw [show (Diag.ofDiagram (0 : Matrix (F.word w') (F.word w) ℂ) IsDiagram.zero : (⟨w⟩ : F.Diag) ⟶ ⟨w'⟩) = 0
      from rfl, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero]
  | @comp u v w f g hf hg ihf ihg =>
    change F.letter a ◁ (Diag.ofDiagram f hf ≫ Diag.ofDiagram g hg) ≫ F.hb a ⟨w⟩ =
      F.hb a ⟨u⟩ ≫ (Diag.ofDiagram f hf ≫ Diag.ofDiagram g hg) ▷ F.letter a
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihg, ← Category.assoc, ihf, Category.assoc,
      MonoidalCategory.comp_whiskerRight]
  | @kron v w v' w' f g hf hg ihf ihg =>
    change F.letter a ◁ (Diag.ofDiagram f hf ⊗ₘ Diag.ofDiagram g hg) ≫ F.hb a ((⟨v⟩ : F.Diag) ⊗ ⟨v'⟩) =
      F.hb a ((⟨w⟩ : F.Diag) ⊗ ⟨w'⟩) ≫ (Diag.ofDiagram f hf ⊗ₘ Diag.ofDiagram g hg) ▷ F.letter a
    rw [hb_tensor, hb_tensor]
    exact Decision.Spaces.Fibres.slide_tensor _ _ _ _ _ _ ihf ihg
  | @adjoint w w' f hf ih =>
    let d := Diag.monoidalDagger F
    have e := congrArg d.adjoint ih
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at e
    change F.letter a ◁ d.adjoint (Diag.ofDiagram f hf) ≫ F.hb a ⟨w⟩ =
      F.hb a ⟨w'⟩ ≫ d.adjoint (Diag.ofDiagram f hf) ▷ F.letter a
    calc F.letter a ◁ d.adjoint (Diag.ofDiagram f hf) ≫ F.hb a ⟨w⟩
        = F.hb a ⟨w'⟩ ≫ (d.adjoint (F.hb a ⟨w'⟩) ≫ F.letter a ◁ d.adjoint (Diag.ofDiagram f hf)) ≫
            F.hb a ⟨w⟩ := by
          rw [← Category.assoc, ← Category.assoc, (F.hb_unitary a ⟨w'⟩).2, Category.id_comp]
      _ = F.hb a ⟨w'⟩ ≫ d.adjoint (Diag.ofDiagram f hf) ▷ F.letter a := by
          rw [e, Category.assoc, (F.hb_unitary a ⟨w⟩).1, Category.comp_id]
  | @add w w' f g hf hg ihf ihg =>
    change F.letter a ◁ (Diag.ofDiagram f hf + Diag.ofDiagram g hg) ≫ F.hb a ⟨w'⟩ =
      F.hb a ⟨w⟩ ≫ (Diag.ofDiagram f hf + Diag.ofDiagram g hg) ▷ F.letter a
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, ihf, ihg, MonoidalPreadditive.add_whiskerRight,
      Preadditive.comp_add]
  | @smul w w' c f hf ih =>
    change F.letter a ◁ (c • Diag.ofDiagram f hf) ≫ F.hb a ⟨w'⟩ =
      F.hb a ⟨w⟩ ≫ (c • Diag.ofDiagram f hf) ▷ F.letter a
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, ih, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

/-- **The half-braidings are natural for every code diagram.** -/
theorem hb_natural (a : σ) {Y Y' : F.Diag} (f : Y ⟶ Y') :
    F.letter a ◁ f ≫ F.hb a Y' = F.hb a Y ≫ f ▷ F.letter a :=
  F.hb_natural_diagram a f.2

/-- **The letters of the code diagrams are central symmetric letters** (Lemma 43.6). -/
def centralLetters : Decision.Spaces.Sharp.CentralLetters (fun a : σ => F.letter a) (Diag.monoidalDagger F) where
  hb := F.hb
  natural := F.hb_natural
  tensor := F.hb_tensor
  unit := F.hb_unit
  unitary a Y := (F.hb_unitary a Y).1
  unitary' a Y := (F.hb_unitary a Y).2
  symm a b := by rw [hb_letter, hb_letter]; exact F.sym_inv a b

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
