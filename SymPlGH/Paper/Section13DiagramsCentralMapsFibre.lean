module

public import SymPlGH.Paper.Section13DiagramsCentralMaps

/-!
# The diagrams with central maps: central letters and the super fibre (Section 13)

In the category of the diagrams of a family of codes with central maps (`CentralMaps.Diag`), exactly as in the code
diagrams: the one-letter words are central symmetric letters, the half-braidings being natural also for the central
maps, which every code passes (`CentralMaps.hb_natural_diagram`); the codes are self-dual through their algebras; so
the ranges of the central words carry a unitary super fibre whose parity is the identity on the ranges with cups
exchanged by the symmetry (`CentralMaps.exists_parityFibre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.Tensor.Symmetry (mul_submatrix_id ConjugatePair)
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

namespace FrobCodeFamily.CentralMaps

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (E : F.CentralMaps)

/-- The crossing of a letter with a word is a diagram with central maps. -/
theorem isDiag_crossWord (a : σ) (w : List σ) : E.IsDiag (F.crossWord a w) :=
  E.isDiag_of_isDiagram (F.isDiagram_crossWord a w)



/-- The word of one letter. -/
abbrev letter (a : σ) : E.Diag := ⟨[a]⟩

/-- **The crossing of two letters**: the crossing of the two codes, cut to the codes. -/
def sym (a c : σ) : E.letter a ⊗ E.letter c ⟶ E.letter c ⊗ E.letter a :=
  Diag.ofDiagram (F.crossGen a c) (IsDiag.cross a c)

/-- **The half-braiding of a letter past a word**: the cabled crossing. -/
def hb (a : σ) (Y : E.Diag) : E.letter a ⊗ Y ⟶ Y ⊗ E.letter a :=
  Diag.ofDiagram (F.crossWord a Y.word) (E.isDiag_crossWord a Y.word)

/-- The half-braiding of a code with the empty word is the identity. -/
theorem hb_nil (a : σ) : E.hb a (𝟙_ E.Diag) = 𝟙 _ := rfl

/-- The half-braiding of a code with `c :: Z` is the self-crossing with `c` followed by the
    half-braiding with `Z`. -/
theorem hb_cons (a c : σ) (Z : E.Diag) :
    E.hb a (E.letter c ⊗ Z) = (α_ (E.letter a) (E.letter c) Z).inv ≫ (E.sym a c ▷ Z) ≫
      (α_ (E.letter c) (E.letter a) Z).hom ≫ (E.letter c ◁ E.hb a Z) := by
  rw [show (α_ (E.letter a) (E.letter c) Z).inv = 𝟙 _ from rfl,
    show (α_ (E.letter c) (E.letter a) Z).hom = 𝟙 _ from rfl, Category.id_comp, Category.id_comp]
  rfl

/-- The half-braiding with `𝟙 ⊗ Y` is the half-braiding with `Y` conjugated by unitors. -/
theorem hb_unit_left (a : σ) (Y : E.Diag) :
    E.hb a (𝟙_ _ ⊗ Y) = (E.letter a ◁ (λ_ Y).hom) ≫ E.hb a Y ≫ ((λ_ Y).inv ▷ E.letter a) := by
  rw [show (λ_ Y).hom = 𝟙 _ from rfl, show (λ_ Y).inv = 𝟙 _ from rfl, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  rfl

/-- The half-braiding with `𝟙 ⊗ Y'` satisfies the hexagon form. -/
theorem hb_tensor_nil (a : σ) (Y' : E.Diag) :
    E.hb a (𝟙_ _ ⊗ Y') =
      (α_ _ _ _).inv ≫ E.hb a (𝟙_ _) ▷ Y' ≫ (α_ _ _ _).hom ≫ (𝟙_ _) ◁ E.hb a Y' ≫ (α_ _ _ _).inv := by
  rw [hb_unit_left, hb_nil]
  simp only [Diag.associator_hom, Diag.leftUnitor_hom, Diag.associator_inv, Diag.leftUnitor_inv,
    MonoidalCategory.id_whiskerLeft, MonoidalCategory.id_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- The hexagon form of the half-braiding passes from `W ⊗ Y'` to `(c ⊗ W) ⊗ Y'`. -/
theorem hb_tensor_cons (a c : σ) (W Y' : E.Diag)
    (ih : E.hb a (W ⊗ Y') = (α_ _ _ _).inv ≫ E.hb a W ▷ Y' ≫ (α_ _ _ _).hom ≫ W ◁ E.hb a Y' ≫ (α_ _ _ _).inv) :
    E.hb a ((E.letter c ⊗ W) ⊗ Y') = (α_ _ _ _).inv ≫ E.hb a (E.letter c ⊗ W) ▷ Y' ≫ (α_ _ _ _).hom ≫
      (E.letter c ⊗ W) ◁ E.hb a Y' ≫ (α_ _ _ _).inv := by
  rw [show E.hb a ((E.letter c ⊗ W) ⊗ Y') = E.hb a (E.letter c ⊗ (W ⊗ Y')) from rfl, hb_cons, hb_cons, ih]
  simp only [Diag.associator_hom, Diag.associator_inv, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whisker_assoc, MonoidalCategory.tensor_whiskerLeft,
    MonoidalCategory.whiskerRight_tensor, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- **The half-braidings are compatible with the tensor product of words.** -/
theorem hb_tensor (a : σ) (Y Y' : E.Diag) :
    E.hb a (Y ⊗ Y') = (α_ _ _ _).inv ≫ E.hb a Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ E.hb a Y' ≫ (α_ _ _ _).inv := by
  obtain ⟨w⟩ := Y
  induction w generalizing Y' with
  | nil => exact E.hb_tensor_nil a Y'
  | cons c w ih => exact E.hb_tensor_cons a c ⟨w⟩ Y' (ih Y')

/-- **The half-braiding past one letter is the crossing of the two letters.** -/
theorem hb_letter (a b : σ) : E.hb a (E.letter b) = E.sym a b := by
  have h := E.hb_cons a b (𝟙_ _)
  rw [hb_nil, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerRight_id, Diag.associator_hom,
    Diag.associator_inv, Diag.rightUnitor_hom, Diag.rightUnitor_inv] at h
  simp only [Category.assoc, Category.comp_id, eqToHom_trans_assoc, eqToHom_trans] at h
  refine h.trans ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The half-braiding of a code with the unit is the composite of unitors. -/
theorem hb_unit (a : σ) : E.hb a (𝟙_ E.Diag) = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [hb_nil, Diag.rightUnitor_hom, Diag.leftUnitor_inv, eqToHom_trans]
  rfl

/-- **The half-braidings are unitary when the crossings of letters are unitary on both sides.** -/
theorem hb_unitary_of_sym
    (hs : ∀ c e : σ, (Diag.monoidalDagger E).adjoint (E.sym c e) ≫ E.sym c e = 𝟙 _ ∧
      E.sym c e ≫ (Diag.monoidalDagger E).adjoint (E.sym c e) = 𝟙 _) (b : σ) (Y : E.Diag) :
    (Diag.monoidalDagger E).adjoint (E.hb b Y) ≫ E.hb b Y = 𝟙 _ ∧
      E.hb b Y ≫ (Diag.monoidalDagger E).adjoint (E.hb b Y) = 𝟙 _ := by
  let d : SymPlGH.MonoidalDagger E.Diag := Diag.monoidalDagger E
  obtain ⟨w⟩ := Y
  induction w with
  | nil =>
    rw [show (⟨[]⟩ : E.Diag) = 𝟙_ _ from rfl, hb_nil, d.adjoint_id]
    exact ⟨Category.id_comp _, Category.id_comp _⟩
  | cons c w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    change d.adjoint (E.hb b (E.letter c ⊗ ⟨w⟩)) ≫ E.hb b (E.letter c ⊗ ⟨w⟩) = 𝟙 _ ∧
      E.hb b (E.letter c ⊗ ⟨w⟩) ≫ d.adjoint (E.hb b (E.letter c ⊗ ⟨w⟩)) = 𝟙 _
    have ea : ∀ X Y Z : E.Diag, d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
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

/-- **The crossing of two letters is inverse to the opposite crossing.** -/
theorem sym_inv (a c : σ) : E.sym a c ≫ E.sym c a = 𝟙 _ := by
  apply Subtype.ext
  change F.crossGen c a * F.crossGen a c = F.wordProj [a, c]
  rw [crossGen, crossGen, Matrix.submatrix_mul_equiv, F.cross_cross, wordProj_pair]

/-- **The crossings of two letters are unitary.** -/
theorem sym_unitary (a c : σ) : (Diag.monoidalDagger E).adjoint (E.sym a c) ≫ E.sym a c = 𝟙 _ := by
  apply Subtype.ext
  change F.crossGen a c * (F.crossGen a c)ᴴ = F.wordProj [c, a]
  rw [crossGen, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, F.cross_adjoint, wordProj_pair]

/-- The self-crossing of two codes is an isometry. -/
theorem sym_unitary' (a c : σ) : E.sym a c ≫ (Diag.monoidalDagger E).adjoint (E.sym a c) = 𝟙 _ := by
  apply Subtype.ext
  change (F.crossGen a c)ᴴ * F.crossGen a c = F.wordProj [a, c]
  rw [crossGen, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, F.cross_adjoint', wordProj_pair]

/-- The half-braiding of a code with every word is unitary. -/
theorem hb_unitary (b : σ) (Y : E.Diag) :
    (Diag.monoidalDagger E).adjoint (E.hb b Y) ≫ E.hb b Y = 𝟙 _ ∧
      E.hb b Y ≫ (Diag.monoidalDagger E).adjoint (E.hb b Y) = 𝟙 _ :=
  E.hb_unitary_of_sym (fun c e => ⟨E.sym_unitary c e, E.sym_unitary' c e⟩) b Y

/-! ### The crossing of a pair of letters past a letter -/

/-- The crossing of a two-letter word past a letter: the second letter crosses first. -/
def crossPair (a s t : σ) : (E.letter s ⊗ E.letter t) ⊗ E.letter a ⟶ E.letter a ⊗ (E.letter s ⊗ E.letter t) :=
  (E.letter s ◁ E.sym t a) ≫ (E.sym s a ▷ E.letter t)

/-- The half-braiding with a two-letter word is the composite of the self-crossings. -/
theorem hb_pair (a s t : σ) :
    E.hb a (E.letter s ⊗ E.letter t) = (E.sym a s ▷ E.letter t) ≫ (E.letter s ◁ E.sym a t) := by
  rw [hb_cons, hb_letter, show (α_ (E.letter a) (E.letter s) (E.letter t)).inv = 𝟙 _ from rfl,
    show (α_ (E.letter s) (E.letter a) (E.letter t)).hom = 𝟙 _ from rfl, Category.id_comp, Category.id_comp]

/-- The inverse pair crossing followed by the half-braiding is the identity. -/
theorem crossPair_hb (a s t : σ) : E.crossPair a s t ≫ E.hb a (E.letter s ⊗ E.letter t) = 𝟙 _ := by
  have h1 : E.sym s a ▷ E.letter t ≫ E.sym a s ▷ E.letter t = 𝟙 ((E.letter s ⊗ E.letter a) ⊗ E.letter t) := by
    rw [← MonoidalCategory.comp_whiskerRight, sym_inv]
    exact MonoidalCategory.id_whiskerRight _ _
  have h2 : E.letter s ◁ E.sym t a ≫ E.letter s ◁ E.sym a t = 𝟙 (E.letter s ⊗ (E.letter t ⊗ E.letter a)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, sym_inv]
    exact MonoidalCategory.whiskerLeft_id _ _
  rw [hb_pair, crossPair, Category.assoc, reassoc_of% h1]
  exact h2

/-- The half-braiding followed by the inverse pair crossing is the identity. -/
theorem hb_crossPair (a s t : σ) : E.hb a (E.letter s ⊗ E.letter t) ≫ E.crossPair a s t = 𝟙 _ := by
  have h1 : E.letter s ◁ E.sym a t ≫ E.letter s ◁ E.sym t a = 𝟙 (E.letter s ⊗ (E.letter a ⊗ E.letter t)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, sym_inv]
    exact MonoidalCategory.whiskerLeft_id _ _
  have h2 : E.sym a s ▷ E.letter t ≫ E.sym s a ▷ E.letter t = 𝟙 ((E.letter a ⊗ E.letter s) ⊗ E.letter t) := by
    rw [← MonoidalCategory.comp_whiskerRight, sym_inv]
    exact MonoidalCategory.id_whiskerRight _ _
  rw [hb_pair, crossPair, Category.assoc, reassoc_of% h1]
  exact h2

/-! ### The passage laws in the coordinates of the codes -/

/-! ### The product, the unit and the crossings as arrows -/

/-- The product of a code, as an arrow of the code diagrams. -/
def mul (t : σ) : E.letter t ⊗ E.letter t ⟶ E.letter t := Diag.ofDiagram (F.mulGen t) (IsDiag.mul t)

/-- The unit of a code, as an arrow of the code diagrams. -/
def unit (t : σ) : 𝟙_ E.Diag ⟶ E.letter t := Diag.ofDiagram (F.unitGen t) (IsDiag.unit t)

/-- The word projection of a letter is the code projection. -/
theorem wordProj_letter (a : σ) : F.wordProj (E.letter a).word = F.projGen a := F.wordProj_single a

/-- The matrix of the self-crossing of two codes is the cut self-crossing `T a c * (P ⊗ₖ P)`,
    reindexed by two-letter coordinates. -/
theorem sym_val (a c : σ) :
    (E.sym a c).1 = (F.T a c * ((F.code a).P ⊗ₖ (F.code c).P)).submatrix (wordTwo (fun u => (F.code u).H) c a)
      (wordTwo (fun u => (F.code u).H) a c) := rfl

/-- The matrix of the multiplication of `t` whiskered on the right by a letter is the reassociated
    Kronecker product of the multiplication with the code projection of the letter, reindexed by
    word coordinates. -/
theorem mul_whiskerRight_val (t a : σ) :
    (E.mul t ▷ E.letter a).1 = (((F.code t).m ⊗ₖ (F.code a).P).submatrix id (Equiv.prodAssoc _ _ _).symm).submatrix
      (wordTwo (fun u => (F.code u).H) t a) (wordThree (fun u => (F.code u).H) t t a) := by
  rw [Diag.whiskerRight_val, show (E.mul t).1 = F.mulGen t from rfl, mulGen_eq,
    E.wordProj_letter, projGen]
  exact wordKron_onetwo_one _ _

/-- The matrix of the multiplication of `t` whiskered on the left by a letter is the Kronecker
    product of the code projection of the letter with the multiplication, reindexed by word
    coordinates. -/
theorem whiskerLeft_mul_val (a t : σ) :
    (E.letter a ◁ E.mul t).1 = ((F.code a).P ⊗ₖ (F.code t).m).submatrix (wordTwo (fun u => (F.code u).H) a t)
      (wordThree (fun u => (F.code u).H) a t t) := by
  rw [Diag.whiskerLeft_val, show (E.mul t).1 = F.mulGen t from rfl, mulGen_eq,
    E.wordProj_letter, projGen]
  exact wordKron_one_onetwo _ _

/-- The matrix of the unit of `t` whiskered on the right by a letter is the Kronecker product of
    the unit with the code projection of the letter, reindexed by word coordinates. -/
theorem unit_whiskerRight_val (t a : σ) :
    (E.unit t ▷ E.letter a).1 = ((F.code t).η ⊗ₖ (F.code a).P).submatrix (wordTwo (fun u => (F.code u).H) t a)
      ((wordOne (fun u => (F.code u).H) a).trans (Equiv.punitProd _).symm) := by
  rw [Diag.whiskerRight_val, show (E.unit t).1 = F.unitGen t from rfl, unitGen_eq,
    E.wordProj_letter, projGen]
  exact wordKron_unit_one _ _

/-- The matrix of the unit of `t` whiskered on the left by a letter is the Kronecker product of the
    code projection of the letter with the unit, reindexed by word coordinates. -/
theorem whiskerLeft_unit_val (a t : σ) :
    (E.letter a ◁ E.unit t).1 = ((F.code a).P ⊗ₖ (F.code t).η).submatrix (wordTwo (fun u => (F.code u).H) a t)
      ((wordOne (fun u => (F.code u).H) a).trans (Equiv.prodPUnit _).symm) := by
  rw [Diag.whiskerLeft_val, show (E.unit t).1 = F.unitGen t from rfl, unitGen_eq,
    E.wordProj_letter, projGen]
  exact wordKron_one_unit _ _

/-- The matrix of a left-whiskered self-crossing is the Kronecker product of the code projection of
    `a` with the cut self-crossing of `s` and `t`, reindexed by three-letter coordinates. -/
theorem whiskerLeft_sym_val (a s t : σ) :
    (E.letter a ◁ E.sym s t).1 = ((F.code a).P ⊗ₖ (F.T s t * ((F.code s).P ⊗ₖ (F.code t).P))).submatrix
      (wordThree (fun u => (F.code u).H) a t s) (wordThree (fun u => (F.code u).H) a s t) := by
  rw [Diag.whiskerLeft_val, E.sym_val, E.wordProj_letter, projGen]
  exact wordKron_one_two _ _

/-- The matrix of a right-whiskered self-crossing is the reassociated Kronecker product of the cut
    self-crossing of `s` and `t` with the code projection of `a`, reindexed by three-letter
    coordinates. -/
theorem sym_whiskerRight_val (s t a : σ) :
    (E.sym s t ▷ E.letter a).1 = (((F.T s t * ((F.code s).P ⊗ₖ (F.code t).P)) ⊗ₖ (F.code a).P).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
        (wordThree (fun u => (F.code u).H) t s a) (wordThree (fun u => (F.code u).H) s t a) := by
  rw [Diag.whiskerRight_val, E.sym_val, E.wordProj_letter, projGen]
  exact wordKron_two_one _ _

/-- The matrix of the pair crossing is the successive cable passage of `T s a` and `T t a`, cut by
    the code projections and reindexed by three-letter coordinates. -/
theorem crossPair_val (a s t : σ) :
    (E.crossPair a s t).1 = ((successiveCablePassage (F.T s a) (F.T t a) *
      (((F.code s).P ⊗ₖ (F.code t).P) ⊗ₖ (F.code a).P)).submatrix id (Equiv.prodAssoc _ _ _).symm).submatrix
        (wordThree (fun u => (F.code u).H) a s t) (wordThree (fun u => (F.code u).H) s t a) := by
  rw [crossPair, Diag.comp_val, E.whiskerLeft_sym_val, E.sym_whiskerRight_val]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    (congrArg (fun M => Matrix.submatrix M (wordThree (fun u => (F.code u).H) a s t)
      (wordThree (fun u => (F.code u).H) s t a)) (F.cross_pair_h a s t))

/-- **The passage of a code is natural for the product of the passing code.** -/
theorem mul_crossPair (a t : σ) :
    (E.mul t ▷ E.letter a) ≫ E.sym t a = E.crossPair a t t ≫ (E.letter a ◁ E.mul t) := by
  apply Subtype.ext
  rw [Diag.comp_val, Diag.comp_val, E.sym_val, E.mul_whiskerRight_val, E.whiskerLeft_mul_val, E.crossPair_val]
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    ((congrArg (fun M => Matrix.submatrix M (wordTwo (fun u => (F.code u).H) a t)
      (wordThree (fun u => (F.code u).H) t t a)) ?_).trans (Matrix.submatrix_mul_equiv _ _ _ _ _).symm)
  rw [mul_submatrix_id, mul_submatrix_id, F.passMul]

/-- **The passage of a code is natural for the unit of the passing code.** -/
theorem unit_cross (a t : σ) : (E.unit t ▷ E.letter a) ≫ E.sym t a = E.letter a ◁ E.unit t := by
  apply Subtype.ext
  rw [Diag.comp_val, E.sym_val, E.unit_whiskerRight_val, E.whiskerLeft_unit_val]
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_
  rw [F.passUnit]
  rfl

/-- **The passage of a pair of codes is natural for their crossing** (the braid relation). -/
theorem crossPair_sym (a s t : σ) :
    E.crossPair a s t ≫ (E.letter a ◁ E.sym s t) = (E.sym s t ▷ E.letter a) ≫ E.crossPair a t s := by
  apply Subtype.ext
  rw [Diag.comp_val, Diag.comp_val, E.whiskerLeft_sym_val, E.sym_whiskerRight_val, E.crossPair_val,
    E.crossPair_val]
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    ((congrArg (fun M => Matrix.submatrix M (wordThree (fun u => (F.code u).H) a t s)
      (wordThree (fun u => (F.code u).H) s t a)) ?_).trans (Matrix.submatrix_mul_equiv _ _ _ _ _).symm)
  rw [mul_submatrix_id, F.pass_cross]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

/-! ### Naturality of the half-braidings -/

/-- The half-braiding is natural for the multiplications. -/
theorem hb_natural_mul (a t : σ) :
    E.letter a ◁ E.mul t ≫ E.hb a (E.letter t) = E.hb a (E.letter t ⊗ E.letter t) ≫ E.mul t ▷ E.letter a := by
  rw [hb_letter]
  symm
  calc E.hb a (E.letter t ⊗ E.letter t) ≫ E.mul t ▷ E.letter a
      = E.hb a (E.letter t ⊗ E.letter t) ≫ (E.mul t ▷ E.letter a ≫ E.sym t a) ≫ E.sym a t := by
        rw [Category.assoc, E.sym_inv, Category.comp_id]
    _ = E.letter a ◁ E.mul t ≫ E.sym a t := by
        rw [E.mul_crossPair, Category.assoc, reassoc_of% (E.hb_crossPair a t t)]

/-- The half-braiding is natural for the units. -/
theorem hb_natural_unit (a t : σ) :
    E.letter a ◁ E.unit t ≫ E.hb a (E.letter t) = E.hb a (𝟙_ _) ≫ E.unit t ▷ E.letter a := by
  rw [hb_letter, hb_nil, Category.id_comp, ← E.unit_cross, Category.assoc, E.sym_inv, Category.comp_id]

/-- The half-braiding is natural for the self-crossings. -/
theorem hb_natural_sym (a s t : σ) :
    E.letter a ◁ E.sym s t ≫ E.hb a (E.letter t ⊗ E.letter s) =
      E.hb a (E.letter s ⊗ E.letter t) ≫ E.sym s t ▷ E.letter a := by
  symm
  calc E.hb a (E.letter s ⊗ E.letter t) ≫ E.sym s t ▷ E.letter a
      = E.hb a (E.letter s ⊗ E.letter t) ≫ (E.sym s t ▷ E.letter a ≫ E.crossPair a t s) ≫
          E.hb a (E.letter t ⊗ E.letter s) := by
        rw [Category.assoc, E.crossPair_hb, Category.comp_id]
    _ = E.letter a ◁ E.sym s t ≫ E.hb a (E.letter t ⊗ E.letter s) := by
        rw [← E.crossPair_sym, Category.assoc, reassoc_of% (E.hb_crossPair a s t)]

/-- The half-braiding is natural for all code diagrams. -/
theorem hb_natural_diagram (a : σ) {w w' : List σ} {g : Matrix (F.word w') (F.word w) ℂ} (hg : E.IsDiag g) :
    E.letter a ◁ (Diag.ofDiagram g hg : (⟨w⟩ : E.Diag) ⟶ ⟨w'⟩) ≫ E.hb a ⟨w'⟩ =
      E.hb a ⟨w⟩ ≫ (Diag.ofDiagram g hg : (⟨w⟩ : E.Diag) ⟶ ⟨w'⟩) ▷ E.letter a := by
  induction hg with
  | mul s => exact E.hb_natural_mul a s
  | unit s => exact E.hb_natural_unit a s
  | proj s =>
    rw [show (Diag.ofDiagram (F.projGen s) (IsDiag.proj s) : (⟨[s]⟩ : E.Diag) ⟶ ⟨[s]⟩) = 𝟙 _ from
      Subtype.ext (F.wordProj_single s).symm, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Category.comp_id]
  | cross s t => exact E.hb_natural_sym a s t
  | gen g =>
    apply Subtype.ext
    change F.crossWord a (E.tgt g) *
        (id (wordKron (F.wordProj [a]) (E.mat g)) : Matrix (F.word (a :: E.tgt g)) (F.word (a :: E.src g)) ℂ) =
      wordKron (E.mat g) (F.wordProj [a]) * F.crossWord a (E.src g)
    rw [F.wordProj_single]
    exact E.natural a g
  | empty =>
    rw [show (Diag.ofDiagram (1 : Matrix (F.word []) (F.word []) ℂ) IsDiag.empty : (⟨[]⟩ : E.Diag) ⟶ ⟨[]⟩) =
      𝟙 _ from rfl, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Category.comp_id]
  | @zero w w' =>
    rw [show (Diag.ofDiagram (0 : Matrix (F.word w') (F.word w) ℂ) IsDiag.zero : (⟨w⟩ : E.Diag) ⟶ ⟨w'⟩) = 0
      from rfl, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero]
  | @comp u v w f g hf hg ihf ihg =>
    change E.letter a ◁ (Diag.ofDiagram f hf ≫ Diag.ofDiagram g hg) ≫ E.hb a ⟨w⟩ =
      E.hb a ⟨u⟩ ≫ (Diag.ofDiagram f hf ≫ Diag.ofDiagram g hg) ▷ E.letter a
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihg, ← Category.assoc, ihf, Category.assoc,
      MonoidalCategory.comp_whiskerRight]
  | @kron v w v' w' f g hf hg ihf ihg =>
    change E.letter a ◁ (Diag.ofDiagram f hf ⊗ₘ Diag.ofDiagram g hg) ≫ E.hb a ((⟨v⟩ : E.Diag) ⊗ ⟨v'⟩) =
      E.hb a ((⟨w⟩ : E.Diag) ⊗ ⟨w'⟩) ≫ (Diag.ofDiagram f hf ⊗ₘ Diag.ofDiagram g hg) ▷ E.letter a
    rw [hb_tensor, hb_tensor]
    exact Decision.Spaces.Fibres.slide_tensor _ _ _ _ _ _ ihf ihg
  | @adjoint w w' f hf ih =>
    let d := Diag.monoidalDagger E
    have e := congrArg d.adjoint ih
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at e
    change E.letter a ◁ d.adjoint (Diag.ofDiagram f hf) ≫ E.hb a ⟨w⟩ =
      E.hb a ⟨w'⟩ ≫ d.adjoint (Diag.ofDiagram f hf) ▷ E.letter a
    calc E.letter a ◁ d.adjoint (Diag.ofDiagram f hf) ≫ E.hb a ⟨w⟩
        = E.hb a ⟨w'⟩ ≫ (d.adjoint (E.hb a ⟨w'⟩) ≫ E.letter a ◁ d.adjoint (Diag.ofDiagram f hf)) ≫
            E.hb a ⟨w⟩ := by
          rw [← Category.assoc, ← Category.assoc, (E.hb_unitary a ⟨w'⟩).2, Category.id_comp]
      _ = E.hb a ⟨w'⟩ ≫ d.adjoint (Diag.ofDiagram f hf) ▷ E.letter a := by
          rw [e, Category.assoc, (E.hb_unitary a ⟨w⟩).1, Category.comp_id]
  | @add w w' f g hf hg ihf ihg =>
    change E.letter a ◁ (Diag.ofDiagram f hf + Diag.ofDiagram g hg) ≫ E.hb a ⟨w'⟩ =
      E.hb a ⟨w⟩ ≫ (Diag.ofDiagram f hf + Diag.ofDiagram g hg) ▷ E.letter a
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, ihf, ihg, MonoidalPreadditive.add_whiskerRight,
      Preadditive.comp_add]
  | @smul w w' c f hf ih =>
    change E.letter a ◁ (c • Diag.ofDiagram f hf) ≫ E.hb a ⟨w'⟩ =
      E.hb a ⟨w⟩ ≫ (c • Diag.ofDiagram f hf) ▷ E.letter a
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, ih, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

/-- **The half-braidings are natural for every code diagram.** -/
theorem hb_natural (a : σ) {Y Y' : E.Diag} (f : Y ⟶ Y') :
    E.letter a ◁ f ≫ E.hb a Y' = E.hb a Y ≫ f ▷ E.letter a :=
  E.hb_natural_diagram a f.2

/-- **The letters of the code diagrams are central symmetric letters** (Lemma 43.6). -/
def centralLetters : Decision.Spaces.Sharp.CentralLetters (fun a : σ => E.letter a) (Diag.monoidalDagger E) where
  hb := E.hb
  natural := E.hb_natural
  tensor := E.hb_tensor
  unit := E.hb_unit
  unitary a Y := (E.hb_unitary a Y).1
  unitary' a Y := (E.hb_unitary a Y).2
  symm a b := by rw [hb_letter, hb_letter]; exact E.sym_inv a b




/-! ### The unit laws and the Frobenius law in the coordinates of the codes -/

/-! ### The unit laws and the Frobenius law in the code diagrams -/

/-- The matrix of the multiplication diagram of sort `s` is the code multiplication, reindexed by
    one- and two-letter coordinates. -/
theorem mul_val (s : σ) :
    (E.mul s).1 = (F.code s).m.submatrix (wordOne (fun u => (F.code u).H) s) (wordTwo (fun u => (F.code u).H) s s) :=
  F.mulGen_eq s

/-- The matrix of a left-whiskered adjoint multiplication is the Kronecker product of the code
    projection with the adjoint multiplication, reindexed by word coordinates. -/
theorem whiskerLeft_adjMul_val (s : σ) :
    (E.letter s ◁ (Diag.monoidalDagger E).adjoint (E.mul s)).1 =
      ((F.code s).P ⊗ₖ (F.code s).mᴴ).submatrix (wordThree (fun u => (F.code u).H) s s s)
        (wordTwo (fun u => (F.code u).H) s s) := by
  rw [Diag.whiskerLeft_val, Diag.monoidalDagger_adjoint_val, E.mul_val, Matrix.conjTranspose_submatrix,
    E.wordProj_letter]
  exact wordKron_one_twoone _ _

/-- The word projection of `unit ⊗ s` is the projection generator. -/
theorem wordProj_unit_letter (s : σ) : F.wordProj (𝟙_ E.Diag ⊗ E.letter s).word = F.projGen s :=
  F.wordProj_single s

/-- The word projection of `s ⊗ unit` is the projection generator. -/
theorem wordProj_letter_unit (s : σ) : F.wordProj (E.letter s ⊗ 𝟙_ E.Diag).word = F.projGen s :=
  F.wordProj_single s

/-- **The left unit law** of a code in the code diagrams. -/
theorem unit_mul (s : σ) : (E.unit s ▷ E.letter s) ≫ E.mul s = 𝟙 _ := by
  apply Subtype.ext
  rw [Diag.comp_val, Diag.id_val, E.unit_whiskerRight_val, E.mul_val, E.wordProj_unit_letter]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).trans (congrArg (fun M => Matrix.submatrix M
    (wordOne (fun u => (F.code u).H) s) (wordOne (fun u => (F.code u).H) s)) (F.unitL_H s))

/-- **The right unit law** of a code in the code diagrams. -/
theorem mul_unit (s : σ) : (E.letter s ◁ E.unit s) ≫ E.mul s = 𝟙 _ := by
  apply Subtype.ext
  rw [Diag.comp_val, Diag.id_val, E.whiskerLeft_unit_val, E.mul_val, E.wordProj_letter_unit]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).trans (congrArg (fun M => Matrix.submatrix M
    (wordOne (fun u => (F.code u).H) s) (wordOne (fun u => (F.code u).H) s)) (F.unitR_H s))

/-- **The Frobenius law** of a code in the code diagrams. -/
theorem frob (s : σ) :
    (E.letter s ◁ (Diag.monoidalDagger E).adjoint (E.mul s)) ≫ (α_ _ _ _).inv ≫ (E.mul s ▷ E.letter s) =
      E.mul s ≫ (Diag.monoidalDagger E).adjoint (E.mul s) := by
  rw [show (α_ (E.letter s) (E.letter s) (E.letter s)).inv = 𝟙 _ from rfl, Category.id_comp]
  apply Subtype.ext
  rw [Diag.comp_val, Diag.comp_val, E.whiskerLeft_adjMul_val, E.mul_whiskerRight_val, Diag.monoidalDagger_adjoint_val,
    E.mul_val, Matrix.conjTranspose_submatrix]
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    ((congrArg (fun M => Matrix.submatrix M (wordTwo (fun u => (F.code u).H) s s)
      (wordTwo (fun u => (F.code u).H) s s)) (F.frob_H s)).trans (Matrix.submatrix_mul_equiv _ _ _ _ _).symm)

/-! ### The cups and caps of the codes -/

/-- **The cup of a code**: `Δ η = μ^* η`. -/
def coev (a : σ) : 𝟙_ E.Diag ⟶ E.letter a ⊗ E.letter a := E.unit a ≫ (Diag.monoidalDagger E).adjoint (E.mul a)

/-- **The cap of a code**: `ε μ = η^* μ`. -/
def ev (a : σ) : E.letter a ⊗ E.letter a ⟶ 𝟙_ E.Diag := E.mul a ≫ (Diag.monoidalDagger E).adjoint (E.unit a)

/-- The adjoint of the coevaluation is the evaluation. -/
theorem adjoint_coev (a : σ) : (Diag.monoidalDagger E).adjoint (E.coev a) = E.ev a := by
  rw [coev, ev, (Diag.monoidalDagger E).adjoint_comp, (Diag.monoidalDagger E).adjoint_adjoint]

/-- **The first snake equation** of a code: the unit laws and the Frobenius law (`frobeniusCup_zig`). -/
theorem zig (a : σ) :
    E.letter a ◁ E.coev a ≫ (α_ _ _ _).inv ≫ E.ev a ▷ E.letter a = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [← E.adjoint_coev]
  exact frobeniusCup_zig (Diag.monoidalDagger E) (E.mul a) (E.unit a) ((Category.id_comp _).trans (E.unit_mul a))
    ((Category.id_comp _).trans (E.mul_unit a)) (E.frob a)

/-- **The second snake equation** of a code (`frobeniusCup_zag`). -/
theorem zag (a : σ) :
    E.coev a ▷ E.letter a ≫ (α_ _ _ _).hom ≫ E.letter a ◁ E.ev a = (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [← E.adjoint_coev]
  exact frobeniusCup_zag (Diag.monoidalDagger E) (E.mul a) (E.unit a) ((Category.id_comp _).trans (E.unit_mul a))
    ((Category.id_comp _).trans (E.mul_unit a)) (E.frob a)

/-- **A unit vanishes only on a zero code.** -/
theorem unit_eq_zero (b : σ) (h : E.unit b = 0) : 𝟙 (E.letter b) = 0 := by
  have e := E.unit_mul b
  rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at e
  exact e.symm

/-! ### The pair criterion and the super fibre -/

/-- The realization of the tree of a list of sorts is the word of that list. -/
theorem real_treeOf : ∀ l : List σ, real (fun a : σ => E.letter a) (treeOf l) = (⟨l⟩ : E.Diag)
  | [] => rfl
  | a :: l => by
    change E.letter a ⊗ real (fun a : σ => E.letter a) (treeOf l) = _
    rw [real_treeOf l]
    rfl

/-- **The words in the codes realize the lists of letters.** -/
def listRealization : ListRealization (fun a : σ => E.letter a) where
  obj l := ⟨l⟩
  real_treeOf := E.real_treeOf
  obj_append _ _ := rfl
  assoc X Y W := ⟨_, Diag.associator_hom X Y W⟩
  leftUnitor X := ⟨_, Diag.leftUnitor_hom X⟩
  exhaustive Y := ⟨Y.word, rfl⟩

/-- **The codes are self-dual through their algebras.** -/
def centralDuals : CentralDuals E.centralLetters where
  conj a := a
  coev := E.coev
  ev := E.ev
  coev_central a :=
    E.listRealization.isCentral_all E.centralLetters (U := .empty) (W := .tensor (.letter a) (.letter a)) (E.coev a)
  ev_central a :=
    E.listRealization.isCentral_all E.centralLetters (U := .tensor (.letter a) (.letter a)) (W := .empty) (E.ev a)
  zig := E.zig
  zag := E.zag

/-- **The data of the pair criterion on the codes** (Lemma 43.6): the central letters, their duals, the
trace functionals, the finite dimension and the scalar closed diagrams. -/
def pairSetup : PairSetup (Diag.monoidalDagger E) (fun a : σ => E.letter a) where
  Z := E.centralLetters
  Q := E.centralDuals
  rows := Diag.rowState E
  fin := Diag.finiteDimensional
  ne := Diag.id_unit_ne_zero
  hcu f _ := ⟨Diag.closedValue f, Diag.eq_closedValue_smul f⟩

/-- **The unitary super fibre of the code diagrams with its parity** (for Theorem 15.11): a faithful
unitary symmetric functor of the ranges of central words in the codes into super Hilbert spaces, with ordinary
positive bends, whose parity is the identity on every range with cups exchanged by the symmetry. -/
theorem exists_parityFibre :
    ∃ ω : UnitarySuperFibre (CentralRanges E.centralLetters)
        (DaggerKaroubi.monoidalDagger (centralDagger E.centralLetters)),
      ∀ (X : CentralRanges E.centralLetters)
        (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger E.centralLetters)) X),
          P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1 :=
  E.pairSetup.exists_unitarySuperFibre_of_units_parity E.unit
    (fun b => E.listRealization.isCentral_all E.centralLetters (U := .empty) (W := .letter b) (E.unit b))
    E.unit_eq_zero


end FrobCodeFamily.CentralMaps

end SymPlGH.Evaluation.Odd.Codes
