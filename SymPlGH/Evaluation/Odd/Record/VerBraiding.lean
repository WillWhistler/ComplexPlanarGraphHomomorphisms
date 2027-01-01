module

public import SymPlGH.Evaluation.Odd.Record.VerMonoidal
public import SymPlGH.Decision.Spaces.Sharp.WordCat
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The half-braidings of the letters of the verification category

Lemma 15.16 (with the symmetry by cabling, the neutral objects form a symmetric verification
category; the passages of the letter algebras satisfy the projection rule), Lemma 43.6 (central
symmetric letters and their words).

For a piece `a`, the half-braiding of the letter `[a]` past a word `Y` is the reading of the cabled
symmetry `hd a Y : a Y → Y a`, the symmetry `symm a c` of `H_a` with each letter `c` of `Y` in turn
(`VWord.hb`). It is compatible with the tensor product of words and with the unit, and it is unitary when
the letter symmetries are unitary on both sides (`VWord.hb_unitary_of_sym`). Under the laws of the symmetry
by cabling (`CrossingLaws`: the half-braidings are natural for all maps of the category, and the letter
symmetries are unitary and involutive) the letters are central symmetric letters (`VWord.centralLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The cabled symmetry of a letter algebra past a word of letter algebras**, as a diagram. -/
def VDiag.hd {L : ExactFieldPresentation} {R : RecordDatum L} {G : VGens R} (a : Fin G.pieces) :
    ∀ w : List (Fin G.pieces), VDiag G (a :: w) (w ++ [a])
  | [] => .id [a]
  | c :: w => .comp (VDiag.tensor (U := [c]) (V := [c]) (U' := a :: w) (V' := w ++ [a]) (.id [c]) (VDiag.hd a w))
      (VDiag.tensor (U := [a, c]) (V := [c, a]) (U' := w) (V' := w) (.symm a c) (.id w))

namespace VWord

variable {D : VComponent laws}

/-- The letter `[a]`. -/
abbrev letter (a : Fin D.G.pieces) : VWord laws D := ⟨[a]⟩

/-- The symmetry of two letters. -/
def sym (a c : Fin D.G.pieces) : letter a ⊗ letter c ⟶ letter c ⊗ letter a := ofDiag (.symm a c)

/-- **The half-braiding of the letter `[a]` past a word**: the cabled symmetry. -/
def hb (a : Fin D.G.pieces) (Y : VWord laws D) : letter a ⊗ Y ⟶ Y ⊗ letter a := ofDiag (VDiag.hd a Y.word)

/-- The half braiding of a piece past the empty word is the identity. -/
theorem hb_nil (a : Fin D.G.pieces) : hb a (𝟙_ (VWord laws D)) = 𝟙 _ := rfl

/-- The half braiding past `c :: Z` is the symmetry followed by the half braiding past `Z`. -/
theorem hb_cons (a c : Fin D.G.pieces) (Z : VWord laws D) :
    hb a (letter c ⊗ Z) =
      (α_ (letter a) (letter c) Z).inv ≫ (sym a c ▷ Z) ≫ (α_ (letter c) (letter a) Z).hom ≫ (letter c ◁ hb a Z) := by
  rw [show (α_ (letter a) (letter c) Z).inv = 𝟙 _ from rfl, show (α_ (letter c) (letter a) Z).hom = 𝟙 _ from rfl,
    Category.id_comp, Category.id_comp]
  apply hom_ext
  show D.rd (VDiag.hd a (c :: Z.word)) = _
  rw [VDiag.hd, VComponent.rd_comp, VComponent.rd_tensor, VComponent.rd_tensor]
  rfl

/-- The half braiding past a word with the unit on the left reduces to the half braiding past the
word. -/
theorem hb_unit_left (a : Fin D.G.pieces) (Y : VWord laws D) :
    hb a (𝟙_ _ ⊗ Y) = (letter a ◁ (λ_ Y).hom) ≫ hb a Y ≫ ((λ_ Y).inv ▷ letter a) := by
  rw [show (λ_ Y).hom = 𝟙 _ from rfl, show (λ_ Y).inv = 𝟙 _ from rfl, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  rfl

/-- The inverse associator is the transport along the associativity of words. -/
theorem associator_inv' (X Y Z : VWord laws D) :
    (α_ X Y Z).inv = eqToHom (congrArg VWord.mk (List.append_assoc X.word Y.word Z.word)).symm := rfl

/-- The inverse left unitor is the transport along the empty prefix. -/
theorem leftUnitor_inv' (X : VWord laws D) :
    (λ_ X).inv = eqToHom (rfl : (⟨[] ++ X.word⟩ : VWord laws D) = X).symm := rfl

/-- The inverse right unitor is the transport along the empty suffix. -/
theorem rightUnitor_inv' (X : VWord laws D) :
    (ρ_ X).inv = eqToHom (congrArg VWord.mk (List.append_nil X.word)).symm := rfl

/-- The half braiding past `𝟙 ⊗ Y'` is the half braiding past `𝟙` beside `Y'` followed by the half
    braiding past `Y'`, with associators. -/
theorem hb_tensor_nil (a : Fin D.G.pieces) (Y' : VWord laws D) :
    hb a (𝟙_ _ ⊗ Y') = (α_ _ _ _).inv ≫ hb a (𝟙_ _) ▷ Y' ≫ (α_ _ _ _).hom ≫ (𝟙_ _) ◁ hb a Y' ≫ (α_ _ _ _).inv := by
  rw [hb_unit_left, hb_nil]
  simp only [associator_hom', leftUnitor_hom', associator_inv', leftUnitor_inv',
    MonoidalCategory.id_whiskerLeft, MonoidalCategory.id_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- The half braiding past a tensor product of words, by induction on the first word. -/
theorem hb_tensor_cons (a c : Fin D.G.pieces) (W Y' : VWord laws D)
    (ih : hb a (W ⊗ Y') = (α_ _ _ _).inv ≫ hb a W ▷ Y' ≫ (α_ _ _ _).hom ≫ W ◁ hb a Y' ≫ (α_ _ _ _).inv) :
    hb a ((letter c ⊗ W) ⊗ Y') = (α_ _ _ _).inv ≫ hb a (letter c ⊗ W) ▷ Y' ≫ (α_ _ _ _).hom ≫
      (letter c ⊗ W) ◁ hb a Y' ≫ (α_ _ _ _).inv := by
  rw [show hb a ((letter c ⊗ W) ⊗ Y') = hb a (letter c ⊗ (W ⊗ Y')) from rfl, hb_cons, hb_cons, ih]
  simp only [associator_hom', associator_inv', MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whisker_assoc, MonoidalCategory.tensor_whiskerLeft,
    MonoidalCategory.whiskerRight_tensor, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- **The half-braidings are compatible with the tensor product of words.** -/
theorem hb_tensor (a : Fin D.G.pieces) (Y Y' : VWord laws D) :
    hb a (Y ⊗ Y') = (α_ _ _ _).inv ≫ hb a Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ hb a Y' ≫ (α_ _ _ _).inv := by
  obtain ⟨w⟩ := Y
  induction w generalizing Y' with
  | nil => exact hb_tensor_nil a Y'
  | cons c w ih => exact hb_tensor_cons a c ⟨w⟩ Y' (ih Y')

/-- **The half-braiding past one letter is the letter symmetry.** -/
theorem hb_letter (a b : Fin D.G.pieces) : hb a (letter b) = sym a b := by
  have h := hb_cons a b (𝟙_ _)
  rw [hb_nil, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerRight_id, associator_hom', associator_inv',
    rightUnitor_hom', rightUnitor_inv'] at h
  simp only [Category.assoc, Category.comp_id, eqToHom_trans_assoc, eqToHom_trans] at h
  refine h.trans ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The half braiding past the unit is the composite of the unitors. -/
theorem hb_unit (a : Fin D.G.pieces) : hb a (𝟙_ (VWord laws D)) = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [hb_nil, rightUnitor_hom', leftUnitor_inv', eqToHom_trans]
  rfl

/-- **The half-braidings are unitary when the letter symmetries are unitary on both sides.** -/
theorem hb_unitary_of_sym
    (hs : ∀ c e : Fin D.G.pieces, monoidalDagger.adjoint (sym c e) ≫ sym c e = 𝟙 _ ∧
      sym c e ≫ monoidalDagger.adjoint (sym c e) = 𝟙 _) (b : Fin D.G.pieces) (Y : VWord laws D) :
    monoidalDagger.adjoint (hb b Y) ≫ hb b Y = 𝟙 _ ∧ hb b Y ≫ monoidalDagger.adjoint (hb b Y) = 𝟙 _ := by
  let d : SymPlGH.MonoidalDagger (VWord laws D) := monoidalDagger
  obtain ⟨w⟩ := Y
  induction w with
  | nil =>
    rw [show (⟨[]⟩ : VWord laws D) = 𝟙_ _ from rfl, hb_nil, d.adjoint_id]
    exact ⟨Category.id_comp _, Category.id_comp _⟩
  | cons c w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    change d.adjoint (hb b (letter c ⊗ ⟨w⟩)) ≫ hb b (letter c ⊗ ⟨w⟩) = 𝟙 _ ∧
      hb b (letter c ⊗ ⟨w⟩) ≫ d.adjoint (hb b (letter c ⊗ ⟨w⟩)) = 𝟙 _
    have ea : ∀ X Y Z : VWord laws D, d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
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

/-- **The laws of the symmetry by cabling** (Section 15): the half-braidings of the letters are natural for
all maps of the verification category (the projection rule), and the letter symmetries are involutive and
unitary. -/
structure CrossingLaws (D : VComponent laws) : Prop where
  natural : ∀ (a : Fin D.G.pieces) {Y Y' : VWord laws D} (f : Y ⟶ Y'),
    letter a ◁ f ≫ hb a Y' = hb a Y ≫ f ▷ letter a
  sym_inv : ∀ a c : Fin D.G.pieces, sym a c ≫ sym c a = 𝟙 _
  sym_unitary : ∀ a c : Fin D.G.pieces, monoidalDagger.adjoint (sym a c) ≫ sym a c = 𝟙 _

variable (H : CrossingLaws D)
include H

/-- The symmetry of two pieces is an isometry: followed by its adjoint it is the identity. -/
theorem sym_unitary' (a c : Fin D.G.pieces) : sym a c ≫ monoidalDagger.adjoint (sym a c) = 𝟙 _ := by
  have h1 := H.sym_unitary a c
  have h2 := H.sym_inv c a
  calc sym a c ≫ monoidalDagger.adjoint (sym a c)
      = sym a c ≫ monoidalDagger.adjoint (sym a c) ≫ (sym a c ≫ sym c a) := by rw [H.sym_inv, Category.comp_id]
    _ = sym a c ≫ (monoidalDagger.adjoint (sym a c) ≫ sym a c) ≫ sym c a := by simp only [Category.assoc]
    _ = 𝟙 _ := by rw [h1, Category.id_comp, H.sym_inv]

/-- The half braiding of a piece past every word is unitary. -/
theorem hb_unitary (a : Fin D.G.pieces) (Y : VWord laws D) :
    monoidalDagger.adjoint (hb a Y) ≫ hb a Y = 𝟙 _ ∧ hb a Y ≫ monoidalDagger.adjoint (hb a Y) = 𝟙 _ :=
  hb_unitary_of_sym (fun c e => ⟨H.sym_unitary c e, sym_unitary' H c e⟩) a Y

/-- **The letters of the verification category are central symmetric letters** (Lemmas 15.16 and 43.6). -/
def centralLetters : Decision.Spaces.Sharp.CentralLetters (fun a : Fin D.G.pieces => letter a)
    (monoidalDagger (D := D)) where
  hb := hb
  natural := H.natural
  tensor := hb_tensor
  unit := hb_unit
  unitary a Y := (hb_unitary H a Y).1
  unitary' a Y := (hb_unitary H a Y).2
  symm a b := by rw [hb_letter, hb_letter]; exact H.sym_inv a b

end VWord

end SymPlGH.Evaluation.Odd.Record
