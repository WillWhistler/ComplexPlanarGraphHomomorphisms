module

public import SymPlGH.Paper.Section15StepsSymmetryCalculusCat
public import SymPlGH.Decision.Spaces.Sharp.WordCat
public import SymPlGH.Decision.Spaces.Fibres.SwapSymmetry

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.44(iii): the passages of the calculus

In the calculus of the objects of grade zero cut by `e` (`Obj`), let every two letters `a`, `b` have a passage
`c_{a,b} : a b → b a`, a map of the calculus, whose inverse is the opposite passage `c_{b,a}` and whose adjoint is
the opposite passage (`LetterPassages`). The passage of a letter `a` through a word is the product of the passages of
`a` through the letters of the word, one after the other (`LetterPassages.letterCable`, `LetterPassages.hb`); it is
compatible with the juxtaposition of words and with the empty word (`hb_tensor`, `hb_unit`), unitary (`hb_unitary`), and on one letter it
is the passage of the two letters (`hb_letter`). If every generating map of the calculus commutes with these passages
(`LetterPassages.NaturalGen`), then every map of the calculus does (`hb_natural`), by induction on the maps: the
composites and the balanced tensors by functoriality, the adjoints because the passages are unitary. So the letters
are central symmetric letters of the calculus (`LetterPassages.centralLetters`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps.NumberedCalculus

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

variable {Cc : NCalc}

namespace Obj

theorem associator_inv (X Y Z : Obj Cc) :
    (α_ X Y Z).inv = eqToHom (Obj.ext (List.append_assoc X.word Y.word Z.word)).symm := rfl

theorem leftUnitor_inv (X : Obj Cc) : (λ_ X).inv = eqToHom (Obj.ext (List.nil_append X.word)).symm := rfl

theorem rightUnitor_inv (X : Obj Cc) : (ρ_ X).inv = eqToHom (Obj.ext (List.append_nil X.word)).symm := rfl

/-- The one-letter word of a letter. -/
abbrev letterWord (a : Cc.D.ι) : Obj Cc := ⟨[a]⟩

end Obj

open Obj

variable (Cc) in
/-- **The passages of two letters** of the calculus: maps of the calculus `c_{a,b} : a b → b a` whose inverse and
whose adjoint are the opposite passages. -/
structure LetterPassages where
  cross : ∀ a b : Cc.D.ι, Matrix (wordSpace Cc.D [b, a]) (wordSpace Cc.D [a, b]) ℂ
  isMor : ∀ a b, IsMor Cc (cross a b)
  inv : ∀ a b, cross b a * cross a b = idw Cc.D [a, b]
  adj : ∀ a b, (cross a b)ᴴ = cross b a

namespace LetterPassages

variable (K : LetterPassages Cc)

/-- **The passage of a letter through a word**: the passages of the letter through the letters of the word, one after
the other. -/
def letterCable (a : Cc.D.ι) : (W : List Cc.D.ι) → Matrix (wordSpace Cc.D (W ++ [a])) (wordSpace Cc.D ([a] ++ W)) ℂ
  | [] => idw Cc.D [a]
  | b :: W => @HMul.hMul (Matrix (wordSpace Cc.D ([b] ++ (W ++ [a]))) (wordSpace Cc.D ([b] ++ ([a] ++ W))) ℂ)
      (Matrix (wordSpace Cc.D ([b] ++ ([a] ++ W))) (wordSpace Cc.D ([a, b] ++ W)) ℂ)
      (Matrix (wordSpace Cc.D ([b] ++ (W ++ [a]))) (wordSpace Cc.D ([a, b] ++ W)) ℂ) _
      (bTens Cc.D (U := [b]) (V := [b]) (U' := [a] ++ W) (V' := W ++ [a]) (idw Cc.D [b]) (letterCable a W))
      (bTens Cc.D (U := [a, b]) (V := [b, a]) (U' := W) (V' := W) (K.cross a b) (idw Cc.D W))

theorem isMor_letterCable (a : Cc.D.ι) : ∀ W : List Cc.D.ι, IsMor Cc (K.letterCable a W)
  | [] => IsMor.idw [a]
  | b :: W => IsMor.comp (IsMor.bTens (K.isMor a b) (IsMor.idw W)) (IsMor.bTens (IsMor.idw [b]) (isMor_letterCable a W))

/-- The passage of two letters, as a map of the calculus. -/
def sym (a b : Cc.D.ι) : letterWord a ⊗ letterWord b ⟶ letterWord b ⊗ letterWord a := ⟨K.cross a b, K.isMor a b⟩

/-- **The half-braiding of a letter past a word**: the cabled passage. -/
def hb (a : Cc.D.ι) (Y : Obj Cc) : letterWord a ⊗ Y ⟶ Y ⊗ letterWord a :=
  ⟨K.letterCable a Y.word, K.isMor_letterCable a Y.word⟩

@[simp] theorem hb_val (a : Cc.D.ι) (Y : Obj Cc) : (K.hb a Y).1 = K.letterCable a Y.word := rfl

theorem hb_nil (a : Cc.D.ι) : K.hb a (𝟙_ (Obj Cc)) = 𝟙 _ := rfl

theorem hb_cons (a c : Cc.D.ι) (Z : Obj Cc) :
    K.hb a (letterWord c ⊗ Z) = (α_ (letterWord a) (letterWord c) Z).inv ≫ (K.sym a c ▷ Z) ≫
      (α_ (letterWord c) (letterWord a) Z).hom ≫ (letterWord c ◁ K.hb a Z) := by
  rw [show (α_ (letterWord a) (letterWord c) Z).inv = 𝟙 _ from rfl,
    show (α_ (letterWord c) (letterWord a) Z).hom = 𝟙 _ from rfl, Category.id_comp, Category.id_comp]
  rfl

theorem hb_unit_left (a : Cc.D.ι) (Y : Obj Cc) :
    K.hb a (𝟙_ _ ⊗ Y) = (letterWord a ◁ (λ_ Y).hom) ≫ K.hb a Y ≫ ((λ_ Y).inv ▷ letterWord a) := by
  rw [show (λ_ Y).hom = 𝟙 _ from rfl, show (λ_ Y).inv = 𝟙 _ from rfl, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  rfl

theorem hb_tensor_nil (a : Cc.D.ι) (Y' : Obj Cc) :
    K.hb a (𝟙_ _ ⊗ Y') =
      (α_ _ _ _).inv ≫ K.hb a (𝟙_ _) ▷ Y' ≫ (α_ _ _ _).hom ≫ (𝟙_ _) ◁ K.hb a Y' ≫ (α_ _ _ _).inv := by
  rw [hb_unit_left, hb_nil]
  simp only [associator_hom, leftUnitor_hom, associator_inv, leftUnitor_inv,
    MonoidalCategory.id_whiskerLeft, MonoidalCategory.id_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

theorem hb_tensor_cons (a c : Cc.D.ι) (W Y' : Obj Cc)
    (ih : K.hb a (W ⊗ Y') = (α_ _ _ _).inv ≫ K.hb a W ▷ Y' ≫ (α_ _ _ _).hom ≫ W ◁ K.hb a Y' ≫ (α_ _ _ _).inv) :
    K.hb a ((letterWord c ⊗ W) ⊗ Y') = (α_ _ _ _).inv ≫ K.hb a (letterWord c ⊗ W) ▷ Y' ≫ (α_ _ _ _).hom ≫
      (letterWord c ⊗ W) ◁ K.hb a Y' ≫ (α_ _ _ _).inv := by
  rw [show K.hb a ((letterWord c ⊗ W) ⊗ Y') = K.hb a (letterWord c ⊗ (W ⊗ Y')) from rfl, hb_cons, hb_cons, ih]
  simp only [associator_hom, associator_inv, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whisker_assoc, MonoidalCategory.tensor_whiskerLeft,
    MonoidalCategory.whiskerRight_tensor, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- **The passages through words are compatible with the juxtaposition of words.** -/
theorem hb_tensor (a : Cc.D.ι) (Y Y' : Obj Cc) :
    K.hb a (Y ⊗ Y') = (α_ _ _ _).inv ≫ K.hb a Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ K.hb a Y' ≫ (α_ _ _ _).inv := by
  obtain ⟨w⟩ := Y
  induction w generalizing Y' with
  | nil => exact K.hb_tensor_nil a Y'
  | cons c w ih => exact K.hb_tensor_cons a c ⟨w⟩ Y' (ih Y')

/-- **The passage through one letter is the passage of the two letters.** -/
theorem hb_letter (a b : Cc.D.ι) : K.hb a (letterWord b) = K.sym a b := by
  have h := K.hb_cons a b (𝟙_ _)
  rw [hb_nil, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerRight_id, associator_hom,
    associator_inv, rightUnitor_hom, rightUnitor_inv] at h
  simp only [Category.assoc, Category.comp_id, eqToHom_trans_assoc, eqToHom_trans] at h
  refine h.trans ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem hb_unit (a : Cc.D.ι) : K.hb a (𝟙_ (Obj Cc)) = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [hb_nil, rightUnitor_hom, leftUnitor_inv, eqToHom_trans]
  rfl

theorem sym_inv (a c : Cc.D.ι) : K.sym a c ≫ K.sym c a = 𝟙 _ := Subtype.ext (K.inv a c)

theorem sym_unitary (a c : Cc.D.ι) : (ncMonoidalDagger Cc).adjoint (K.sym a c) ≫ K.sym a c = 𝟙 _ := by
  apply Subtype.ext
  change K.cross a c * (K.cross a c)ᴴ = idw Cc.D [c, a]
  rw [K.adj]
  exact K.inv c a

theorem sym_unitary' (a c : Cc.D.ι) : K.sym a c ≫ (ncMonoidalDagger Cc).adjoint (K.sym a c) = 𝟙 _ := by
  apply Subtype.ext
  change (K.cross a c)ᴴ * K.cross a c = idw Cc.D [a, c]
  rw [K.adj]
  exact K.inv a c

/-- **The passages through words are unitary.** -/
theorem hb_unitary (b : Cc.D.ι) (Y : Obj Cc) :
    (ncMonoidalDagger Cc).adjoint (K.hb b Y) ≫ K.hb b Y = 𝟙 _ ∧
      K.hb b Y ≫ (ncMonoidalDagger Cc).adjoint (K.hb b Y) = 𝟙 _ := by
  let d : SymPlGH.MonoidalDagger (Obj Cc) := ncMonoidalDagger Cc
  obtain ⟨w⟩ := Y
  induction w with
  | nil =>
    rw [show (⟨[]⟩ : Obj Cc) = 𝟙_ _ from rfl, hb_nil, d.adjoint_id]
    exact ⟨Category.id_comp _, Category.id_comp _⟩
  | cons c w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    change d.adjoint (K.hb b (letterWord c ⊗ ⟨w⟩)) ≫ K.hb b (letterWord c ⊗ ⟨w⟩) = 𝟙 _ ∧
      K.hb b (letterWord c ⊗ ⟨w⟩) ≫ d.adjoint (K.hb b (letterWord c ⊗ ⟨w⟩)) = 𝟙 _
    have ea : ∀ X Y Z : Obj Cc, d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
      rw [← d.adjoint_associator, d.adjoint_adjoint]
    rw [hb_cons]
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, ea,
      Category.assoc, Iso.hom_inv_id_assoc]
    constructor
    · rw [← MonoidalCategory.comp_whiskerRight_assoc, K.sym_unitary b c, MonoidalCategory.id_whiskerRight,
        Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, ih1]
      exact MonoidalCategory.whiskerLeft_id _ _
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih2, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, K.sym_unitary' b c,
        MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- **The generating maps commute with the passages**: for a generating map `f : U → V` and a letter `a`,
`c_{a,V} (1_a ⊗ f) = (f ⊗ 1_a) c_{a,U}`. -/
def NaturalGen : Prop :=
  ∀ (a : Cc.D.ι) {U V : List Cc.D.ι} {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ}, f ∈ Cc.Gen U V →
    K.letterCable a V * bTens Cc.D (idw Cc.D [a]) f = bTens Cc.D f (idw Cc.D [a]) * K.letterCable a U

theorem hb_natural_isMor (hK : K.NaturalGen) (a : Cc.D.ι) {U V : List Cc.D.ι}
    {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ} (hf : IsMor Cc f) :
    letterWord a ◁ (⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) ≫ K.hb a ⟨V⟩ =
      K.hb a ⟨U⟩ ≫ (⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) ▷ letterWord a := by
  induction hf with
  | gen h => exact Subtype.ext (hK a h)
  | idw U =>
    rw [show (⟨idw Cc.D U, IsMor.idw U⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨U⟩) = 𝟙 (⟨U⟩ : Obj Cc) from rfl,
      MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  | @comp U V W f g hf hg ihf ihg =>
    change letterWord a ◁ ((⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) ≫ (⟨g, hg⟩ : (⟨V⟩ : Obj Cc) ⟶ ⟨W⟩)) ≫ K.hb a ⟨W⟩ =
      K.hb a ⟨U⟩ ≫ ((⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) ≫ (⟨g, hg⟩ : (⟨V⟩ : Obj Cc) ⟶ ⟨W⟩)) ▷ letterWord a
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihg, ← Category.assoc, ihf, Category.assoc,
      MonoidalCategory.comp_whiskerRight]
  | @bTens U U' V V' f g hf hg ihf ihg =>
    change letterWord a ◁ ((⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) ⊗ₘ (⟨g, hg⟩ : (⟨U'⟩ : Obj Cc) ⟶ ⟨V'⟩)) ≫
        K.hb a ((⟨V⟩ : Obj Cc) ⊗ ⟨V'⟩) =
      K.hb a ((⟨U⟩ : Obj Cc) ⊗ ⟨U'⟩) ≫ ((⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) ⊗ₘ (⟨g, hg⟩ : (⟨U'⟩ : Obj Cc) ⟶ ⟨V'⟩)) ▷
        letterWord a
    rw [hb_tensor, hb_tensor]
    exact Decision.Spaces.Fibres.slide_tensor _ _ _ _ _ _ ihf ihg
  | @adj U V f hf ih =>
    let d := ncMonoidalDagger Cc
    have e := congrArg d.adjoint ih
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at e
    change letterWord a ◁ d.adjoint (⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) ≫ K.hb a ⟨U⟩ =
      K.hb a ⟨V⟩ ≫ d.adjoint (⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) ▷ letterWord a
    calc letterWord a ◁ d.adjoint (⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) ≫ K.hb a ⟨U⟩
        = K.hb a ⟨V⟩ ≫ (d.adjoint (K.hb a ⟨V⟩) ≫ letterWord a ◁ d.adjoint (⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩)) ≫
            K.hb a ⟨U⟩ := by
          rw [← Category.assoc, ← Category.assoc, (K.hb_unitary a ⟨V⟩).2, Category.id_comp]
      _ = K.hb a ⟨V⟩ ≫ d.adjoint (⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) ▷ letterWord a := by
          rw [e, Category.assoc, (K.hb_unitary a ⟨U⟩).1, Category.comp_id]
  | @add U V f g hf hg ihf ihg =>
    rw [show (⟨f + g, IsMor.add hf hg⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) = (⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) + ⟨g, hg⟩ from
      Subtype.ext rfl]
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, ihf, ihg, MonoidalPreadditive.add_whiskerRight,
      Preadditive.comp_add]
  | @smul U V c f hf ih =>
    rw [show (⟨c • f, IsMor.smul c hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) = c • (⟨f, hf⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) from
      Subtype.ext rfl]
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, ih, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  | @zero U V =>
    rw [show (⟨0, IsMor.zero⟩ : (⟨U⟩ : Obj Cc) ⟶ ⟨V⟩) = 0 from Subtype.ext rfl, MonoidalPreadditive.whiskerLeft_zero,
      Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]

/-- **Every map of the calculus commutes with the passages** when the generating maps do. -/
theorem hb_natural (hK : K.NaturalGen) (a : Cc.D.ι) {Y Y' : Obj Cc} (f : Y ⟶ Y') :
    letterWord a ◁ f ≫ K.hb a Y' = K.hb a Y ≫ f ▷ letterWord a :=
  K.hb_natural_isMor hK a f.2

/-- **The letters of the calculus are central symmetric letters**, with the cabled passages. -/
def centralLetters (hK : K.NaturalGen) :
    Decision.Spaces.Sharp.CentralLetters (fun a : Cc.D.ι => letterWord a) (ncMonoidalDagger Cc) where
  hb := K.hb
  natural a _ _ f := K.hb_natural hK a f
  tensor := K.hb_tensor
  unit := K.hb_unit
  unitary a Y := (K.hb_unitary a Y).1
  unitary' a Y := (K.hb_unitary a Y).2
  symm a b := by rw [hb_letter, hb_letter]; exact K.sym_inv a b

end LetterPassages

end SymPlGH.Paper.Section15Steps.NumberedCalculus
