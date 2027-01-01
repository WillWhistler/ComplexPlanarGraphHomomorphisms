module

public import SymPlGH.Decision.Spaces.Pair.CompressE
public import SymPlGH.Decision.Spaces.Pair.CentralRigid

/-!
# Compressed central maps and compressed conjugates

Lemma 43.6 (for a simple unit `o` the remainder may be compressed as a whole and each
central factor separately; naturality at `o` gives `o Z = Z o` for a central object …, and its
restricted passage is a half-braiding in the corner), Theorem 44.4 (duals still pair).

For central letters `Z` of the self-adjoint ranges and a unit projection `o`, a map `f` between words
in the letters compresses to the corner by the inclusions of the compressed words (`cmpW f =
ι_W^* ∘ f ∘ ι_U` in diagram order `ι_U ≫ f ≫ ι_W^*`). The cabled half-braiding of a compressed word
is the compression of the cabled half-braiding of the word (`cmpCrossing_hom`), so compression keeps
centrality (`isCentral_cmpW`). Compression respects composition, whiskering, the associator and the
unitors on words (`cmpW_comp`, `cmpW_whiskerLeft`, `cmpW_whiskerRight`, `cmpW_associator`,
`cmpW_leftUnitor`, `cmpW_rightUnitor`), so conjugates with central cups and caps compress to
conjugates of the compressed letters (`cmpDuals`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

variable {Λ : Type} {D : Λ → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))


/-- The inverse right unitor of a corner object is the inverse right unitor followed by the adjoint
    unit inclusion. -/
theorem corner_rightUnitor_inv' (X : Corner d o) :
    (ρ_ X).inv.hom = (ρ_ X.obj).inv ≫ X.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) := by
  rw [← (Corner.dagger (d := d) (o := o)).adjoint_rightUnitor]
  change (DaggerKaroubi.monoidalDagger d).adjoint (ρ_ X).hom.hom = _
  rw [corner_rightUnitor, (DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, MonoidalDagger.adjoint_rightUnitor]

/-- **A cabled passage conjugated on each factor** is the cabled passage conjugated by the products. -/
theorem cable_conj {K : Type*} [Category K] [MonoidalCategory K] {A₁ A₂ B₁ B₂ Y : K} (f₁ : A₁ ⟶ B₁)
    (f₂ : A₂ ⟶ B₂) (g₁ : B₁ ⟶ A₁) (g₂ : B₂ ⟶ A₂) (X₁ : B₁ ⊗ Y ⟶ Y ⊗ B₁) (X₂ : B₂ ⊗ Y ⟶ Y ⊗ B₂) :
    (α_ _ _ _).hom ≫ A₁ ◁ (f₂ ▷ Y ≫ X₂ ≫ Y ◁ g₂) ≫ (α_ _ _ _).inv ≫
        (f₁ ▷ Y ≫ X₁ ≫ Y ◁ g₁) ▷ A₂ ≫ (α_ _ _ _).hom =
      (f₁ ⊗ₘ f₂) ▷ Y ≫ ((α_ _ _ _).hom ≫ B₁ ◁ X₂ ≫ (α_ _ _ _).inv ≫ X₁ ▷ B₂ ≫ (α_ _ _ _).hom) ≫
        Y ◁ (g₁ ⊗ₘ g₂) := by
  simp only [tensorHom_def', comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc]
  refine congrArg (fun h => (A₁ ◁ f₂) ▷ Y ≫ h) ?_
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_middle, ← associator_naturality_right_assoc]

include Z in
/-- The word inclusion is fixed by the corner projection. -/
theorem wordι_cproj (V : Word Λ) : wordι o (D := D) V ≫ cproj o (real D V) = wordι o V := by
  rw [← wordι_proj Z V, ← Category.assoc, wordι_iso, Category.id_comp]

/-- **The cabled half-braiding of a compressed word is the compressed cabled half-braiding.** -/
theorem cmpCrossing_hom : ∀ (U : Word Λ) (Y : Corner d o),
    ((cmpLetters o Z).crossing U Y).hom =
      wordι o U ▷ Y.obj ≫ Z.crossing U Y.obj ≫ Y.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (wordι o U)
  | .empty, Y => by
    change (λ_ Y).hom.hom ≫ (ρ_ Y).inv.hom = unitι o ▷ Y.obj ≫ ((λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv) ≫
      Y.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o)
    rw [corner_leftUnitor, corner_rightUnitor_inv']
    simp only [Category.assoc]
  | .letter a, Y => rfl
  | .tensor U₁ U₂, Y => by
    change (α_ _ _ _).hom ≫ (real (fun b => cmp o (D b)) U₁).obj ◁ ((cmpLetters o Z).crossing U₂ Y).hom ≫
        (α_ _ _ _).inv ≫ ((cmpLetters o Z).crossing U₁ Y).hom ▷ (real (fun b => cmp o (D b)) U₂).obj ≫
        (α_ _ _ _).hom =
      (wordι o U₁ ⊗ₘ wordι o U₂) ▷ Y.obj ≫ ((α_ _ _ _).hom ≫ real D U₁ ◁ Z.crossing U₂ Y.obj ≫
        (α_ _ _ _).inv ≫ Z.crossing U₁ Y.obj ▷ real D U₂ ≫ (α_ _ _ _).hom) ≫
        Y.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (wordι o U₁ ⊗ₘ wordι o U₂)
    rw [cmpCrossing_hom U₁, cmpCrossing_hom U₂, DaggerKaroubi.adjoint_tensor]
    exact cable_conj _ _ _ _ _ _

variable (o) in
/-- **The compression of a map between words** to the compressed words. -/
def cmpW {U W : Word Λ} (f : real D U ⟶ real D W) :
    real (fun b => cmp o (D b)) U ⟶ real (fun b => cmp o (D b)) W :=
  ObjectProperty.homMk (wordι o U ≫ f ≫ (DaggerKaroubi.monoidalDagger d).adjoint (wordι o W))

/-- The compression of a map between words is the map cut down by the word inclusions. -/
theorem cmpW_hom {U W : Word Λ} (f : real D U ⟶ real D W) :
    (cmpW o f).hom = wordι o U ≫ f ≫ (DaggerKaroubi.monoidalDagger d).adjoint (wordι o W) := rfl

/-- **Compression keeps centrality.** -/
theorem isCentral_cmpW {U W : Word Λ} {f : real D U ⟶ real D W} (hf : IsCentral Z f) :
    IsCentral (cmpLetters o Z) (cmpW o f) := by
  intro Y
  apply ObjectProperty.hom_ext
  change (cmpW o f).hom ▷ Y.obj ≫ ((cmpLetters o Z).crossing W Y).hom =
    ((cmpLetters o Z).crossing U Y).hom ≫ Y.obj ◁ (cmpW o f).hom
  rw [cmpCrossing_hom, cmpCrossing_hom, cmpW_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc ((DaggerKaroubi.monoidalDagger d).adjoint (wordι o W)), wordι_proj Z W,
    reassoc_of% (cproj_whiskerRight_pass (real_central Z W) Y (Z.crossing W Y.obj)),
    reassoc_of% (hf Y.obj),
    ← whiskerLeft_comp_assoc _ ((DaggerKaroubi.monoidalDagger d).adjoint (wordι o U)), wordι_proj Z U,
    reassoc_of% (pass_whiskerLeft_cproj (real_central Z U) Y (Z.crossing U Y.obj))]

include Z in
/-- Compression preserves composition. -/
theorem cmpW_comp {U V W : Word Λ} (f : real D U ⟶ real D V) (g : real D V ⟶ real D W) :
    cmpW o (f ≫ g) = cmpW o f ≫ cmpW o g := by
  apply ObjectProperty.hom_ext
  change _ = (cmpW o f).hom ≫ (cmpW o g).hom
  rw [cmpW_hom, cmpW_hom, cmpW_hom]
  simp only [Category.assoc]
  rw [reassoc_of% (wordι_proj Z V), ← reassoc_of% (cproj_natural (o := o) f),
    reassoc_of% (wordι_cproj Z U)]

/-- Compression preserves left whiskering. -/
theorem cmpW_whiskerLeft (X : Word Λ) {U W : Word Λ} (f : real D U ⟶ real D W) :
    cmpW o (U := .tensor X U) (W := .tensor X W) (real D X ◁ f) =
      real (fun b => cmp o (D b)) X ◁ cmpW o f := by
  apply ObjectProperty.hom_ext
  change (wordι o X ⊗ₘ wordι o U) ≫ (real D X ◁ f) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (wordι o X ⊗ₘ wordι o W) = _ ◁ (cmpW o f).hom
  rw [DaggerKaroubi.adjoint_tensor, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, wordι_iso, cmpW_hom, id_tensorHom]

/-- Compression preserves right whiskering. -/
theorem cmpW_whiskerRight {U W : Word Λ} (f : real D U ⟶ real D W) (X : Word Λ) :
    cmpW o (U := .tensor U X) (W := .tensor W X) (f ▷ real D X) =
      cmpW o f ▷ real (fun b => cmp o (D b)) X := by
  apply ObjectProperty.hom_ext
  change (wordι o U ⊗ₘ wordι o X) ≫ (f ▷ real D X) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (wordι o W ⊗ₘ wordι o X) = (cmpW o f).hom ▷ _
  rw [DaggerKaroubi.adjoint_tensor, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, wordι_iso, cmpW_hom, tensorHom_id]

/-- Compression sends associators to associators. -/
theorem cmpW_associator (X Y W : Word Λ) :
    cmpW o (U := .tensor (.tensor X Y) W) (W := .tensor X (.tensor Y W))
      (α_ (real D X) (real D Y) (real D W)).hom = (α_ _ _ _).hom := by
  apply ObjectProperty.hom_ext
  change ((wordι o X ⊗ₘ wordι o Y) ⊗ₘ wordι o W) ≫ (α_ _ _ _).hom ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (wordι o X ⊗ₘ (wordι o Y ⊗ₘ wordι o W)) = (α_ _ _ _).hom
  rw [associator_naturality_assoc, DaggerKaroubi.adjoint_tensor, DaggerKaroubi.adjoint_tensor,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, wordι_iso, wordι_iso, wordι_iso,
    MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.comp_id]

/-- Compression sends inverse associators to inverse associators. -/
theorem cmpW_associator_inv (X Y W : Word Λ) :
    cmpW o (U := .tensor X (.tensor Y W)) (W := .tensor (.tensor X Y) W)
      (α_ (real D X) (real D Y) (real D W)).inv = (α_ _ _ _).inv := by
  apply ObjectProperty.hom_ext
  change (wordι o X ⊗ₘ (wordι o Y ⊗ₘ wordι o W)) ≫ (α_ _ _ _).inv ≫
    (DaggerKaroubi.monoidalDagger d).adjoint ((wordι o X ⊗ₘ wordι o Y) ⊗ₘ wordι o W) = (α_ _ _ _).inv
  rw [associator_inv_naturality_assoc, DaggerKaroubi.adjoint_tensor, DaggerKaroubi.adjoint_tensor,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, wordι_iso, wordι_iso, wordι_iso,
    MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.comp_id]

/-- Compression sends right unitors to right unitors. -/
theorem cmpW_rightUnitor (X : Word Λ) :
    cmpW o (U := .tensor X .empty) (W := X) (ρ_ (real D X)).hom = (ρ_ _).hom := by
  apply ObjectProperty.hom_ext
  change (wordι o X ⊗ₘ unitι o) ≫ (ρ_ _).hom ≫ (DaggerKaroubi.monoidalDagger d).adjoint (wordι o X) =
    (ρ_ (real (fun b => cmp o (D b)) X)).hom.hom
  rw [tensorHom_def', Category.assoc, rightUnitor_naturality_assoc, wordι_iso, Category.comp_id,
    corner_rightUnitor]

include Z in
/-- Compression sends inverse left unitors to inverse left unitors. -/
theorem cmpW_leftUnitor_inv (X : Word Λ) :
    cmpW o (U := X) (W := .tensor .empty X) (λ_ (real D X)).inv = (λ_ _).inv := by
  apply ObjectProperty.hom_ext
  change wordι o X ≫ (λ_ _).inv ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o ⊗ₘ wordι o X) =
    (λ_ (real (fun b => cmp o (D b)) X)).inv.hom
  rw [corner_leftUnitor_inv Z, DaggerKaroubi.adjoint_tensor, tensorHom_def', leftUnitor_inv_naturality_assoc,
    ← whiskerLeft_comp_assoc, wordι_iso, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Compression sends left unitors to left unitors. -/
theorem cmpW_leftUnitor (X : Word Λ) :
    cmpW o (U := .tensor .empty X) (W := X) (λ_ (real D X)).hom = (λ_ _).hom := by
  apply ObjectProperty.hom_ext
  change (unitι o ⊗ₘ wordι o X) ≫ (λ_ _).hom ≫ (DaggerKaroubi.monoidalDagger d).adjoint (wordι o X) =
    (λ_ (real (fun b => cmp o (D b)) X)).hom.hom
  rw [corner_leftUnitor, tensorHom_def, Category.assoc, leftUnitor_naturality_assoc, wordι_iso,
    Category.comp_id]

/-- Compression sends inverse right unitors to inverse right unitors. -/
theorem cmpW_rightUnitor_inv (X : Word Λ) :
    cmpW o (U := X) (W := .tensor X .empty) (ρ_ (real D X)).inv = (ρ_ _).inv := by
  apply ObjectProperty.hom_ext
  change wordι o X ≫ (ρ_ _).inv ≫ (DaggerKaroubi.monoidalDagger d).adjoint (wordι o X ⊗ₘ unitι o) =
    (ρ_ (real (fun b => cmp o (D b)) X)).inv.hom
  rw [corner_rightUnitor_inv', DaggerKaroubi.adjoint_tensor, tensorHom_def, rightUnitor_inv_naturality_assoc,
    ← comp_whiskerRight_assoc, wordι_iso, id_whiskerRight, Category.id_comp]

variable (o) in
/-- **Conjugates with central cups and caps compress to the corner** (Theorem 44.4: duals still pair). -/
def cmpDuals (Q : CentralDuals Z) : CentralDuals (cmpLetters o Z) where
  conj := Q.conj
  coev a := cmpW o (U := .empty) (W := .tensor (.letter a) (.letter (Q.conj a))) (Q.coev a)
  ev a := cmpW o (U := .tensor (.letter (Q.conj a)) (.letter a)) (W := .empty) (Q.ev a)
  coev_central a := isCentral_cmpW Z (Q.coev_central a)
  ev_central a := isCentral_cmpW Z (Q.ev_central a)
  zig a := by
    have h := congrArg (cmpW o (U := .tensor (.letter (Q.conj a)) .empty)
      (W := .tensor .empty (.letter (Q.conj a)))) (Q.zig a)
    rw [cmpW_comp Z (V := .tensor (.letter (Q.conj a)) (.tensor (.letter a) (.letter (Q.conj a)))),
      cmpW_comp Z (V := .tensor (.tensor (.letter (Q.conj a)) (.letter a)) (.letter (Q.conj a))),
      cmpW_comp Z (V := .letter (Q.conj a)),
      cmpW_whiskerLeft (D := D) (.letter (Q.conj a)) (U := .empty)
        (W := .tensor (.letter a) (.letter (Q.conj a))) (Q.coev a),
      cmpW_associator_inv (D := D) (.letter (Q.conj a)) (.letter a) (.letter (Q.conj a)),
      cmpW_whiskerRight (D := D) (U := .tensor (.letter (Q.conj a)) (.letter a)) (W := .empty) (Q.ev a)
        (.letter (Q.conj a)),
      cmpW_rightUnitor (D := D) (.letter (Q.conj a)), cmpW_leftUnitor_inv Z (.letter (Q.conj a))] at h
    exact h
  zag a := by
    have h := congrArg (cmpW o (U := .tensor .empty (.letter a))
      (W := .tensor (.letter a) .empty)) (Q.zag a)
    rw [cmpW_comp Z (V := .tensor (.tensor (.letter a) (.letter (Q.conj a))) (.letter a)),
      cmpW_comp Z (V := .tensor (.letter a) (.tensor (.letter (Q.conj a)) (.letter a))),
      cmpW_comp Z (V := .letter a),
      cmpW_whiskerRight (D := D) (U := .empty) (W := .tensor (.letter a) (.letter (Q.conj a))) (Q.coev a)
        (.letter a),
      cmpW_associator (D := D) (.letter a) (.letter (Q.conj a)) (.letter a),
      cmpW_whiskerLeft (D := D) (.letter a) (U := .tensor (.letter (Q.conj a)) (.letter a)) (W := .empty)
        (Q.ev a),
      cmpW_leftUnitor (D := D) (.letter a), cmpW_rightUnitor_inv (D := D) (.letter a)] at h
    exact h

end SymPlGH.Decision.Spaces.Pair
