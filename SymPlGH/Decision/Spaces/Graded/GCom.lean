module

public import SymPlGH.Decision.Spaces.Graded.GDisj

/-!
# Reductions commute with slides up to the rule maps

Section 44 (in the conjugated map the suffixes beyond the rule form one nested `T`-object, the check of the
rule acts on it by the mate identity, and the prefixes wrap this map; to add a context the subword
is first reduced). Sliding a map producing an object `Z` to the left of a string `w` (`wrapO`) and then applying a
step, or applying the step and then sliding through the output string, differ by the adjoint of a map of `T` built
from the rule map `M_r` at the nested wrap of `Z` by the suffix of the step (`StepD.slideCom`), up to the positive
scalar `κ_r`.

The wrap through a concatenation is the nested wrap, up to the unitary regrouping `ζ` of `F_{u q}(Z)` into
`F_u(F_q(Z))` (`wrapO_split`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

open PObj SPath

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G)

/-- The regrouping of the wrap through a concatenation into the nested wraps. -/
def ζw : (u q : List (GLetter Φ.n)) → (Z : C) →
    (strS ltr (u ++ q)).V ⊗ (Z ⊗ (strS ltr (u ++ q)).Vb) ⟶
      (strS ltr u).V ⊗ (((strS ltr q).V ⊗ (Z ⊗ (strS ltr q).Vb)) ⊗ (strS ltr u).Vb)
  | [], _, _ => d.adjoint (GStrand.uU _)
  | b :: u, q, Z => (GStrand.letter (ltr b)).eP (strS ltr (u ++ q)) Z ≫
      (GStrand.letter (ltr b)).V ◁ (ζw u q Z ▷ (GStrand.letter (ltr b)).Vb) ≫
        d.adjoint ((GStrand.letter (ltr b)).eP (strS ltr u) ((strS ltr q).V ⊗ (Z ⊗ (strS ltr q).Vb)))

/-- The splitting map `ζw` of the strand of `u ++ q` is a map of the presented objects. -/
theorem mem_ζw : ∀ (u q : List (GLetter Φ.n)) (A : PObj (genWordCat d G)),
    Mem ((strS ltr (u ++ q)).F A) ((strS ltr u).F ((strS ltr q).F A)) (ζw ltr u q A.X)
  | [], q, A => Pres.mem_ofUnitary_adjoint ((strS ltr q).F A) (GStrand.uU _) (GStrand.uU_u _)
      (GStrand.uU_u' _)
  | b :: u, q, A => (Pres.mem_ofUnitary _ _ (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _)).comp
      (((GStrand.letter (ltr b)).mem_wrap (mem_ζw u q A)).comp
        (Pres.mem_ofUnitary_adjoint _ _ (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _)))

/-- The adjoint of the comparison for a string with a head is built from the letter wraps and the
    comparison of the tail. -/
theorem adjoint_ζw_cons (b : GLetter Φ.n) (u q : List (GLetter Φ.n)) (Z : C) :
    d.adjoint (ζw ltr (b :: u) q Z) =
      (GStrand.letter (ltr b)).eP (strS ltr u) ((strS ltr q).V ⊗ (Z ⊗ (strS ltr q).Vb)) ≫
        (GStrand.letter (ltr b)).V ◁ (d.adjoint (ζw ltr u q Z) ▷ (GStrand.letter (ltr b)).Vb) ≫
          d.adjoint ((GStrand.letter (ltr b)).eP (strS ltr (u ++ q)) Z) := by
  show d.adjoint ((GStrand.letter (ltr b)).eP (strS ltr (u ++ q)) Z ≫
      (GStrand.letter (ltr b)).V ◁ (ζw ltr u q Z ▷ (GStrand.letter (ltr b)).Vb) ≫
        d.adjoint ((GStrand.letter (ltr b)).eP (strS ltr u) ((strS ltr q).V ⊗ (Z ⊗ (strS ltr q).Vb)))) = _
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    Category.assoc]

/-- The adjoint string comparison times the comparison is the identity. -/
theorem ζw_u' : ∀ (u q : List (GLetter Φ.n)) (Z : C), d.adjoint (ζw ltr u q Z) ≫ ζw ltr u q Z = 𝟙 _
  | [], q, Z => by
    show d.adjoint (d.adjoint (GStrand.uU _)) ≫ d.adjoint (GStrand.uU _) = 𝟙 _
    rw [d.adjoint_adjoint]; exact GStrand.uU_u _
  | b :: u, q, Z => by
    rw [adjoint_ζw_cons]
    show ((GStrand.letter (ltr b)).eP (strS ltr u) ((strS ltr q).V ⊗ (Z ⊗ (strS ltr q).Vb)) ≫
        (GStrand.letter (ltr b)).V ◁ (d.adjoint (ζw ltr u q Z) ▷ (GStrand.letter (ltr b)).Vb) ≫
          d.adjoint ((GStrand.letter (ltr b)).eP (strS ltr (u ++ q)) Z)) ≫
      ((GStrand.letter (ltr b)).eP (strS ltr (u ++ q)) Z ≫
        (GStrand.letter (ltr b)).V ◁ (ζw ltr u q Z ▷ (GStrand.letter (ltr b)).Vb) ≫
          d.adjoint ((GStrand.letter (ltr b)).eP (strS ltr u) ((strS ltr q).V ⊗ (Z ⊗ (strS ltr q).Vb)))) =
        𝟙 _
    simp only [Category.assoc]
    rw [← Category.assoc (d.adjoint ((GStrand.letter (ltr b)).eP _ _)), GStrand.eProgram_u', Category.id_comp,
      ← whiskerLeft_comp_assoc, ← comp_whiskerRight, ζw_u' u q Z, id_whiskerRight, whiskerLeft_id,
      Category.id_comp, GStrand.eProgram_u]

/-- **The wrap through a concatenation is the nested wrap.** -/
theorem wrapO_split : ∀ (u q : List (GLetter Φ.n)) {Y₀ Y₁ Z : C} (g : Y₀ ⟶ Z ⊗ Y₁),
    (strS ltr (u ++ q)).wrapO Z g = splitE ltr u q ▷ Y₀ ≫ (α_ _ _ _).hom ≫
      (strS ltr u).wrapO _ ((strS ltr q).wrapO Z g) ≫ d.adjoint (ζw ltr u q Z) ▷ _ ≫
        _ ◁ ((α_ _ _ _).inv ≫ (splitS ltr u q).e.inv ▷ Y₁)
  | [], q, Y₀, Y₁, Z, g => by
    show (strS ltr q).wrapO Z g = (λ_ _).inv ▷ Y₀ ≫ (α_ _ _ _).hom ≫
      (GStrand.unit (genWordCat d G)).wrapO _ ((strS ltr q).wrapO Z g) ≫
        d.adjoint (d.adjoint (GStrand.uU _)) ▷ _ ≫ _ ◁ ((α_ _ _ _).inv ≫ (λ_ _).hom ▷ Y₁)
    rw [d.adjoint_adjoint, GStrand.wrapO_unit, GStrand.adjoint_uU]
    unfold GStrand.uU
    monoidal
  | b :: u, q, Y₀, Y₁, Z, g => by
    have ih := wrapO_split u q g
    show ((GStrand.letter (ltr b)).prod (strS ltr (u ++ q))).wrapO Z g = _
    rw [GStrand.wrapO_prod, ih, GStrand.wrapO_pre, GStrand.wrapO_pre,
      ← Category.assoc ((strS ltr u).wrapO _ _), GStrand.wrapO_post, Category.assoc, GStrand.wrapO_obj, adjoint_ζw_cons]
    erw [GStrand.wrapO_prod]
    rw [splitE_cons, splitE_inv_cons]
    unfold GStrand.eP
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator, adjoint_assoc_inv, tensorHom_def]
    dsimp only [strS, GStrand.prod]
    monoidal

/-- Wrapping by a concatenated string is wrapping by the two parts through the comparison. -/
theorem wrapO_split_r (u q : List (GLetter Φ.n)) {Y₀ Y₁ Z : C} (g : Y₀ ⟶ Z ⊗ Y₁) :
    (strS ltr (u ++ q)).wrapO Z g ≫ _ ◁ (splitE ltr u q ▷ Y₁) = splitE ltr u q ▷ Y₀ ≫ (α_ _ _ _).hom ≫
      (strS ltr u).wrapO _ ((strS ltr q).wrapO Z g) ≫ d.adjoint (ζw ltr u q Z) ▷ _ ≫ _ ◁ (α_ _ _ _).inv := by
  rw [wrapO_split]
  simp only [splitE, Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.comp_id]

/-- Wrapping by the strand of `u ++ q` after splitting is wrapping by the strand of `q` and then of
    `u`. -/
theorem wrapO_split_l (u q : List (GLetter Φ.n)) {Y₀ Y₁ Z : C} (g : Y₀ ⟶ Z ⊗ Y₁) :
    (splitS ltr u q).e.inv ▷ Y₀ ≫ (strS ltr (u ++ q)).wrapO Z g = (α_ _ _ _).hom ≫
      (strS ltr u).wrapO _ ((strS ltr q).wrapO Z g) ≫ d.adjoint (ζw ltr u q Z) ▷ _ ≫
        _ ◁ ((α_ _ _ _).inv ≫ (splitS ltr u q).e.inv ▷ Y₁) := by
  rw [wrapO_split]
  simp only [splitE, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

namespace GStrand

variable {τ : Type} {L : τ → C} {T : WordCat L d} (P : GStrand T)

/-- The comparison followed by its adjoint contracts `ev^* ev = λ`. -/
theorem muE_adj (X Y : C) : d.adjoint (muE P.ev X Y) ≫ muE P.ev X Y = (P.lam : ℂ) • 𝟙 _ := by
  have e : d.adjoint (muE P.ev X Y) ≫ muE P.ev X Y =
      𝟙 _ ⊗≫ P.V ◁ (X ◁ ((λ_ _).inv ≫ (d.adjoint P.ev ≫ P.ev) ▷ (Y ⊗ P.Vb) ≫ (λ_ _).hom)) ⊗≫ 𝟙 _ := by
    unfold muE kapE
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv, d.adjoint_leftUnitor]
    monoidal
  rw [e, P.ev_iso]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, monoidalComp, Category.id_comp, Iso.inv_hom_id]
  congr 1
  monoidal

/-- Wrapping commutes with scalars. -/
theorem wrapO_smul {X Y : C} (Z : C) (c : ℂ) (h : X ⟶ Z ⊗ Y) : P.wrapO Z (c • h) = c • P.wrapO Z h := by
  unfold wrapO
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

/-- A passive object after a wrapped map. -/
theorem wrapO_whiskerRight {X Y : C} (Z : C) (h : X ⟶ Z ⊗ Y) (W : C) :
    (α_ _ _ _).hom ≫ P.wrapO Z (h ▷ W ≫ (α_ _ _ _).hom) =
      P.wrapO Z h ▷ W ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom := by
  unfold wrapO slide
  monoidal

end GStrand

section Shapes

variable {Vuq Vu Vq Vv Vvq Y₀ Y₁ B Ob Fuq Fu Fv Fvq : C}

/-- The shape of the commutation of a step at the front with a wrap. -/
theorem cl_front_gen (spu : Vuq ⟶ Vu ⊗ Vq) (spvI : Vv ⊗ Vq ⟶ Vvq) (R : Vu ⟶ B ⊗ Vv) (o : B ⟶ Ob)
    (o' : Ob ⟶ B) (ho : o ≫ o' = 𝟙 B)
    (Wu : Vu ⊗ (Vq ⊗ Y₀) ⟶ Fu ⊗ (Vu ⊗ (Vq ⊗ Y₁))) (Wv : Vv ⊗ (Vq ⊗ Y₀) ⟶ Fv ⊗ (Vv ⊗ (Vq ⊗ Y₁)))
    (Wuq : Vuq ⊗ Y₀ ⟶ Fuq ⊗ (Vuq ⊗ Y₁)) (Wvq : Vvq ⊗ Y₀ ⟶ Fvq ⊗ (Vvq ⊗ Y₁))
    (zu : Fu ⟶ Fuq) (zv : Fv ⟶ Fvq) (zv' : Fvq ⟶ Fv) (hz : zv ≫ zv' = 𝟙 Fv)
    (Nd : B ⊗ Fv ⟶ Fu ⊗ B) (k : ℂ) (Ncd : Ob ⊗ Fvq ⟶ Fuq ⊗ Ob)
    (hNcd : Ncd = o' ▷ Fvq ≫ B ◁ zv' ≫ Nd ≫ zu ▷ B ≫ Fuq ◁ o)
    (hu : Wuq ≫ Fuq ◁ (spu ▷ Y₁) = spu ▷ Y₀ ≫ (α_ _ _ _).hom ≫ Wu ≫ zu ▷ _ ≫ _ ◁ (α_ _ _ _).inv)
    (hv : spvI ▷ Y₀ ≫ Wvq = (α_ _ _ _).hom ≫ Wv ≫ zv ▷ _ ≫ _ ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁))
    (hfw : R ▷ (Vq ⊗ Y₀) ≫ (α_ _ _ _).hom ≫ B ◁ Wv ≫ (α_ _ _ _).inv ≫ Nd ▷ (Vv ⊗ (Vq ⊗ Y₁)) =
      k • (Wu ≫ Fu ◁ (R ▷ (Vq ⊗ Y₁) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)) :
    (spu ≫ R ▷ Vq ≫ (α_ _ _ _).hom ≫ o ▷ (Vv ⊗ Vq) ≫ Ob ◁ spvI) ▷ Y₀ ≫ (α_ _ _ _).hom ≫ Ob ◁ Wvq ≫
        (α_ _ _ _).inv ≫ Ncd ▷ (Vvq ⊗ Y₁) =
      k • (Wuq ≫ Fuq ◁ ((spu ≫ R ▷ Vq ≫ (α_ _ _ _).hom ≫ o ▷ (Vv ⊗ Vq) ≫ Ob ◁ spvI) ▷ Y₁ ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) := by
  subst hNcd
  -- the left side: absorb the splitting into the wrap, then exchange `o` with the wrap
  have e1 : (spu ≫ R ▷ Vq ≫ (α_ _ _ _).hom ≫ o ▷ (Vv ⊗ Vq) ≫ Ob ◁ spvI) ▷ Y₀ ≫ (α_ _ _ _).hom ≫ Ob ◁ Wvq ≫
        (α_ _ _ _).inv ≫ (o' ▷ Fvq ≫ B ◁ zv' ≫ Nd ≫ zu ▷ B ≫ Fuq ◁ o) ▷ (Vvq ⊗ Y₁) =
      𝟙 (Vuq ⊗ Y₀) ⊗≫ spu ▷ Y₀ ⊗≫ R ▷ (Vq ⊗ Y₀) ⊗≫ (o ▷ (Vv ⊗ (Vq ⊗ Y₀)) ≫ Ob ◁ (Wv ≫
        zv ▷ _ ≫ _ ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁))) ⊗≫
        (o' ▷ Fvq) ▷ (Vvq ⊗ Y₁) ⊗≫ (B ◁ zv') ▷ (Vvq ⊗ Y₁) ⊗≫ Nd ▷ (Vvq ⊗ Y₁) ⊗≫
          (zu ▷ B) ▷ (Vvq ⊗ Y₁) ⊗≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) ⊗≫ 𝟙 ((Fuq ⊗ Ob) ⊗ (Vvq ⊗ Y₁)) := by
    have e0 : (spu ≫ R ▷ Vq ≫ (α_ _ _ _).hom ≫ o ▷ (Vv ⊗ Vq) ≫ Ob ◁ spvI) ▷ Y₀ ≫ (α_ _ _ _).hom ≫
        Ob ◁ Wvq ≫ (α_ _ _ _).inv ≫ (o' ▷ Fvq ≫ B ◁ zv' ≫ Nd ≫ zu ▷ B ≫ Fuq ◁ o) ▷ (Vvq ⊗ Y₁) =
        𝟙 (Vuq ⊗ Y₀) ⊗≫ spu ▷ Y₀ ⊗≫ R ▷ (Vq ⊗ Y₀) ⊗≫ o ▷ ((Vv ⊗ Vq) ⊗ Y₀) ⊗≫ Ob ◁ (spvI ▷ Y₀ ≫ Wvq) ⊗≫
        (o' ▷ Fvq) ▷ (Vvq ⊗ Y₁) ⊗≫ (B ◁ zv') ▷ (Vvq ⊗ Y₁) ⊗≫ Nd ▷ (Vvq ⊗ Y₁) ⊗≫
          (zu ▷ B) ▷ (Vvq ⊗ Y₁) ⊗≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) ⊗≫ 𝟙 ((Fuq ⊗ Ob) ⊗ (Vvq ⊗ Y₁)) := by
      monoidal
    rw [e0, hv]
    monoidal
  rw [e1, ← whisker_exchange]
  -- cancel `o o'`, then exchange `zv` with the splitting and cancel `zv zv'`
  have e2 : 𝟙 (Vuq ⊗ Y₀) ⊗≫ spu ▷ Y₀ ⊗≫ R ▷ (Vq ⊗ Y₀) ⊗≫ (B ◁ (Wv ≫
        zv ▷ _ ≫ _ ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁)) ≫ o ▷ (Fvq ⊗ (Vvq ⊗ Y₁))) ⊗≫
        (o' ▷ Fvq) ▷ (Vvq ⊗ Y₁) ⊗≫ (B ◁ zv') ▷ (Vvq ⊗ Y₁) ⊗≫ Nd ▷ (Vvq ⊗ Y₁) ⊗≫
          (zu ▷ B) ▷ (Vvq ⊗ Y₁) ⊗≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) ⊗≫ 𝟙 ((Fuq ⊗ Ob) ⊗ (Vvq ⊗ Y₁)) =
      𝟙 (Vuq ⊗ Y₀) ⊗≫ spu ▷ Y₀ ⊗≫ R ▷ (Vq ⊗ Y₀) ⊗≫ B ◁ Wv ⊗≫
        B ◁ (zv ▷ (Vv ⊗ (Vq ⊗ Y₁)) ≫ Fvq ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁)) ⊗≫
        ((o ≫ o') ▷ Fvq) ▷ (Vvq ⊗ Y₁) ⊗≫ (B ◁ zv') ▷ (Vvq ⊗ Y₁) ⊗≫ Nd ▷ (Vvq ⊗ Y₁) ⊗≫
          (zu ▷ B) ▷ (Vvq ⊗ Y₁) ⊗≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) ⊗≫ 𝟙 ((Fuq ⊗ Ob) ⊗ (Vvq ⊗ Y₁)) := by
    monoidal
  rw [e2, ho, ← whisker_exchange]
  have e3 : 𝟙 (Vuq ⊗ Y₀) ⊗≫ spu ▷ Y₀ ⊗≫ R ▷ (Vq ⊗ Y₀) ⊗≫ B ◁ Wv ⊗≫
        B ◁ (Fv ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁) ≫ zv ▷ (Vvq ⊗ Y₁)) ⊗≫
        (𝟙 B ▷ Fvq) ▷ (Vvq ⊗ Y₁) ⊗≫ (B ◁ zv') ▷ (Vvq ⊗ Y₁) ⊗≫ Nd ▷ (Vvq ⊗ Y₁) ⊗≫
          (zu ▷ B) ▷ (Vvq ⊗ Y₁) ⊗≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) ⊗≫ 𝟙 ((Fuq ⊗ Ob) ⊗ (Vvq ⊗ Y₁)) =
      𝟙 (Vuq ⊗ Y₀) ⊗≫ spu ▷ Y₀ ⊗≫ R ▷ (Vq ⊗ Y₀) ⊗≫ B ◁ Wv ⊗≫
        ((B ⊗ Fv) ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁) ≫ (B ◁ (zv ≫ zv')) ▷ (Vvq ⊗ Y₁)) ⊗≫
        Nd ▷ (Vvq ⊗ Y₁) ⊗≫ (zu ▷ B) ▷ (Vvq ⊗ Y₁) ⊗≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) ⊗≫ 𝟙 ((Fuq ⊗ Ob) ⊗ (Vvq ⊗ Y₁)) := by
    simp only [id_whiskerRight]
    monoidal
  rw [e3, hz, whiskerLeft_id, id_whiskerRight, Category.comp_id]
  -- exchange `Nd` with the splitting and apply (★)
  have e4 : 𝟙 (Vuq ⊗ Y₀) ⊗≫ spu ▷ Y₀ ⊗≫ R ▷ (Vq ⊗ Y₀) ⊗≫ B ◁ Wv ⊗≫
        (B ⊗ Fv) ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁) ⊗≫ Nd ▷ (Vvq ⊗ Y₁) ⊗≫
        (zu ▷ B) ▷ (Vvq ⊗ Y₁) ⊗≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) ⊗≫ 𝟙 ((Fuq ⊗ Ob) ⊗ (Vvq ⊗ Y₁)) =
      spu ▷ Y₀ ≫ (α_ _ _ _).hom ≫ (R ▷ (Vq ⊗ Y₀) ≫ (α_ _ _ _).hom ≫ B ◁ Wv ≫ (α_ _ _ _).inv ≫
        Nd ▷ (Vv ⊗ (Vq ⊗ Y₁))) ≫ (Fu ⊗ B) ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁) ≫
          (zu ▷ B) ▷ (Vvq ⊗ Y₁) ≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) := by
    have e : 𝟙 (Vuq ⊗ Y₀) ⊗≫ spu ▷ Y₀ ⊗≫ R ▷ (Vq ⊗ Y₀) ⊗≫ B ◁ Wv ⊗≫
        (B ⊗ Fv) ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁) ⊗≫ Nd ▷ (Vvq ⊗ Y₁) ⊗≫
        (zu ▷ B) ▷ (Vvq ⊗ Y₁) ⊗≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) ⊗≫ 𝟙 ((Fuq ⊗ Ob) ⊗ (Vvq ⊗ Y₁)) =
        𝟙 (Vuq ⊗ Y₀) ⊗≫ spu ▷ Y₀ ⊗≫ R ▷ (Vq ⊗ Y₀) ⊗≫ B ◁ Wv ⊗≫
        ((B ⊗ Fv) ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁) ≫ Nd ▷ (Vvq ⊗ Y₁)) ⊗≫
        (zu ▷ B) ▷ (Vvq ⊗ Y₁) ⊗≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) ⊗≫ 𝟙 ((Fuq ⊗ Ob) ⊗ (Vvq ⊗ Y₁)) := by
      monoidal
    rw [e, whisker_exchange]
    monoidal
  rw [e4, hfw]
  have e6 : Wuq ≫ Fuq ◁ ((spu ≫ R ▷ Vq ≫ (α_ _ _ _).hom ≫ o ▷ (Vv ⊗ Vq) ≫ Ob ◁ spvI) ▷ Y₁ ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv =
      (Wuq ≫ Fuq ◁ (spu ▷ Y₁)) ≫ Fuq ◁ ((R ▷ Vq ≫ (α_ _ _ _).hom ≫ o ▷ (Vv ⊗ Vq) ≫ Ob ◁ spvI) ▷ Y₁ ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [e6, hu, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
  congr 1
  -- exchange `zu` and `o` into place
  have e7 : spu ▷ Y₀ ≫ (α_ _ _ _).hom ≫ (Wu ≫ Fu ◁ (R ▷ (Vq ⊗ Y₁) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
        (Fu ⊗ B) ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁) ≫ (zu ▷ B) ▷ (Vvq ⊗ Y₁) ≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) =
      spu ▷ Y₀ ≫ (α_ _ _ _).hom ≫ Wu ≫ (Fu ◁ (R ▷ (Vq ⊗ Y₁) ≫ (α_ _ _ _).hom ≫
        B ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁)) ≫ zu ▷ (B ⊗ (Vvq ⊗ Y₁))) ≫ (α_ _ _ _).inv ≫
          (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) := by
    monoidal
  rw [e7, whisker_exchange]
  have e8 : spu ▷ Y₀ ≫ (α_ _ _ _).hom ≫ Wu ≫ (zu ▷ (Vu ⊗ (Vq ⊗ Y₁)) ≫ Fuq ◁ (R ▷ (Vq ⊗ Y₁) ≫
        (α_ _ _ _).hom ≫ B ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁))) ≫ (α_ _ _ _).inv ≫ (Fuq ◁ o) ▷ (Vvq ⊗ Y₁) =
      spu ▷ Y₀ ≫ (α_ _ _ _).hom ≫ Wu ≫ zu ▷ (Vu ⊗ (Vq ⊗ Y₁)) ≫ Fuq ◁ (R ▷ (Vq ⊗ Y₁) ≫
        (α_ _ _ _).hom ≫ (B ◁ ((α_ _ _ _).inv ≫ spvI ▷ Y₁) ≫ o ▷ (Vvq ⊗ Y₁))) ≫ (α_ _ _ _).inv := by
    monoidal
  rw [e8, whisker_exchange]
  monoidal

/-- The shape of the commutation of a wrapped step with a wrap. -/
theorem cl_cons_gen {τ : Type} {L : τ → C} {T : WordCat L d} (P : GStrand T)
    {O O₂ F F₂ F' F₂' Vx Vo Y₀ Y₁ : C}
    (m : Vx ⟶ O ⊗ Vo) (W : Vx ⊗ Y₀ ⟶ F ⊗ (Vx ⊗ Y₁)) (W' : Vo ⊗ Y₀ ⟶ F' ⊗ (Vo ⊗ Y₁))
    (Nd : O ⊗ F' ⟶ F ⊗ O) (k : ℂ)
    (IH : m ▷ Y₀ ≫ (α_ _ _ _).hom ≫ O ◁ W' ≫ (α_ _ _ _).inv ≫ Nd ▷ (Vo ⊗ Y₁) =
      k • (W ≫ F ◁ (m ▷ Y₁ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv))
    (e₁ : O₂ ⟶ P.V ⊗ (O ⊗ P.Vb)) (he₁ : d.adjoint e₁ ≫ e₁ = 𝟙 _)
    (eZ : F₂ ⟶ P.V ⊗ (F ⊗ P.Vb)) (eZ' : F₂' ⟶ P.V ⊗ (F' ⊗ P.Vb)) (heZ' : d.adjoint eZ' ≫ eZ' = 𝟙 _)
    (Nd₂ : O₂ ⊗ F₂' ⟶ F₂ ⊗ O₂) (E₁ : O₂ ⟶ P.V ⊗ (O ⊗ P.Vb)) (hE₁ : E₁ = e₁)
    (EZ' : F₂' ⟶ P.V ⊗ (F' ⊗ P.Vb)) (hEZ' : EZ' = eZ')
    (Mu : (P.V ⊗ (O ⊗ P.Vb)) ⊗ (P.V ⊗ (F' ⊗ P.Vb)) ⟶ P.V ⊗ ((O ⊗ F') ⊗ P.Vb)) (hMu : Mu = muE P.ev O F')
    (hNd₂ : Nd₂ = ((P.lam : ℂ))⁻¹ • ((E₁ ⊗ₘ EZ') ≫ Mu ≫ P.V ◁ (Nd ▷ P.Vb) ≫
      d.adjoint (muE P.ev F O) ≫ (d.adjoint eZ ⊗ₘ d.adjoint e₁))) :
    (P.wrapO O m ≫ d.adjoint e₁ ▷ (P.V ⊗ Vo)) ▷ Y₀ ≫ (α_ _ _ _).hom ≫
        O₂ ◁ ((α_ _ _ _).hom ≫ P.wrapO F' W' ≫ (d.adjoint eZ' ⊗ₘ (α_ _ _ _).inv)) ≫ (α_ _ _ _).inv ≫
          Nd₂ ▷ ((P.V ⊗ Vo) ⊗ Y₁) =
      k • (((α_ _ _ _).hom ≫ P.wrapO F W ≫ (d.adjoint eZ ⊗ₘ (α_ _ _ _).inv)) ≫
        F₂ ◁ ((P.wrapO O m ≫ d.adjoint e₁ ▷ (P.V ⊗ Vo)) ▷ Y₁ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) := by
  rw [hE₁, hEZ', hMu] at hNd₂
  subst hNd₂
  have hw : ∀ {Y : C} (W₀ : C) (h : Vx ⟶ Y ⊗ Vo), P.wrapO Y h ▷ W₀ = (α_ _ _ _).hom ≫
      P.wrapO Y (h ▷ W₀ ≫ (α_ _ _ _).hom) ≫ _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv := by
    intro Y W₀ h
    rw [reassoc_of% (GStrand.wrapO_whiskerRight P Y h W₀)]
    simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id, Category.comp_id]
  -- the left side as one wrap
  have L1 : (P.wrapO O m ≫ d.adjoint e₁ ▷ (P.V ⊗ Vo)) ▷ Y₀ ≫ (α_ _ _ _).hom ≫
        O₂ ◁ ((α_ _ _ _).hom ≫ P.wrapO F' W' ≫ (d.adjoint eZ' ⊗ₘ (α_ _ _ _).inv)) ≫ (α_ _ _ _).inv ≫
          (((P.lam : ℂ))⁻¹ • ((e₁ ⊗ₘ eZ') ≫ muE P.ev O F' ≫ P.V ◁ (Nd ▷ P.Vb) ≫
            d.adjoint (muE P.ev F O) ≫ (d.adjoint eZ ⊗ₘ d.adjoint e₁))) ▷ ((P.V ⊗ Vo) ⊗ Y₁) =
      ((P.lam : ℂ))⁻¹ • ((α_ _ _ _).hom ≫ (P.wrapO O (m ▷ Y₀ ≫ (α_ _ _ _).hom) ≫
        (P.V ⊗ (O ⊗ P.Vb)) ◁ P.wrapO F' W' ≫ (α_ _ _ _).inv) ≫
          ((d.adjoint e₁ ⊗ₘ d.adjoint eZ') ≫ (e₁ ⊗ₘ eZ') ≫ muE P.ev O F' ≫ P.V ◁ (Nd ▷ P.Vb) ≫
            d.adjoint (muE P.ev F O) ≫ (d.adjoint eZ ⊗ₘ d.adjoint e₁)) ▷ (P.V ⊗ (Vo ⊗ Y₁)) ≫
              _ ◁ (α_ _ _ _).inv) := by
    rw [comp_whiskerRight, hw]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
    congr 1
    refine Eq.trans (b := 𝟙 _ ⊗≫ P.wrapO O (m ▷ Y₀ ≫ (α_ _ _ _).hom) ⊗≫
          (d.adjoint e₁ ▷ (P.V ⊗ (Vo ⊗ Y₀)) ≫ O₂ ◁ P.wrapO F' W') ⊗≫
            O₂ ◁ (d.adjoint eZ' ▷ (P.V ⊗ (Vo ⊗ Y₁))) ⊗≫
              ((e₁ ⊗ₘ eZ') ≫ muE P.ev O F' ≫ P.V ◁ (Nd ▷ P.Vb) ≫
                d.adjoint (muE P.ev F O) ≫ (d.adjoint eZ ⊗ₘ d.adjoint e₁)) ▷ ((P.V ⊗ Vo) ⊗ Y₁) ⊗≫
                  𝟙 ((F₂ ⊗ O₂) ⊗ ((P.V ⊗ Vo) ⊗ Y₁))) ?_ ?_
    · rw [tensorHom_def]
      monoidal
    · rw [← whisker_exchange, tensorHom_def (d.adjoint e₁)]
      monoidal
  rw [L1, ← GStrand.wrapO_comp]
  have hl : ((P.lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast P.lam_pos.ne'
  -- cancel the regroupings and the comparison
  have L2 : ((P.lam : ℂ))⁻¹ • ((α_ _ _ _).hom ≫ (P.wrapO (O ⊗ F') ((m ▷ Y₀ ≫ (α_ _ _ _).hom) ≫ O ◁ W' ≫
        (α_ _ _ _).inv) ≫ d.adjoint (muE P.ev O F') ▷ (P.V ⊗ (Vo ⊗ Y₁))) ≫
        ((d.adjoint e₁ ⊗ₘ d.adjoint eZ') ≫ (e₁ ⊗ₘ eZ') ≫ muE P.ev O F' ≫ P.V ◁ (Nd ▷ P.Vb) ≫
          d.adjoint (muE P.ev F O) ≫ (d.adjoint eZ ⊗ₘ d.adjoint e₁)) ▷ (P.V ⊗ (Vo ⊗ Y₁)) ≫
            _ ◁ (α_ _ _ _).inv) =
      (α_ _ _ _).hom ≫ P.wrapO (O ⊗ F') ((m ▷ Y₀ ≫ (α_ _ _ _).hom) ≫ O ◁ W' ≫ (α_ _ _ _).inv) ≫
        (P.V ◁ (Nd ▷ P.Vb)) ▷ _ ≫ (d.adjoint (muE P.ev F O) ≫ (d.adjoint eZ ⊗ₘ d.adjoint e₁)) ▷ _ ≫
          _ ◁ (α_ _ _ _).inv := by
    rw [tensorHom_comp_tensorHom_assoc, he₁, heZ', tensorHom_id, id_whiskerRight, Category.id_comp]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc (d.adjoint (muE P.ev O F')) (muE P.ev O F'), GStrand.muE_adj]
    simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul, inv_mul_cancel₀ hl, one_smul]
  rw [L2]
  -- the induction hypothesis inside the wrap
  have L3 : P.wrapO (O ⊗ F') ((m ▷ Y₀ ≫ (α_ _ _ _).hom) ≫ O ◁ W' ≫ (α_ _ _ _).inv) ≫
        (P.V ◁ (Nd ▷ P.Vb)) ▷ (P.V ⊗ (Vo ⊗ Y₁)) =
      k • P.wrapO (F ⊗ O) (W ≫ F ◁ (m ▷ Y₁ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) := by
    rw [← GStrand.wrapO_obj, ← GStrand.wrapO_smul, ← IH]
    simp only [Category.assoc]
  have L3' : ∀ {Z' : C} (h : (P.V ⊗ ((F ⊗ O) ⊗ P.Vb)) ⊗ (P.V ⊗ (Vo ⊗ Y₁)) ⟶ Z'),
      P.wrapO (O ⊗ F') ((m ▷ Y₀ ≫ (α_ _ _ _).hom) ≫ O ◁ W' ≫ (α_ _ _ _).inv) ≫
        (P.V ◁ (Nd ▷ P.Vb)) ▷ (P.V ⊗ (Vo ⊗ Y₁)) ≫ h =
      (k • P.wrapO (F ⊗ O) (W ≫ F ◁ (m ▷ Y₁ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)) ≫ h := by
    intro Z' h; rw [← Category.assoc, L3]
  rw [L3']
  simp only [Linear.smul_comp, Linear.comp_smul]
  congr 1
  simp only [comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (P.wrapO (F ⊗ O) _), GStrand.wrapO_comp, hw]
  refine Eq.trans (b := 𝟙 _ ⊗≫ P.wrapO F W ⊗≫
      ((P.V ⊗ (F ⊗ P.Vb)) ◁ P.wrapO O (m ▷ Y₁ ≫ (α_ _ _ _).hom) ≫
        d.adjoint eZ ▷ ((P.V ⊗ (O ⊗ P.Vb)) ⊗ (P.V ⊗ (Vo ⊗ Y₁)))) ⊗≫
        (F₂ ◁ (d.adjoint e₁ ▷ (P.V ⊗ (Vo ⊗ Y₁)))) ⊗≫ 𝟙 ((F₂ ⊗ O₂) ⊗ ((P.V ⊗ Vo) ⊗ Y₁))) ?_ ?_
  · rw [tensorHom_def]
    monoidal
  · rw [whisker_exchange, tensorHom_def]
    monoidal

end Shapes

variable {ltr} (Rs : GRules ltr)

/-- **A step commutes with wraps up to the rule maps**: there is a map `N : F_w(Z) B → B F_{w'}(Z)` of `T` (at presented
`Z`) with `(s 1)(1 wrap_{w'}(g))(N^* 1) = κ_r wrap_w(g)(1 s)` for every map `g` producing `Z`. -/
def StepD.HasSlideComm {w : List (GLetter Φ.n)} (s : StepD Φ w) : Prop :=
  ∃ Nc : ∀ Z : C, ((strS ltr w).V ⊗ (Z ⊗ (strS ltr w).Vb)) ⊗ (s.obj Rs).X ⟶
      (s.obj Rs).X ⊗ ((strS ltr s.out).V ⊗ (Z ⊗ (strS ltr s.out).Vb)),
    (∀ A : PObj (genWordCat d G), Mem (((strS ltr w).F A).tensor (s.obj Rs))
      ((s.obj Rs).tensor ((strS ltr s.out).F A)) (Nc A.X)) ∧
    ∀ {Y₀ Y₁ Z : C} (g : Y₀ ⟶ Z ⊗ Y₁),
      s.map Rs ▷ Y₀ ≫ (α_ _ _ _).hom ≫ (s.obj Rs).X ◁ (strS ltr s.out).wrapO Z g ≫ (α_ _ _ _).inv ≫
          d.adjoint (Nc Z) ▷ ((strS ltr s.out).V ⊗ Y₁) =
        ((Rs.κ s.r s.h : ℝ) : ℂ) • ((strS ltr w).wrapO Z g ≫ _ ◁ (s.map Rs ▷ Y₁ ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv)

/-- The map `N` of a step at the front. -/
def frontNc (r : Rule Φ.n) (h : r.Legal Φ) (q : List (GLetter Φ.n)) (Z : C) :
    ((strS ltr (r.lhs Φ ++ q)).V ⊗ (Z ⊗ (strS ltr (r.lhs Φ ++ q)).Vb)) ⊗
        (GStrand.unit (genWordCat d G)).V ⊗ ((Rs.B r h).X ⊗ (GStrand.unit (genWordCat d G)).Vb) ⟶
      ((GStrand.unit (genWordCat d G)).V ⊗ ((Rs.B r h).X ⊗ (GStrand.unit (genWordCat d G)).Vb)) ⊗
        ((strS ltr (r.rhs ++ q)).V ⊗ (Z ⊗ (strS ltr (r.rhs ++ q)).Vb)) :=
  (ζw ltr (r.lhs Φ) q Z ⊗ₘ GStrand.uU (Rs.B r h).X) ≫
    (Rs.rd r h).N ((strS ltr q).V ⊗ (Z ⊗ (strS ltr q).Vb)) ≫
      (d.adjoint (GStrand.uU (Rs.B r h).X) ⊗ₘ d.adjoint (ζw ltr r.rhs q Z))

/-- The adjoint of a sandwiched map is the sandwich of the adjoints in reverse order. -/
theorem adj_sandwich {A A' B B' X X' Y Y' : C} (a : A ⟶ A') (b : B ⟶ B') (N : A' ⊗ B' ⟶ X ⊗ Y) (c : X ⟶ X')
    (e : Y ⟶ Y') : d.adjoint ((a ⊗ₘ b) ≫ N ≫ (c ⊗ₘ e)) =
      d.adjoint c ▷ _ ≫ _ ◁ d.adjoint e ≫ d.adjoint N ≫ d.adjoint a ▷ _ ≫ _ ◁ d.adjoint b := by
  rw [d.adjoint_comp, d.adjoint_comp, adjoint_tensorHom, adjoint_tensorHom, tensorHom_def, tensorHom_def]
  simp only [Category.assoc]

/-- **A step at the front commutes with wraps.** -/
theorem slideComm_front (hN : Rs.NChecks) (r : Rule Φ.n) (h : r.Legal Φ) (q : List (GLetter Φ.n)) :
    (StepD.front r h q).HasSlideComm Rs := by
  refine ⟨frontNc Rs r h q, fun A => ?_, fun {Y₀ Y₁ Z} g => ?_⟩
  · exact ((mem_ζw ltr _ q A).tensor (Pres.mem_ofUnitary (Rs.B r h) (GStrand.uU _) (GStrand.uU_u _)
      (GStrand.uU_u' _))).comp ((RuleD.NMem.all (Rs.rd r h) (hN r h).1 (hN r h).2 ((strS ltr q).F A)).comp
      ((Pres.mem_ofUnitary_adjoint (Rs.B r h) (GStrand.uU _) (GStrand.uU_u _) (GStrand.uU_u' _)).tensor
        (mem_ζw ltr _ q A).adjoint))
  · rw [StepD.map_front']
    exact cl_front_gen (splitE ltr (r.lhs Φ) q) (splitS ltr r.rhs q).e.inv (Rs.R r h)
      (d.adjoint (GStrand.uU (Rs.B r h).X)) (d.adjoint (d.adjoint (GStrand.uU (Rs.B r h).X)))
      (by rw [d.adjoint_adjoint]; exact GStrand.uU_u' _)
      ((strS ltr (r.lhs Φ)).wrapO _ ((strS ltr q).wrapO Z g)) ((strS ltr r.rhs).wrapO _ ((strS ltr q).wrapO Z g))
      ((strS ltr (r.lhs Φ ++ q)).wrapO Z g) ((strS ltr (r.rhs ++ q)).wrapO Z g)
      (d.adjoint (ζw ltr (r.lhs Φ) q Z)) (d.adjoint (ζw ltr r.rhs q Z)) (d.adjoint (d.adjoint (ζw ltr r.rhs q Z)))
      (by rw [d.adjoint_adjoint]; exact ζw_u' ltr _ q Z)
      (d.adjoint ((Rs.rd r h).N ((strS ltr q).V ⊗ (Z ⊗ (strS ltr q).Vb)))) _ _
      (adj_sandwich _ _ _ _ _)
      (wrapO_split_r ltr _ q g) (wrapO_split_l ltr _ q g) ((Rs.rd r h).front_wrap ((strS ltr q).wrapO Z g))

/-- The adjoint of a scaled composite of the stated form is the scaled reversed composite of the
    adjoints. -/
theorem adj_cons_form {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ V' Vb' : C} (c : ℝ) (a : X₁ ⟶ X₂) (b : X₃ ⟶ X₄)
    (M : X₂ ⊗ X₄ ⟶ V' ⊗ (X₅ ⊗ Vb')) (n : X₅ ⟶ X₆) (M' : V' ⊗ (X₆ ⊗ Vb') ⟶ X₇ ⊗ X₈) (a' : X₇ ⟶ X₉)
    (b' : X₈ ⟶ X₁₀) :
    d.adjoint (((c : ℂ))⁻¹ • ((a ⊗ₘ b) ≫ M ≫ V' ◁ (n ▷ Vb') ≫ M' ≫ (a' ⊗ₘ b'))) =
      ((c : ℂ))⁻¹ • ((d.adjoint a' ⊗ₘ d.adjoint b') ≫ d.adjoint M' ≫ V' ◁ (d.adjoint n ▷ Vb') ≫
        d.adjoint M ≫ (d.adjoint a ⊗ₘ d.adjoint b)) := by
  rw [map_smulₛₗ, map_inv₀, Complex.conj_ofReal]
  simp only [d.adjoint_comp, adjoint_tensorHom, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, Category.assoc]

/-- The map `N` of a step after a letter. -/
def consNc (a : GLetter Φ.n) {x : List (GLetter Φ.n)} (s : StepD Φ x)
    (Nc : ∀ Z : C, ((strS ltr x).V ⊗ (Z ⊗ (strS ltr x).Vb)) ⊗ (s.obj Rs).X ⟶
      (s.obj Rs).X ⊗ ((strS ltr s.out).V ⊗ (Z ⊗ (strS ltr s.out).Vb))) (Z : C) :
    ((strS ltr (a :: x)).V ⊗ (Z ⊗ (strS ltr (a :: x)).Vb)) ⊗ ((s.cons a).obj Rs).X ⟶
      ((s.cons a).obj Rs).X ⊗ ((strS ltr (s.cons a).out).V ⊗ (Z ⊗ (strS ltr (s.cons a).out).Vb)) :=
  (((GStrand.letter (ltr a)).lam : ℂ))⁻¹ •
    (((GStrand.letter (ltr a)).eP (strS ltr x) Z ⊗ₘ
        (GStrand.letter (ltr a)).eP (strS ltr s.p) (Rs.B s.r s.h).X) ≫
      muE (GStrand.letter (ltr a)).ev _ _ ≫ (GStrand.letter (ltr a)).V ◁ (Nc Z ▷ (GStrand.letter (ltr a)).Vb) ≫
        d.adjoint (muE (GStrand.letter (ltr a)).ev _ _) ≫
          (d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr s.p) (Rs.B s.r s.h).X) ⊗ₘ
            d.adjoint ((GStrand.letter (ltr a)).eP (strS ltr s.out) Z)))

/-- **A step after a letter commutes with wraps.** -/
theorem slideComm_cons (a : GLetter Φ.n) {x : List (GLetter Φ.n)} (s : StepD Φ x) (ih : s.HasSlideComm Rs) :
    (s.cons a).HasSlideComm Rs := by
  obtain ⟨Nc, hM, hE⟩ := ih
  refine ⟨consNc Rs a s Nc, fun A => ?_, fun {Y₀ Y₁ Z} g => ?_⟩
  · exact Mem.smul _ (((Pres.mem_ofUnitary _ _ (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _)).tensor
      (Pres.mem_ofUnitary _ _ (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _))).comp
      (((GStrand.letter (ltr a)).mem_mu _ _).comp (((GStrand.letter (ltr a)).mem_wrap (hM A)).comp
        (((GStrand.letter (ltr a)).mem_mu _ _).adjoint.comp
          ((Pres.mem_ofUnitary_adjoint _ _ (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _)).tensor
            (Pres.mem_ofUnitary_adjoint _ _ (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _)))))))
  · rw [StepD.map_cons]
    erw [GStrand.wrapO_prod, GStrand.wrapO_prod]
    exact cl_cons_gen (GStrand.letter (ltr a)) (s.map Rs) ((strS ltr x).wrapO Z g)
      ((strS ltr s.out).wrapO Z g) (d.adjoint (Nc Z)) _ (hE g)
      ((GStrand.letter (ltr a)).eP (strS ltr s.p) (Rs.B s.r s.h).X) (GStrand.eProgram_u' _ _ _)
      ((GStrand.letter (ltr a)).eP (strS ltr x) Z) ((GStrand.letter (ltr a)).eP (strS ltr s.out) Z)
      (GStrand.eProgram_u' _ _ _) _ _ (d.adjoint_adjoint _) _ (d.adjoint_adjoint _) _ (d.adjoint_adjoint _)
      (adj_cons_form _ _ _ _ _ _ _ _)

/-- **Every step commutes with wraps up to the check of the rule** (Section 44: the check acts by the mate
identity, and the prefixes wrap this map). -/
theorem StepD.slideComm (hN : Rs.NChecks) {w : List (GLetter Φ.n)} (s : StepD Φ w) : s.HasSlideComm Rs := by
  obtain ⟨p, q, r, h, rfl⟩ := s
  induction p with
  | nil => exact slideComm_front Rs hN r h q
  | cons a p ih => exact slideComm_cons Rs a ⟨p, q, r, h, rfl⟩ ih

section Shapes2

variable {V₀ V₁ V₂ O₁ O₂ F₀ F₁ F₂ Y₀ Y₁ : C}

/-- The commutation is kept by composing reductions. -/
theorem cl_comp_gen (ms : V₀ ⟶ O₁ ⊗ V₁) (mr : V₁ ⟶ O₂ ⊗ V₂) (W₀ : V₀ ⊗ Y₀ ⟶ F₀ ⊗ (V₀ ⊗ Y₁))
    (W₁ : V₁ ⊗ Y₀ ⟶ F₁ ⊗ (V₁ ⊗ Y₁)) (W₂ : V₂ ⊗ Y₀ ⟶ F₂ ⊗ (V₂ ⊗ Y₁)) (Ns : O₁ ⊗ F₁ ⟶ F₀ ⊗ O₁)
    (Nr : O₂ ⊗ F₂ ⟶ F₁ ⊗ O₂) (ks kr : ℂ)
    (hs : ms ▷ Y₀ ≫ (α_ _ _ _).hom ≫ O₁ ◁ W₁ ≫ (α_ _ _ _).inv ≫ Ns ▷ (V₁ ⊗ Y₁) =
      ks • (W₀ ≫ F₀ ◁ (ms ▷ Y₁ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv))
    (hr : mr ▷ Y₀ ≫ (α_ _ _ _).hom ≫ O₂ ◁ W₂ ≫ (α_ _ _ _).inv ≫ Nr ▷ (V₂ ⊗ Y₁) =
      kr • (W₁ ≫ F₁ ◁ (mr ▷ Y₁ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)) :
    (ms ≫ O₁ ◁ mr ≫ (α_ _ _ _).inv) ▷ Y₀ ≫ (α_ _ _ _).hom ≫ (O₁ ⊗ O₂) ◁ W₂ ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).hom ≫ O₁ ◁ Nr ≫ (α_ _ _ _).inv ≫ Ns ▷ O₂ ≫ (α_ _ _ _).hom) ▷ (V₂ ⊗ Y₁) =
      (ks * kr) • (W₀ ≫ F₀ ◁ ((ms ≫ O₁ ◁ mr ≫ (α_ _ _ _).inv) ▷ Y₁ ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv) := by
  have e1 : (ms ≫ O₁ ◁ mr ≫ (α_ _ _ _).inv) ▷ Y₀ ≫ (α_ _ _ _).hom ≫ (O₁ ⊗ O₂) ◁ W₂ ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).hom ≫ O₁ ◁ Nr ≫ (α_ _ _ _).inv ≫ Ns ▷ O₂ ≫ (α_ _ _ _).hom) ▷ (V₂ ⊗ Y₁) =
      𝟙 _ ⊗≫ ms ▷ Y₀ ⊗≫ O₁ ◁ (mr ▷ Y₀ ≫ (α_ _ _ _).hom ≫ O₂ ◁ W₂ ≫ (α_ _ _ _).inv ≫ Nr ▷ (V₂ ⊗ Y₁)) ⊗≫
        Ns ▷ (O₂ ⊗ (V₂ ⊗ Y₁)) ⊗≫ 𝟙 ((F₀ ⊗ (O₁ ⊗ O₂)) ⊗ (V₂ ⊗ Y₁)) := by
    monoidal
  rw [e1, hr]
  simp only [MonoidalLinear.whiskerLeft_smul, monoidalComp, Linear.smul_comp, Linear.comp_smul]
  rw [mul_comm, ← smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have e2 : 𝟙 (V₀ ⊗ Y₀) ≫ ⊗𝟙.hom ≫ ms ▷ Y₀ ≫ ⊗𝟙.hom ≫ O₁ ◁ (W₁ ≫ F₁ ◁ (mr ▷ Y₁ ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv) ≫ ⊗𝟙.hom ≫ Ns ▷ (O₂ ⊗ (V₂ ⊗ Y₁)) ≫ ⊗𝟙.hom ≫ 𝟙 _ =
      𝟙 _ ⊗≫ ms ▷ Y₀ ⊗≫ O₁ ◁ W₁ ⊗≫ ((O₁ ⊗ F₁) ◁ (mr ▷ Y₁ ≫ (α_ _ _ _).hom) ≫
        Ns ▷ (O₂ ⊗ (V₂ ⊗ Y₁))) ⊗≫ 𝟙 ((F₀ ⊗ (O₁ ⊗ O₂)) ⊗ (V₂ ⊗ Y₁)) := by
    monoidal
  rw [e2, whisker_exchange]
  have e3 : 𝟙 _ ⊗≫ ms ▷ Y₀ ⊗≫ O₁ ◁ W₁ ⊗≫ (Ns ▷ (V₁ ⊗ Y₁) ≫ (F₀ ⊗ O₁) ◁ (mr ▷ Y₁ ≫ (α_ _ _ _).hom)) ⊗≫
        𝟙 ((F₀ ⊗ (O₁ ⊗ O₂)) ⊗ (V₂ ⊗ Y₁)) =
      (ms ▷ Y₀ ≫ (α_ _ _ _).hom ≫ O₁ ◁ W₁ ≫ (α_ _ _ _).inv ≫ Ns ▷ (V₁ ⊗ Y₁)) ≫
        (F₀ ⊗ O₁) ◁ (mr ▷ Y₁ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).hom ≫ F₀ ◁ (α_ _ _ _).inv ≫
          (α_ _ _ _).inv := by
    monoidal
  rw [e3, hs, Linear.smul_comp]
  congr 1
  monoidal

end Shapes2

/-- The product of the scalars `κ_r` of the steps of a reduction. -/
def SPath.kap : {w : List (GLetter Φ.n)} → SPath Φ w → ℝ
  | _, SPath.done _ => 1
  | _, SPath.step s rest => Rs.κ s.r s.h * SPath.kap rest

/-- **A reduction commutes with wraps up to the rule maps.** -/
def SPath.HasSlideComm {w : List (GLetter Φ.n)} (P : SPath Φ w) : Prop :=
  ∃ Nc : ∀ Z : C, ((strS ltr w).V ⊗ (Z ⊗ (strS ltr w).Vb)) ⊗ (P.obj Rs).X ⟶
      (P.obj Rs).X ⊗ ((strS ltr P.last).V ⊗ (Z ⊗ (strS ltr P.last).Vb)),
    (∀ A : PObj (genWordCat d G), Mem (((strS ltr w).F A).tensor (P.obj Rs))
      ((P.obj Rs).tensor ((strS ltr P.last).F A)) (Nc A.X)) ∧
    ∀ {Y₀ Y₁ Z : C} (g : Y₀ ⟶ Z ⊗ Y₁),
      P.map Rs ▷ Y₀ ≫ (α_ _ _ _).hom ≫ (P.obj Rs).X ◁ (strS ltr P.last).wrapO Z g ≫ (α_ _ _ _).inv ≫
          d.adjoint (Nc Z) ▷ ((strS ltr P.last).V ⊗ Y₁) =
        ((P.kap Rs : ℝ) : ℂ) • ((strS ltr w).wrapO Z g ≫ _ ◁ (P.map Rs ▷ Y₁ ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv)

/-- **Every reduction commutes with wraps up to the rule maps.** -/
theorem SPath.slideComm (hN : Rs.NChecks) : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w), P.HasSlideComm Rs
  | _, SPath.done w => by
    refine ⟨fun Z => (ρ_ _).hom ≫ (λ_ _).inv, fun A => ?_, fun {Y₀ Y₁ Z} g => ?_⟩
    · refine (Mem.rightUnitor _).comp ?_
      rw [← d.adjoint_leftUnitor]
      exact (Mem.leftUnitor _).adjoint
    · show (λ_ _).inv ▷ Y₀ ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ (strS ltr w).wrapO Z g ≫ (α_ _ _ _).inv ≫
        d.adjoint ((ρ_ _).hom ≫ (λ_ _).inv) ▷ ((strS ltr w).V ⊗ Y₁) =
        ((1 : ℝ) : ℂ) • ((strS ltr w).wrapO Z g ≫ _ ◁ ((λ_ _).inv ▷ Y₁ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)
      rw [d.adjoint_comp, adjoint_leftUnitor_inv, d.adjoint_rightUnitor, Complex.ofReal_one, one_smul]
      monoidal
  | _, SPath.step s rest => by
    obtain ⟨Ns, hMs, hs⟩ := s.slideComm Rs hN
    obtain ⟨Nr, hMr, hr⟩ := SPath.slideComm hN rest
    refine ⟨fun Z => (α_ _ _ _).inv ≫ Ns Z ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ Nr Z ≫ (α_ _ _ _).inv,
      fun A => ?_, fun {Y₀ Y₁ Z} g => ?_⟩
    · exact (Grading.Mem.assoc_inv _ _ _).comp ((Grading.Mem.whiskerRight' (hMs A)).comp ((Mem.assoc _ _ _).comp
        ((Grading.Mem.whiskerLeft' (hMr A)).comp (Grading.Mem.assoc_inv _ _ _))))
    · have e : d.adjoint ((α_ _ _ _).inv ≫ Ns Z ▷ (rest.obj Rs).X ≫ (α_ _ _ _).hom ≫
          (s.obj Rs).X ◁ Nr Z ≫ (α_ _ _ _).inv) = (α_ _ _ _).hom ≫ (s.obj Rs).X ◁ d.adjoint (Nr Z) ≫
          (α_ _ _ _).inv ≫ d.adjoint (Ns Z) ▷ (rest.obj Rs).X ≫ (α_ _ _ _).hom := by
        simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
          adjoint_assoc_inv, Category.assoc]
      have h := cl_comp_gen (s.map Rs) (rest.map Rs) ((strS ltr _).wrapO Z g) ((strS ltr s.out).wrapO Z g)
        ((strS ltr rest.last).wrapO Z g) (d.adjoint (Ns Z)) (d.adjoint (Nr Z)) _ _ (hs g) (hr g)
      rw [← e] at h
      refine h.trans ?_
      congr 1
      show _ = ((Rs.κ s.r s.h * rest.kap Rs : ℝ) : ℂ)
      push_cast
      rfl

end SymPlGH.Decision.Spaces.Graded
