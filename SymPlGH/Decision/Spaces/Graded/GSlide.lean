module

public import SymPlGH.Decision.Spaces.Graded.GAdm

/-!
# Slides and the tensor closure of admissible maps

Section 44: `A` may be slid to the left of `s` by the isometry
`s A → F_s(A) s`, `λ_s^{-1/2}(1_{sA} d_s)` (`GStrand.slide`, an isometry up to `λ`: `slide_iso`), and the
tensor closure: adding the same prefix to both words wraps the vector with its cup, using the wraps and the
`T` factors, and adding a suffix inserts its cup at the innermost gap; this also proves tensor closure by
factoring a horizontal product into these two operations.

For admissible `φ : A V → B V` at a strand `S` and `ψ : A' V' → B' V'` at a strand `S'`, the horizontal product
`φ ψ : (A V)(A' V') → (B V)(B' V')`, with `A'` and `B'` slid to the left of `V`, is a map
`(A F(A'))(V V') → (B F(B'))(V V')` (`tensSl`), and it is admissible at the product strand (`Adm.tensSl`). The
proof computes its bent map (`bend_tensSl`): the bent `φ`, the contraction of its conjugate with the wrap of `A'`
(the left action of the wraps), the wrap of the bent `ψ`, and the insertion of the second cup between `B'` and the
string (the adjoint of the comparison of the wraps). The two sides agree by the second snake on the
left and by the first
snake on the right.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {τ : Type} {L : τ → C} {T : WordCat L d}

open PObj

namespace GStrand

variable (S S' : GStrand T)

/-- **The slide** (the slide isometry): `V A → F(A) V`, inserting the second cup `d = ev^†` on the right. -/
def slide (A : C) : S.V ⊗ A ⟶ (S.V ⊗ (A ⊗ S.Vb)) ⊗ S.V :=
  (ρ_ _).inv ≫ (S.V ⊗ A) ◁ d.adjoint S.ev ≫ (α_ _ _ _).hom ≫ S.V ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv

/-- The adjoint of the slide of a strand is the listed composite with the evaluation. -/
theorem adjoint_slide (A : C) : d.adjoint (S.slide A) =
    (α_ _ _ _).hom ≫ S.V ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (S.V ⊗ A) ◁ S.ev ≫ (ρ_ _).hom := by
  simp [slide, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator, adjoint_assoc_inv,
    adjoint_rightUnitor_inv, d.adjoint_adjoint]

/-- The slide is an isometry up to `λ`. -/
theorem slide_iso (A : C) : S.slide A ≫ d.adjoint (S.slide A) = (S.lam : ℂ) • 𝟙 _ := by
  rw [adjoint_slide]
  have e : S.slide A ≫ (α_ _ _ _).hom ≫ S.V ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (S.V ⊗ A) ◁ S.ev ≫
      (ρ_ _).hom = (ρ_ _).inv ≫ (S.V ⊗ A) ◁ (d.adjoint S.ev ≫ S.ev) ≫ (ρ_ _).hom := by
    unfold slide; monoidal
  rw [e, S.ev_iso]
  simp

/-- The left action of `V V̄` on a wrap: contraction of the middle pair. -/
def ellS (X : C) : (S.V ⊗ S.Vb) ⊗ (S.V ⊗ (X ⊗ S.Vb)) ⟶ S.V ⊗ (X ⊗ S.Vb) :=
  (α_ _ _ _).hom ≫ S.V ◁ ((α_ _ _ _).inv ≫ S.ev ▷ (X ⊗ S.Vb) ≫ (λ_ _).hom)

/-- The slide map of a strand is a member. -/
theorem mem_ellS (A : PObj T) : Mem (S.pv.tensor (S.F A)) (S.F A) (S.ellS A.X) :=
  Mem.conj (Grading.Mem.whiskerRight' (Pres.mem_ofUnitary _ _ _ _)) (Mem.id _)
    ((S.mem_mu (ofWord T .empty) A).comp (S.mem_wrap (Mem.leftUnitor A)))
    (by unfold ellS muE kapE; monoidal)

/-- The regrouping `V ((V' V̄') V̄) → (V V')(V̄' V̄)`. -/
def eQ : S.V ⊗ ((S'.V ⊗ S'.Vb) ⊗ S.Vb) ⟶ (S.V ⊗ S'.V) ⊗ (S'.Vb ⊗ S.Vb) :=
  S.V ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv

/-- The map `eQ` from the wrapped presentation of `S'` to the presentation of the product strand is
    a map of presented objects. -/
theorem mem_eQ : Mem (S.F S'.pv) (S.prod S').pv (S.eQ S') :=
  Mem.conj (S.mem_wrap (Pres.mem_ofUnitary _ _ _ _))
    (Pres.mem_ofUnitary_adjoint ((S.prod S').F (ofWord T .empty)) _ ((S.prod S').lu_u _)
      ((S.prod S').lu_u' _))
    (Pres.mem_ofUnitary_adjoint (S.F (S'.F (ofWord T .empty))) (eP S S' (ofWord T .empty).X)
      (eProgram_u S S' _) (eProgram_u' S S' _))
    (by
      simp only [d.adjoint_whiskerLeft, adjoint_leftUnitor_inv, adjoint_eP]
      unfold eQ
      monoidal)

/-- **The horizontal product of maps at two strands, slid into normal shape.** -/
def tensSl {A B A' B' : C} (φ : A ⊗ S.V ⟶ B ⊗ S.V) (ψ : A' ⊗ S'.V ⟶ B' ⊗ S'.V) :
    (A ⊗ (S.V ⊗ (A' ⊗ S.Vb))) ⊗ (S.V ⊗ S'.V) ⟶ (B ⊗ (S.V ⊗ (B' ⊗ S.Vb))) ⊗ (S.V ⊗ S'.V) :=
  (α_ _ _ _).hom ≫ A ◁ ((α_ _ _ _).inv ≫ d.adjoint (S.slide A') ▷ S'.V ≫ (α_ _ _ _).hom) ≫
    (α_ _ _ _).inv ≫ (φ ⊗ₘ ψ) ≫ (α_ _ _ _).hom ≫
      B ◁ ((α_ _ _ _).inv ≫ S.slide B' ▷ S'.V ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv

/-- The second snake through the nested cup of a product. -/
theorem snake2_prod :
    (ρ_ S.Vb).inv ≫ S.Vb ◁ (S.prod S').c ≫ (α_ S.Vb (S.V ⊗ S'.V) (S'.Vb ⊗ S.Vb)).inv ≫
      ((α_ S.Vb S.V S'.V).inv ≫ S.ev ▷ S'.V ≫ (λ_ S'.V).hom) ▷ (S'.Vb ⊗ S.Vb) =
    (λ_ S.Vb).inv ≫ S'.c ▷ S.Vb ≫ (α_ S'.V S'.Vb S.Vb).hom := by
  have h1 : (ρ_ S.Vb).inv ≫ S.Vb ◁ (S.prod S').c ≫ (α_ S.Vb (S.V ⊗ S'.V) (S'.Vb ⊗ S.Vb)).inv ≫
      ((α_ S.Vb S.V S'.V).inv ≫ S.ev ▷ S'.V ≫ (λ_ S'.V).hom) ▷ (S'.Vb ⊗ S.Vb) =
      𝟙 _ ⊗≫ S.Vb ◁ S.c ⊗≫ ((S.Vb ⊗ S.V) ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb) ≫
        S.ev ▷ ((S'.V ⊗ S'.Vb) ⊗ S.Vb)) ⊗≫ 𝟙 (S'.V ⊗ (S'.Vb ⊗ S.Vb)) := by
    unfold prod; monoidal
  rw [h1, whisker_exchange]
  have h2 : 𝟙 _ ⊗≫ S.Vb ◁ S.c ⊗≫ (S.ev ▷ S.Vb ≫ 𝟙_ C ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb)) ⊗≫ 𝟙 (S'.V ⊗ (S'.Vb ⊗ S.Vb)) =
      ((ρ_ S.Vb).inv ≫ S.Vb ◁ S.c ≫ (α_ _ _ _).inv ≫ S.ev ▷ S.Vb ≫ (λ_ S.Vb).hom) ⊗≫
        ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb) ⊗≫ 𝟙 (S'.V ⊗ (S'.Vb ⊗ S.Vb)) := by
    monoidal
  rw [h2, S.snake2]
  monoidal

/-- **The bent horizontal product** (Section 44, tensor closure). -/
theorem bend_tensSl {A B A' B' : C} (φ : A ⊗ S.V ⟶ B ⊗ S.V) (ψ : A' ⊗ S'.V ⟶ B' ⊗ S'.V) :
    (S.prod S').bend (S.tensSl S' φ ψ) =
      S.bend φ ▷ (S.V ⊗ (A' ⊗ S.Vb)) ≫ (α_ _ _ _).hom ≫
        B ◁ (S.ellS A' ≫ S.V ◁ (S'.bend ψ ▷ S.Vb) ≫ d.adjoint (muE S.ev B' (S'.V ⊗ S'.Vb))) ≫
          (α_ B _ _).inv ≫ (B ⊗ (S.V ⊗ (B' ⊗ S.Vb))) ◁ S.eQ S' := by
  have sn := S.snake2_prod S'
  have st := snake_through (Q := A' ⊗ S.Vb) S.c S.ev S.snake φ
  have L1 : (S.prod S').bend (S.tensSl S' φ ψ) =
      𝟙 (A ⊗ (S.V ⊗ (A' ⊗ S.Vb))) ⊗≫ (A ⊗ (S.V ⊗ A')) ◁ ((ρ_ S.Vb).inv ≫ S.Vb ◁ (S.prod S').c ≫
        (α_ S.Vb (S.V ⊗ S'.V) (S'.Vb ⊗ S.Vb)).inv ≫
        ((α_ S.Vb S.V S'.V).inv ≫ S.ev ▷ S'.V ≫ (λ_ S'.V).hom) ▷ (S'.Vb ⊗ S.Vb)) ⊗≫
      (φ ⊗ₘ ψ) ▷ (S'.Vb ⊗ S.Vb) ⊗≫
      ((B ⊗ (S.V ⊗ B')) ◁ d.adjoint S.ev) ▷ (S'.V ⊗ (S'.Vb ⊗ S.Vb)) ⊗≫
      𝟙 ((B ⊗ (S.V ⊗ (B' ⊗ S.Vb))) ⊗ ((S.V ⊗ S'.V) ⊗ (S'.Vb ⊗ S.Vb))) := by
    unfold bend tensSl
    simp only [adjoint_slide]
    unfold slide
    monoidal
  have L2 : 𝟙 (A ⊗ (S.V ⊗ (A' ⊗ S.Vb))) ⊗≫ (A ⊗ (S.V ⊗ A')) ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb ≫ (α_ S'.V S'.Vb S.Vb).hom) ⊗≫
      (φ ⊗ₘ ψ) ▷ (S'.Vb ⊗ S.Vb) ⊗≫
      ((B ⊗ (S.V ⊗ B')) ◁ d.adjoint S.ev) ▷ (S'.V ⊗ (S'.Vb ⊗ S.Vb)) ⊗≫
      𝟙 ((B ⊗ (S.V ⊗ (B' ⊗ S.Vb))) ⊗ ((S.V ⊗ S'.V) ⊗ (S'.Vb ⊗ S.Vb))) =
      𝟙 (A ⊗ (S.V ⊗ (A' ⊗ S.Vb))) ⊗≫ ((A ⊗ S.V) ◁ ((ρ_ A').inv ▷ S.Vb ≫ (A' ◁ S'.c) ▷ S.Vb) ≫
        φ ▷ ((A' ⊗ (S'.V ⊗ S'.Vb)) ⊗ S.Vb)) ⊗≫
      (B ⊗ S.V) ◁ (((α_ A' S'.V S'.Vb).inv ≫ ψ ▷ S'.Vb) ▷ S.Vb) ⊗≫
      ((B ⊗ (S.V ⊗ B')) ◁ d.adjoint S.ev) ▷ (S'.V ⊗ (S'.Vb ⊗ S.Vb)) ⊗≫
      𝟙 ((B ⊗ (S.V ⊗ (B' ⊗ S.Vb))) ⊗ ((S.V ⊗ S'.V) ⊗ (S'.Vb ⊗ S.Vb))) := by
    rw [tensorHom_def]
    monoidal
  have R1 : S.bend φ ▷ (S.V ⊗ (A' ⊗ S.Vb)) ≫ (α_ _ _ _).hom ≫
        B ◁ (S.ellS A' ≫ S.V ◁ (S'.bend ψ ▷ S.Vb) ≫ d.adjoint (muE S.ev B' (S'.V ⊗ S'.Vb))) ≫
          (α_ B _ _).inv ≫ (B ⊗ (S.V ⊗ (B' ⊗ S.Vb))) ◁ S.eQ S' =
      (((ρ_ A).inv ≫ A ◁ S.c ≫ (α_ A S.V S.Vb).inv ≫ φ ▷ S.Vb) ▷ (S.V ⊗ (A' ⊗ S.Vb)) ≫
        (α_ (B ⊗ S.V) S.Vb (S.V ⊗ (A' ⊗ S.Vb))).hom ≫
        (B ⊗ S.V) ◁ ((α_ S.Vb S.V (A' ⊗ S.Vb)).inv ≫ S.ev ▷ (A' ⊗ S.Vb) ≫ (λ_ (A' ⊗ S.Vb)).hom)) ⊗≫
      (B ⊗ S.V) ◁ ((ρ_ A').inv ▷ S.Vb ≫ (A' ◁ S'.c) ▷ S.Vb) ⊗≫
      (B ⊗ S.V) ◁ (((α_ A' S'.V S'.Vb).inv ≫ ψ ▷ S'.Vb) ▷ S.Vb) ⊗≫
      ((B ⊗ (S.V ⊗ B')) ◁ d.adjoint S.ev) ▷ (S'.V ⊗ (S'.Vb ⊗ S.Vb)) ⊗≫
      𝟙 ((B ⊗ (S.V ⊗ (B' ⊗ S.Vb))) ⊗ ((S.V ⊗ S'.V) ⊗ (S'.Vb ⊗ S.Vb))) := by
    unfold bend ellS muE kapE eQ
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv, d.adjoint_leftUnitor]
    monoidal
  rw [L1, sn, L2, whisker_exchange, R1, st]
  monoidal

/-- **Tensor closure of admissible maps** (for Lemma 44.1): the horizontal product of admissible maps at two
strands, slid into normal shape, is admissible at the product strand. -/
theorem Adm.tensSl {A B A' B' : PObj T} {φ : A.X ⊗ S.V ⟶ B.X ⊗ S.V} {ψ : A'.X ⊗ S'.V ⟶ B'.X ⊗ S'.V}
    (hφ : S.Adm φ) (hψ : S'.Adm ψ) :
    (S.prod S').Adm (A := A.tensor (S.F A')) (B := B.tensor (S.F B')) (S.tensSl S' φ ψ) := by
  unfold Adm at *
  rw [bend_tensSl]
  exact (Grading.Mem.whiskerRight' hφ).comp ((Mem.assoc _ _ _).comp
    ((Grading.Mem.whiskerLeft' ((S.mem_ellS A').comp ((S.mem_wrap hψ).comp
      (S.mem_mu B' S'.pv).adjoint))).comp
      ((Grading.Mem.assoc_inv _ _ _).comp (Grading.Mem.whiskerLeft' (S.mem_eQ S')))))

end GStrand

end SymPlGH.Decision.Spaces.Graded
