module

public import SymPlGH.Decision.Spaces.Graded.GStrand

/-!
# Admissible maps at a strand

Section 44, the allowed maps and their closure, at a strand `S` (`GStrand`). A map
`f : A V → B V` between a presented object followed by the strand and another presented object followed by the
strand is bent along the strand by its cup (`GStrand.bend`: `(f 1_{V̄})(1_A c) : A → B (V V̄)`), and it is
admissible when the bent map belongs to `T` (`GStrand.Adm`), with `V V̄` presented through the wrap of the unit
(`GStrand.pv`). Only the strand is bent; the presented objects are not, so no duals of `T`-objects are needed.

Admissible maps contain the identities and are closed under linear combinations, composition, adjoints and
composition with maps of `T` (`Adm.id`, `Adm.comp`, `Adm.adjoint`, `Adm.add`, `Adm.smul`, `Adm.pre`, `Adm.post`):
by the snakes, `[g][f]` contracted at the join is `[gf]` and `[f^*] = ([f]^* 1_{X Ȳ}) c_{Y X̄}`.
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

variable (S : GStrand T)

/-- Whiskering the inverse left unitor of `V̄` is an isometry. -/
theorem lu_u (X : C) : X ◁ (λ_ S.Vb).inv ≫ d.adjoint (X ◁ (λ_ S.Vb).inv) = 𝟙 _ := by
  simp [d.adjoint_whiskerLeft, adjoint_leftUnitor_inv]

/-- Whiskering the inverse left unitor of `V̄` is a coisometry. -/
theorem lu_u' (X : C) : d.adjoint (X ◁ (λ_ S.Vb).inv) ≫ X ◁ (λ_ S.Vb).inv = 𝟙 _ := by
  simp [d.adjoint_whiskerLeft, adjoint_leftUnitor_inv]

/-- The strand followed by its conjugate, presented through the wrap of the unit. -/
@[reducible] def pv : PObj T :=
  (Pres.ofUnitary (S.F (ofWord T .empty)) (S.V ◁ (λ_ S.Vb).inv) (S.lu_u S.V) (S.lu_u' S.V)).obj

/-- **Bending along the strand** (the admissibility test). -/
def bend {A B : C} (f : A ⊗ S.V ⟶ B ⊗ S.V) : A ⟶ B ⊗ (S.V ⊗ S.Vb) :=
  (ρ_ A).inv ≫ A ◁ S.c ≫ (α_ A S.V S.Vb).inv ≫ f ▷ S.Vb ≫ (α_ B S.V S.Vb).hom

/-- **Admissible maps at a strand** (the admissibility test): the bent map belongs to `T`. -/
def Adm {A B : PObj T} (f : A.X ⊗ S.V ⟶ B.X ⊗ S.V) : Prop := Mem A (B.tensor S.pv) (S.bend f)

/-- The contraction of the middle pair of `(V V̄)(V V̄)`. -/
def contr : (S.V ⊗ S.Vb) ⊗ (S.V ⊗ S.Vb) ⟶ S.V ⊗ S.Vb :=
  (α_ _ _ _).hom ≫ S.V ◁ ((α_ _ _ _).inv ≫ S.ev ▷ S.Vb ≫ (λ_ _).hom)

/-- The cup of the strand is a map of the presented objects. -/
theorem mem_cup : Mem (ofWord T .empty) S.pv S.c :=
  Mem.conj S.mem_c (Pres.mem_ofUnitary_adjoint _ _ _ _) (Mem.id _)
    (by simp [d.adjoint_whiskerLeft, adjoint_leftUnitor_inv])

/-- The contraction of the strand is a map of the presented objects. -/
theorem mem_contr : Mem (S.pv.tensor S.pv) S.pv S.contr :=
  Mem.conj ((Pres.mem_ofUnitary _ _ _ _).tensor (Pres.mem_ofUnitary _ _ _ _))
    (Pres.mem_ofUnitary_adjoint _ _ _ _)
    ((S.mem_mu _ _).comp (S.mem_wrap (Mem.leftUnitor (ofWord T .empty))))
    (by
      simp only [d.adjoint_whiskerLeft, adjoint_leftUnitor_inv]
      unfold contr muE kapE
      monoidal)

/-- Bending a composite is the composite of the bends followed by the contraction. -/
theorem bend_comp {A B E : C} (f : A ⊗ S.V ⟶ B ⊗ S.V) (g : B ⊗ S.V ⟶ E ⊗ S.V) :
    S.bend (f ≫ g) = S.bend f ≫ S.bend g ▷ (S.V ⊗ S.Vb) ≫ (α_ E _ _).hom ≫ E ◁ S.contr := by
  have Sn := snake_through (Q := S.Vb) S.c S.ev S.snake g
  have hR : S.bend f ≫ S.bend g ▷ (S.V ⊗ S.Vb) ≫ (α_ E _ _).hom ≫ E ◁ S.contr =
      𝟙 _ ⊗≫ A ◁ S.c ⊗≫ f ▷ S.Vb ⊗≫
        (((ρ_ B).inv ≫ B ◁ S.c ≫ (α_ B S.V S.Vb).inv ≫ g ▷ S.Vb) ▷ (S.V ⊗ S.Vb) ≫
          (α_ (E ⊗ S.V) S.Vb (S.V ⊗ S.Vb)).hom ≫
            (E ⊗ S.V) ◁ ((α_ S.Vb S.V S.Vb).inv ≫ S.ev ▷ S.Vb ≫ (λ_ _).hom)) ⊗≫ 𝟙 _ := by
    unfold bend contr; monoidal
  rw [hR, Sn]
  unfold bend
  monoidal

/-- Bending an identity is the cup. -/
theorem bend_id (A : C) : S.bend (𝟙 (A ⊗ S.V)) = (ρ_ A).inv ≫ A ◁ S.c := by
  unfold bend; simp

/-- Bending is additive. -/
theorem bend_add {A B : C} (f g : A ⊗ S.V ⟶ B ⊗ S.V) : S.bend (f + g) = S.bend f + S.bend g := by
  simp [bend, MonoidalPreadditive.add_whiskerRight]

/-- Bending commutes with scalar multiplication. -/
theorem bend_smul {A B : C} (a : ℂ) (f : A ⊗ S.V ⟶ B ⊗ S.V) : S.bend (a • f) = a • S.bend f := by
  simp [bend, MonoidalLinear.smul_whiskerRight]

/-- Bending commutes with precomposition. -/
theorem bend_pre {A A' B : C} (h : A' ⟶ A) (f : A ⊗ S.V ⟶ B ⊗ S.V) :
    S.bend (h ▷ S.V ≫ f) = h ≫ S.bend f := by
  unfold bend
  simp only [comp_whiskerRight, Category.assoc, associator_inv_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- Bending commutes with postcomposition. -/
theorem bend_post {A B B' : C} (f : A ⊗ S.V ⟶ B ⊗ S.V) (k : B ⟶ B') :
    S.bend (f ≫ k ▷ S.V) = S.bend f ≫ k ▷ (S.V ⊗ S.Vb) := by
  unfold bend
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left]

/-- The adjoint cup and evaluation satisfy the snake identity. -/
theorem snake' : (ρ_ S.V).inv ≫ S.V ◁ d.adjoint S.ev ≫ (α_ _ _ _).inv ≫ d.adjoint S.c ▷ S.V ≫
    (λ_ S.V).hom = 𝟙 _ := by
  have h := congrArg d.adjoint S.snake
  simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    d.adjoint_leftUnitor, adjoint_leftUnitor_inv, adjoint_rightUnitor_inv, d.adjoint_rightUnitor,
    d.adjoint_id, Category.assoc] using h

/-- **Adjoints of bent maps** (Section 44). -/
theorem bend_adjoint {A B : C} (f : A ⊗ S.V ⟶ B ⊗ S.V) :
    S.bend (d.adjoint f) = (ρ_ B).inv ≫ B ◁ (S.c ≫ d.adjoint S.contr) ≫ (α_ B _ _).inv ≫
      d.adjoint (S.bend f) ▷ (S.V ⊗ S.Vb) := by
  have Tt := snake_through' (X := B) (Y := A) S.c S.ev S.snake' (d.adjoint f)
  have hR : (ρ_ B).inv ≫ B ◁ (S.c ≫ d.adjoint S.contr) ≫ (α_ B _ _).inv ≫
      d.adjoint (S.bend f) ▷ (S.V ⊗ S.Vb) =
      𝟙 _ ⊗≫ B ◁ S.c ⊗≫
        ((B ◁ ((ρ_ S.V).inv ≫ S.V ◁ d.adjoint S.ev) ≫ (α_ B S.V (S.Vb ⊗ S.V)).inv ≫
          d.adjoint f ▷ (S.Vb ⊗ S.V) ≫ (α_ A S.V (S.Vb ⊗ S.V)).hom ≫
            A ◁ ((α_ S.V S.Vb S.V).inv ≫ d.adjoint S.c ▷ S.V ≫ (λ_ S.V).hom)) ▷ S.Vb) ⊗≫ 𝟙 _ := by
    unfold bend contr
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv, d.adjoint_leftUnitor, adjoint_rightUnitor_inv]
    monoidal
  rw [hR, Tt]
  unfold bend
  monoidal

/-- The inverse right unitor is a map of the presented objects. -/
theorem mem_rho_inv (A : PObj T) : Mem A (A.tensor (ofWord T .empty)) (ρ_ A.X).inv := by
  rw [← d.adjoint_rightUnitor]; exact (Mem.rightUnitor A).adjoint

namespace Adm

variable {S} {A B E : PObj T}

/-- Admissible maps are closed under addition. -/
theorem add {f g : A.X ⊗ S.V ⟶ B.X ⊗ S.V} (hf : S.Adm f) (hg : S.Adm g) : S.Adm (f + g) := by
  unfold Adm at *; rw [bend_add]; exact hf.add hg

/-- Admissible maps are closed under scalar multiplication. -/
theorem smul (a : ℂ) {f : A.X ⊗ S.V ⟶ B.X ⊗ S.V} (hf : S.Adm f) : S.Adm (a • f) := by
  unfold Adm at *; rw [bend_smul]; exact hf.smul a

/-- The zero map is admissible. -/
theorem zero : S.Adm (0 : A.X ⊗ S.V ⟶ B.X ⊗ S.V) := by
  unfold Adm; rw [show S.bend (0 : A.X ⊗ S.V ⟶ B.X ⊗ S.V) = 0 by simp [bend]]; exact Mem.zero

/-- Identities are admissible. -/
theorem id (A : PObj T) : S.Adm (𝟙 (A.X ⊗ S.V)) := by
  unfold Adm; rw [bend_id]
  exact (mem_rho_inv A).comp (Grading.Mem.whiskerLeft' S.mem_cup)

/-- **Composition of admissible maps** (for Lemma 44.1). -/
theorem comp {f : A.X ⊗ S.V ⟶ B.X ⊗ S.V} {g : B.X ⊗ S.V ⟶ E.X ⊗ S.V} (hf : S.Adm f)
    (hg : S.Adm g) : S.Adm (f ≫ g) := by
  unfold Adm at *
  rw [bend_comp]
  exact hf.comp ((Grading.Mem.whiskerRight' hg).comp ((Mem.assoc _ _ _).comp
    (Grading.Mem.whiskerLeft' S.mem_contr)))

/-- Admissible maps are closed under precomposition with maps of presented objects. -/
theorem pre {A' : PObj T} {h : A'.X ⟶ A.X} (hh : Mem A' A h) {f : A.X ⊗ S.V ⟶ B.X ⊗ S.V}
    (hf : S.Adm f) : S.Adm (h ▷ S.V ≫ f) := by
  unfold Adm at *; rw [bend_pre]; exact hh.comp hf

/-- Admissible maps are closed under postcomposition with maps of presented objects. -/
theorem post {B' : PObj T} {k : B.X ⟶ B'.X} (hk : Mem B B' k) {f : A.X ⊗ S.V ⟶ B.X ⊗ S.V}
    (hf : S.Adm f) : S.Adm (f ≫ k ▷ S.V) := by
  unfold Adm at *; rw [bend_post]; exact hf.comp (Grading.Mem.whiskerRight' hk)

/-- **Adjoints of admissible maps** (Section 44). -/
theorem adjoint {f : A.X ⊗ S.V ⟶ B.X ⊗ S.V} (hf : S.Adm f) : S.Adm (d.adjoint f) := by
  unfold Adm at *
  rw [bend_adjoint]
  exact (mem_rho_inv B).comp ((Grading.Mem.whiskerLeft' (S.mem_cup.comp S.mem_contr.adjoint)).comp
    ((Grading.Mem.assoc_inv _ _ _).comp (Grading.Mem.whiskerRight' hf.adjoint)))

end Adm

end GStrand

end SymPlGH.Decision.Spaces.Graded
