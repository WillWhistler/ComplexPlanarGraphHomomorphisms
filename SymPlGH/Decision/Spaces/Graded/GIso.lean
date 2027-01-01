module

public import SymPlGH.Decision.Spaces.Graded.GSlide

/-!
# Isomorphisms of strands

Section 44 (on products the cups are nested): the nested products of strands do not depend on the
bracketing. An isomorphism of strands (`SIso`) is a pair of unitaries `V ≅ V'`, `V̄ ≅ V̄'` carrying the cup to the
cup and the presented `V V̄` to the presented `V' V̄'` by a map of `T`. Admissibility is transported along it
(`SIso.adm`). The identity, composites, inverses, the product with a strand on the left (`SIso.prodLeft`), the
associativity of nested products (`SIso.assoc`) and the left unit (`SIso.unitL`) are isomorphisms of strands.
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
  {τ : Type} {L : τ → C} {T : WordCat L d}

open PObj

/-- **An isomorphism of strands.** -/
structure SIso (S S' : GStrand T) where
  e : S.V ≅ S'.V
  eb : S.Vb ≅ S'.Vb
  e_adj : d.adjoint e.hom = e.inv
  eb_adj : d.adjoint eb.hom = eb.inv
  c_comp : S.c ≫ (e.hom ⊗ₘ eb.hom) = S'.c
  pv_mem : Mem S.pv S'.pv (e.hom ⊗ₘ eb.hom)

namespace SIso

variable {S S' S'' : GStrand T}

/-- The inverse strand isomorphism tensor is a member. -/
theorem pv_mem' (σ : SIso S S') : Mem S'.pv S.pv (σ.e.inv ⊗ₘ σ.eb.inv) := by
  have h := σ.pv_mem.adjoint
  rwa [adjoint_tensorHom, σ.e_adj, σ.eb_adj] at h

/-- The bent transported map. -/
theorem bend_conj (σ : SIso S S') {A B : C} (f : A ⊗ S.V ⟶ B ⊗ S.V) :
    S'.bend (A ◁ σ.e.inv ≫ f ≫ B ◁ σ.e.hom) = S.bend f ≫ B ◁ (σ.e.hom ⊗ₘ σ.eb.hom) := by
  unfold GStrand.bend
  rw [← σ.c_comp]
  have h1 : (ρ_ A).inv ≫ A ◁ (S.c ≫ (σ.e.hom ⊗ₘ σ.eb.hom)) ≫ (α_ A S'.V S'.Vb).inv ≫
      (A ◁ σ.e.inv ≫ f ≫ B ◁ σ.e.hom) ▷ S'.Vb ≫ (α_ B S'.V S'.Vb).hom =
      𝟙 _ ⊗≫ A ◁ S.c ⊗≫ ((A ⊗ S.V) ◁ σ.eb.hom ≫ (A ◁ (σ.e.hom ≫ σ.e.inv) ≫ f) ▷ S'.Vb) ⊗≫
        (B ◁ σ.e.hom) ▷ S'.Vb ⊗≫ 𝟙 _ := by
    rw [tensorHom_def']; monoidal
  rw [h1, whisker_exchange, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, tensorHom_def']
  monoidal

/-- **Admissibility is transported along isomorphisms of strands.** -/
theorem adm (σ : SIso S S') {A B : PObj T} {f : A.X ⊗ S.V ⟶ B.X ⊗ S.V} (hf : S.Adm f) :
    S'.Adm (A.X ◁ σ.e.inv ≫ f ≫ B.X ◁ σ.e.hom) := by
  unfold GStrand.Adm at *
  rw [bend_conj]
  exact hf.comp (Grading.Mem.whiskerLeft' σ.pv_mem)

/-- The identity. -/
def refl (S : GStrand T) : SIso S S where
  e := Iso.refl _
  eb := Iso.refl _
  e_adj := by simp [d.adjoint_id]
  eb_adj := by simp [d.adjoint_id]
  c_comp := by simp
  pv_mem := by simpa using Mem.id S.pv

/-- The composite. -/
def trans (σ : SIso S S') (σ' : SIso S' S'') : SIso S S'' where
  e := σ.e ≪≫ σ'.e
  eb := σ.eb ≪≫ σ'.eb
  e_adj := by simp [d.adjoint_comp, σ.e_adj, σ'.e_adj]
  eb_adj := by simp [d.adjoint_comp, σ.eb_adj, σ'.eb_adj]
  c_comp := by
    simp only [Iso.trans_hom, ← tensorHom_comp_tensorHom, ← Category.assoc, σ.c_comp, σ'.c_comp]
  pv_mem := by
    simpa only [Iso.trans_hom, tensorHom_comp_tensorHom] using σ.pv_mem.comp σ'.pv_mem

/-- The inverse. -/
def symm (σ : SIso S S') : SIso S' S where
  e := σ.e.symm
  eb := σ.eb.symm
  e_adj := by
    simp only [Iso.symm_hom, Iso.symm_inv]; rw [← σ.e_adj, d.adjoint_adjoint]
  eb_adj := by
    simp only [Iso.symm_hom, Iso.symm_inv]; rw [← σ.eb_adj, d.adjoint_adjoint]
  c_comp := by
    rw [← σ.c_comp]; simp [tensorHom_comp_tensorHom]
  pv_mem := σ.pv_mem'

/-- The product with a strand on the left. -/
def prodLeft (P : GStrand T) (σ : SIso S S') : SIso (P.prod S) (P.prod S') where
  e := whiskerLeftIso P.V σ.e
  eb := whiskerRightIso σ.eb P.Vb
  e_adj := by simp [d.adjoint_whiskerLeft, σ.e_adj]
  eb_adj := by simp [d.adjoint_whiskerRight, σ.eb_adj]
  c_comp := by
    have h : (P.prod S).c ≫ ((whiskerLeftIso P.V σ.e).hom ⊗ₘ (whiskerRightIso σ.eb P.Vb).hom) =
        P.c ≫ P.V ◁ ((λ_ P.Vb).inv ≫ (S.c ≫ (σ.e.hom ⊗ₘ σ.eb.hom)) ▷ P.Vb) ≫ P.V ◁ (α_ _ _ _).hom ≫
          (α_ P.V S'.V (S'.Vb ⊗ P.Vb)).inv := by
      simp only [whiskerLeftIso_hom, whiskerRightIso_hom, tensorHom_def]
      monoidal
    rw [h, σ.c_comp]
  pv_mem := Mem.conj (P.mem_eQ S).adjoint (P.mem_eQ S') (P.mem_wrap σ.pv_mem)
    (by
      simp only [whiskerLeftIso_hom, whiskerRightIso_hom, tensorHom_def, GStrand.eQ, d.adjoint_comp,
        d.adjoint_whiskerLeft, d.adjoint_associator, adjoint_assoc_inv]
      monoidal)

/-- **Associativity of nested products.** -/
def assoc (S₁ S₂ S₃ : GStrand T) : SIso (S₁.prod (S₂.prod S₃)) ((S₁.prod S₂).prod S₃) where
  e := (α_ S₁.V S₂.V S₃.V).symm
  eb := α_ S₃.Vb S₂.Vb S₁.Vb
  e_adj := by simp only [Iso.symm_hom, Iso.symm_inv]; exact adjoint_assoc_inv d _ _ _
  eb_adj := d.adjoint_associator _ _ _
  c_comp := by simp only [Iso.symm_hom, tensorHom_def]; monoidal
  pv_mem := Mem.conj ((S₁.mem_eQ (S₂.prod S₃)).adjoint.comp (S₁.mem_wrap (S₂.mem_eQ S₃).adjoint))
    (S₁.prod S₂ |>.mem_eQ S₃)
    (Pres.mem_ofUnitary_adjoint (S₁.F (S₂.F S₃.pv)) (S₁.eP S₂ S₃.pv.X) (S₁.eProgram_u S₂ _) (S₁.eProgram_u' S₂ _))
    (by
      simp only [Iso.symm_hom, tensorHom_def, GStrand.eQ, GStrand.adjoint_eP, d.adjoint_comp,
        d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, adjoint_assoc_inv]
      monoidal)

/-- **The left unit.** -/
def unitL (S : GStrand T) : SIso S ((GStrand.unit T).prod S) where
  e := (λ_ S.V).symm
  eb := (ρ_ S.Vb).symm
  e_adj := by simp only [Iso.symm_hom, Iso.symm_inv]; exact adjoint_leftUnitor_inv d _
  eb_adj := by simp only [Iso.symm_hom, Iso.symm_inv]; exact adjoint_rightUnitor_inv d _
  c_comp := by simp only [Iso.symm_hom, tensorHom_def]; dsimp only [GStrand.unit]; monoidal
  pv_mem := Mem.conj ((Pres.mem_ofUnitary _ _ _ _).comp
      (Pres.mem_ofUnitary_adjoint (S.F (ofWord T .empty)) (GStrand.uU _) (GStrand.uU_u _)
        (GStrand.uU_u' _)))
    (Pres.mem_ofUnitary_adjoint ((GStrand.unit T).prod S |>.F (ofWord T .empty)) _
      (((GStrand.unit T).prod S).lu_u _) (((GStrand.unit T).prod S).lu_u' _))
    (Pres.mem_ofUnitary_adjoint ((GStrand.unit T).F (S.F (ofWord T .empty)))
      ((GStrand.unit T).eP S (ofWord T .empty).X) (GStrand.eProgram_u _ S _) (GStrand.eProgram_u' _ S _))
    (by
      simp only [Iso.symm_hom, tensorHom_def, GStrand.adjoint_eP, GStrand.adjoint_uU, d.adjoint_whiskerLeft,
        adjoint_leftUnitor_inv]
      dsimp only [GStrand.unit]
      monoidal)

end SIso

end SymPlGH.Decision.Spaces.Graded
