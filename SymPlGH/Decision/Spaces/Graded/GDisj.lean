module

public import SymPlGH.Decision.Spaces.Graded.GLC

/-!
# Disjoint occurrences

Lemma 44.1: for disjoint occurrences both rules are applied in the two orders, leaving the new `T`
factors in place. The local composites agree by interchange, and their range projection is
admissible by the relations at
the identity, twice.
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
  {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G} (Rs : GRules ltr)

/-! ### The two orders at disjoint occurrences -/

/-- The map of a step at the front of a string, at the string `u y`. -/
theorem StepD.map_front' (r : Rule Φ.n) (h : r.Legal Φ) (y : List (GLetter Φ.n)) :
    (StepD.front r h y).map Rs = splitE ltr (r.lhs Φ) y ≫ Rs.R r h ▷ (strS ltr y).V ≫ (α_ _ _ _).hom ≫
      d.adjoint (GStrand.uU (Rs.B r h).X) ▷ _ ≫ _ ◁ (splitS ltr r.rhs y).e.inv := by
  unfold StepD.front
  rw [StepD.map_front]
  simp only [eqToHom_refl, Category.id_comp]
  rfl

/-- The step at the front after a step at a later position. -/
def StepD.frontAfter (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    StepD Φ (s.consL (r.lhs Φ)).out :=
  ⟨[], s.out, r, h, s.consL_out (r.lhs Φ)⟩

/-- The local reduction applying the rule at the front first. -/
abbrev frontH (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    SPath Φ (r.lhs Φ ++ y) :=
  step (StepD.front r h y) (step (s.consL r.rhs) (done _))

/-- The local reduction applying the later step first. -/
abbrev frontJ (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    SPath Φ (r.lhs Φ ++ y) :=
  step (s.consL (r.lhs Φ)) (step (StepD.frontAfter r h s) (done _))

/-- The regrouping of the objects of `frontH`. -/
abbrev frontHc (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    (Rs.B r h).X ⊗ ((strS ltr r.rhs).F (s.obj Rs)).X ⟶ ((frontH r h s).obj Rs).X :=
  d.adjoint (GStrand.uU (Rs.B r h).X) ⊗ₘ (d.adjoint (s.θc Rs r.rhs) ≫ (ρ_ _).inv)

/-- The regrouping of the objects of `frontJ`. -/
abbrev frontJc (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    ((strS ltr (r.lhs Φ)).F (s.obj Rs)).X ⊗ (Rs.B r h).X ⟶ ((frontJ r h s).obj Rs).X :=
  d.adjoint (s.θc Rs (r.lhs Φ)) ⊗ₘ (d.adjoint (GStrand.uU (Rs.B r h).X) ≫ (ρ_ _).inv)

/-! #### Shapes of the composites, over plain morphisms -/

section Shapes

variable {A₀ A₁ A₂ A₃ X V₀ V₁ V₂ W : C}

/-- An isomorphism followed by its inverse in the second factor cancels. -/
theorem aux_cancel1 (s₁ : A₀ ⟶ A₁) (s₂ : A₁ ⟶ A₂) (s₃ : A₂ ⟶ A₃) (s₄ : A₃ ⟶ X ⊗ V₁) (e : V₀ ≅ V₁)
    (k : V₁ ⟶ W) :
    (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ X ◁ e.inv) ≫ X ◁ (e.hom ≫ k) = s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ X ◁ k := by
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id_assoc]

/-- An isomorphism, a transport and its inverse, then the inverse isomorphism, cancel in the second factor. -/
theorem aux_cancel2 (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ X ⊗ V₁) (e : V₀ ≅ V₁) (p : V₀ = V₂)
    (q : V₂ = V₀) (k : V₁ ⟶ W) :
    (a ≫ b ≫ c ≫ X ◁ (e.inv ≫ eqToHom p)) ≫ X ◁ (eqToHom q ≫ e.hom ≫ k) = a ≫ b ≫ c ≫ X ◁ k := by
  subst p
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc, ← whiskerLeft_comp,
    Iso.inv_hom_id_assoc]

/-- The shape of the reduction applying the front rule first. -/
theorem hf_gen {Vo F G' Y Y₁ Y₂ U B Fz : C} (fm : Vo ⟶ F ⊗ V₁) (gm : V₁ ⟶ G' ⊗ V₂) (sp : Vo ⟶ U ⊗ Y)
    (R : U ⟶ B ⊗ Y₁) (u : B ⟶ F) (wr : Y₁ ⊗ Y ⟶ Fz ⊗ (Y₁ ⊗ Y₂)) (θ : Fz ⟶ G') (v : Y₁ ⊗ Y₂ ⟶ V₂)
    (e₀ : V₂ ⟶ V₂) (he₀ : e₀ = 𝟙 V₂)
    (F1 : fm ≫ F ◁ gm = sp ≫ R ▷ Y ≫ (α_ _ _ _).hom ≫ u ▷ (Y₁ ⊗ Y) ≫
      F ◁ (wr ≫ θ ▷ (Y₁ ⊗ Y₂) ≫ G' ◁ v)) :
    (fm ≫ F ◁ (gm ≫ G' ◁ (λ_ V₂).inv ≫ (α_ G' (𝟙_ C) V₂).inv) ≫ (α_ F (G' ⊗ 𝟙_ C) V₂).inv) ≫
        (F ⊗ (G' ⊗ 𝟙_ C)) ◁ e₀ =
      sp ≫ R ▷ Y ≫ (α_ _ _ _).hom ≫ B ◁ wr ≫ (α_ _ _ _).inv ≫ (u ⊗ₘ (θ ≫ (ρ_ G').inv)) ▷ (Y₁ ⊗ Y₂) ≫
        (F ⊗ (G' ⊗ 𝟙_ C)) ◁ v := by
  subst he₀
  have e1 : (fm ≫ F ◁ (gm ≫ G' ◁ (λ_ V₂).inv ≫ (α_ G' (𝟙_ C) V₂).inv) ≫ (α_ F (G' ⊗ 𝟙_ C) V₂).inv) ≫
      (F ⊗ (G' ⊗ 𝟙_ C)) ◁ 𝟙 V₂ =
      (fm ≫ F ◁ gm) ≫ F ◁ (G' ◁ (λ_ V₂).inv ≫ (α_ G' (𝟙_ C) V₂).inv) ≫ (α_ F (G' ⊗ 𝟙_ C) V₂).inv := by
    simp only [whiskerLeft_id, Category.comp_id, whiskerLeft_comp, Category.assoc]
  rw [e1, F1, whiskerLeft_comp F wr]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc u wr]
  simp only [tensorHom_def]
  monoidal

/-- The shape of the reduction applying the later step first. -/
theorem jf_gen {Vo T F' Y₂ U₁ Y₁ B Fz V V' : C} (tm : Vo ⟶ T ⊗ V₁) (fm : V₁ ⟶ F' ⊗ V)
    (sp : Vo ⟶ A₁) (wrU : A₁ ⟶ Fz ⊗ (U₁ ⊗ Y₂)) (θ : Fz ⟶ T) (R : U₁ ⟶ B ⊗ Y₁) (u : B ⟶ F')
    (w : Y₁ ⊗ Y₂ ⟶ V) (e : V ⟶ V')
    (J1 : tm ≫ T ◁ fm = sp ≫ wrU ≫ θ ▷ (U₁ ⊗ Y₂) ≫ T ◁ (R ▷ Y₂ ≫ (α_ _ _ _).hom ≫ u ▷ (Y₁ ⊗ Y₂) ≫
      F' ◁ w)) :
    (tm ≫ T ◁ (fm ≫ F' ◁ (λ_ V).inv ≫ (α_ F' (𝟙_ C) V).inv) ≫ (α_ T (F' ⊗ 𝟙_ C) V).inv) ≫
        (T ⊗ (F' ⊗ 𝟙_ C)) ◁ e =
      sp ≫ wrU ≫ Fz ◁ (R ▷ Y₂ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        (θ ⊗ₘ (u ≫ (ρ_ F').inv)) ▷ (Y₁ ⊗ Y₂) ≫ (T ⊗ (F' ⊗ 𝟙_ C)) ◁ (w ≫ e) := by
  have e1 : (tm ≫ T ◁ (fm ≫ F' ◁ (λ_ V).inv ≫ (α_ F' (𝟙_ C) V).inv) ≫ (α_ T (F' ⊗ 𝟙_ C) V).inv) ≫
      (T ⊗ (F' ⊗ 𝟙_ C)) ◁ e =
      (tm ≫ T ◁ fm) ≫ T ◁ (F' ◁ (λ_ V).inv ≫ (α_ F' (𝟙_ C) V).inv) ≫ (α_ T (F' ⊗ 𝟙_ C) V).inv ≫
        (T ⊗ (F' ⊗ 𝟙_ C)) ◁ e := by
    simp only [whiskerLeft_comp, Category.assoc]
  rw [e1, J1, whiskerLeft_comp T (R ▷ Y₂)]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc θ (R ▷ Y₂)]
  simp only [tensorHom_def]
  monoidal

/-- **The two local composites differ by a map of the objects** (Lemma 44.1, disjoint occurrences): from the
shapes of the two reductions, the identity (★) and the unitarity of the regrouping. -/
theorem key_gen {Vo U Y Y₁ Y₂ B Fz Fz' HO JO V : C} (sp : Vo ⟶ U ⊗ Y) (R : U ⟶ B ⊗ Y₁)
    (wr' : Y₁ ⊗ Y ⟶ Fz' ⊗ (Y₁ ⊗ Y₂)) (wrU : U ⊗ Y ⟶ Fz ⊗ (U ⊗ Y₂)) (Nd : B ⊗ Fz' ⟶ Fz ⊗ B)
    (Hc : B ⊗ Fz' ⟶ HO) (Jc : Fz ⊗ B ⟶ JO) (v : Y₁ ⊗ Y₂ ⟶ V) (Hm : Vo ⟶ HO ⊗ V) (Jm : Vo ⟶ JO ⊗ V)
    (k : ℂ) (hH : Hm = sp ≫ R ▷ Y ≫ (α_ _ _ _).hom ≫ B ◁ wr' ≫ (α_ _ _ _).inv ≫ Hc ▷ (Y₁ ⊗ Y₂) ≫ HO ◁ v)
    (hJ : Jm = sp ≫ wrU ≫ Fz ◁ (R ▷ Y₂ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ Jc ▷ (Y₁ ⊗ Y₂) ≫ JO ◁ v)
    (hstar : R ▷ Y ≫ (α_ _ _ _).hom ≫ B ◁ wr' ≫ (α_ _ _ _).inv ≫ Nd ▷ (Y₁ ⊗ Y₂) =
      k • (wrU ≫ Fz ◁ (R ▷ Y₂ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv))
    (hu : Hc ≫ d.adjoint Hc = 𝟙 _) :
    k • Jm = Hm ≫ (d.adjoint Hc ≫ Nd ≫ Jc) ▷ V := by
  rw [hH, hJ]
  simp only [Category.assoc]
  rw [whisker_exchange, ← comp_whiskerRight_assoc, ← Category.assoc Hc, hu, Category.id_comp,
    comp_whiskerRight_assoc]
  have hs := hstar =≫ (Jc ▷ (Y₁ ⊗ Y₂) ≫ JO ◁ v)
  simp only [Category.assoc, Linear.smul_comp] at hs
  rw [hs, Linear.comp_smul]

end Shapes

/-- The rule at the front followed by the later step. -/
theorem front_consL (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    (StepD.front r h y).map Rs ≫ (𝟙_ C ⊗ ((Rs.B r h).X ⊗ 𝟙_ C)) ◁ (s.consL r.rhs).map Rs =
      splitE ltr (r.lhs Φ) y ≫ Rs.R r h ▷ (strS ltr y).V ≫ (α_ _ _ _).hom ≫
        d.adjoint (GStrand.uU (Rs.B r h).X) ▷ _ ≫
          (𝟙_ C ⊗ ((Rs.B r h).X ⊗ 𝟙_ C)) ◁ ((strS ltr r.rhs).wrapO (s.obj Rs).X (s.map Rs) ≫
            d.adjoint (s.θc Rs r.rhs) ▷ ((strS ltr r.rhs).V ⊗ (strS ltr s.out).V) ≫
              ((s.consL r.rhs).obj Rs).X ◁ ((splitS ltr r.rhs s.out).e.inv ≫
                eqToHom (congrArg (fun l => (strS ltr l).V) (s.consL_out r.rhs).symm))) := by
  rw [StepD.map_front', StepD.map_consL]
  exact aux_cancel1 _ _ _ _ _ _

/-- The later step followed by the rule at the front. -/
theorem consL_frontAfter (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    (s.consL (r.lhs Φ)).map Rs ≫ ((s.consL (r.lhs Φ)).obj Rs).X ◁ (StepD.frontAfter r h s).map Rs =
      splitE ltr (r.lhs Φ) y ≫ (strS ltr (r.lhs Φ)).wrapO (s.obj Rs).X (s.map Rs) ≫
        d.adjoint (s.θc Rs (r.lhs Φ)) ▷ ((strS ltr (r.lhs Φ)).V ⊗ (strS ltr s.out).V) ≫
          ((s.consL (r.lhs Φ)).obj Rs).X ◁ (Rs.R r h ▷ (strS ltr s.out).V ≫ (α_ _ _ _).hom ≫
            d.adjoint (GStrand.uU (Rs.B r h).X) ▷ _ ≫
              (𝟙_ C ⊗ ((Rs.B r h).X ⊗ 𝟙_ C)) ◁ (splitS ltr r.rhs s.out).e.inv) := by
  unfold StepD.frontAfter
  rw [StepD.map_front, StepD.map_consL]
  exact aux_cancel2 (C := C) _ _ _ (splitS ltr (r.lhs Φ) s.out).e _ _ _

/-- The map of the reduction applying the front rule first. -/
theorem frontH_mapTo (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    (frontH r h s).mapTo Rs rfl =
      splitE ltr (r.lhs Φ) y ≫ Rs.R r h ▷ (strS ltr y).V ≫ (α_ _ _ _).hom ≫
        (Rs.B r h).X ◁ (strS ltr r.rhs).wrapO (s.obj Rs).X (s.map Rs) ≫ (α_ _ _ _).inv ≫
          frontHc Rs r h s ▷ ((strS ltr r.rhs).V ⊗ (strS ltr s.out).V) ≫
            ((frontH r h s).obj Rs).X ◁ ((splitS ltr r.rhs s.out).e.inv ≫
              eqToHom (congrArg (fun l => (strS ltr l).V) (s.consL_out r.rhs).symm)) :=
  hf_gen ((StepD.front r h y).map Rs) ((s.consL r.rhs).map Rs) _ _ _ _ _ _ _ rfl (front_consL Rs r h s)

/-- The map of the reduction applying the later step first. -/
theorem frontJ_mapTo (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    (frontJ r h s).mapTo Rs (s.consL_out r.rhs).symm =
      splitE ltr (r.lhs Φ) y ≫ (strS ltr (r.lhs Φ)).wrapO (s.obj Rs).X (s.map Rs) ≫
        ((strS ltr (r.lhs Φ)).F (s.obj Rs)).X ◁ (Rs.R r h ▷ (strS ltr s.out).V ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv ≫ frontJc Rs r h s ▷ ((strS ltr r.rhs).V ⊗ (strS ltr s.out).V) ≫
            ((frontJ r h s).obj Rs).X ◁ ((splitS ltr r.rhs s.out).e.inv ≫
              eqToHom (congrArg (fun l => (strS ltr l).V) (s.consL_out r.rhs).symm)) :=
  jf_gen ((s.consL (r.lhs Φ)).map Rs) ((StepD.frontAfter r h s).map Rs) _ _ _ _ _ _ _
    (consL_frontAfter Rs r h s)

/-- The regrouping `u^* (θ^* ρ^{-1})` of unitaries is a coisometry. -/
theorem tensor_unitary_gen {B F F' G' : C} (u₀ : F ⟶ B) (θ₀ : G' ⟶ F') (hu₀ : d.adjoint u₀ ≫ u₀ = 𝟙 _)
    (hθ₀ : d.adjoint θ₀ ≫ θ₀ = 𝟙 _) :
    (d.adjoint u₀ ⊗ₘ (d.adjoint θ₀ ≫ (ρ_ G').inv)) ≫ d.adjoint (d.adjoint u₀ ⊗ₘ (d.adjoint θ₀ ≫ (ρ_ G').inv)) =
      𝟙 _ := by
  have hu : d.adjoint u₀ ≫ d.adjoint (d.adjoint u₀) = 𝟙 _ := by rw [d.adjoint_adjoint, hu₀]
  have hθ : d.adjoint θ₀ ≫ d.adjoint (d.adjoint θ₀) = 𝟙 _ := by rw [d.adjoint_adjoint, hθ₀]
  rw [adjoint_tensorHom, tensorHom_comp_tensorHom, hu, d.adjoint_comp, adjoint_rightUnitor_inv,
    Category.assoc, Iso.inv_hom_id_assoc, hθ]
  simp

/-- From `k J = H (Ω 1)` with `k` real and nonzero, the comparison `J^* H` is `k^{-1} (Ω^* 1) H^* H`. -/
theorem final_gen {Vo HO JO V : C} (Hm : Vo ⟶ HO ⊗ V) (Ω : HO ⟶ JO) (Jm : Vo ⟶ JO ⊗ V) (k : ℝ)
    (hk : (k : ℂ) ≠ 0) (hJ : (k : ℂ) • Jm = Hm ≫ Ω ▷ V) :
    d.adjoint Jm ≫ Hm = (k : ℂ)⁻¹ • (d.adjoint Ω ▷ V ≫ d.adjoint Hm ≫ Hm) := by
  have e : Jm = (k : ℂ)⁻¹ • (Hm ≫ Ω ▷ V) := by rw [← hJ, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [e, map_smulₛₗ, map_inv₀, Complex.conj_ofReal, d.adjoint_comp, d.adjoint_whiskerRight,
    Linear.smul_comp, Category.assoc]

/-- The regrouping of the objects of `frontH` is a coisometry. -/
theorem frontHc_u (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    frontHc Rs r h s ≫ d.adjoint (frontHc Rs r h s) = 𝟙 _ :=
  tensor_unitary_gen _ _ (GStrand.uU_u' _) (StepD.θc_u' Rs r.rhs s)

/-- The regrouping of the objects of `frontH` belongs to `T`. -/
theorem mem_frontHc (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    Mem ((Rs.B r h).tensor ((strS ltr r.rhs).F (s.obj Rs))) ((frontH r h s).obj Rs) (frontHc Rs r h s) :=
  Mem.tensor (Pres.mem_ofUnitary_adjoint (Rs.B r h) (GStrand.uU _) (GStrand.uU_u _) (GStrand.uU_u' _))
    ((s.mem_θc Rs r.rhs).adjoint.comp (GStrand.mem_rho_inv _))

/-- The regrouping of the objects of `frontJ` belongs to `T`. -/
theorem mem_frontJc (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    Mem (((strS ltr (r.lhs Φ)).F (s.obj Rs)).tensor (Rs.B r h)) ((frontJ r h s).obj Rs)
      (frontJc Rs r h s) :=
  Mem.tensor (s.mem_θc Rs (r.lhs Φ)).adjoint
    ((Pres.mem_ofUnitary_adjoint (Rs.B r h) (GStrand.uU _) (GStrand.uU_u _) (GStrand.uU_u' _)).comp
      (GStrand.mem_rho_inv _))

/-- The map between the objects of the two local reductions: the adjoint of the rule map `M_r` at
the object of the later
step, between the regroupings. -/
abbrev frontΩ (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    ((frontH r h s).obj Rs).X ⟶ ((frontJ r h s).obj Rs).X :=
  d.adjoint (frontHc Rs r h s) ≫ d.adjoint ((Rs.rd r h).N (s.obj Rs).X) ≫ frontJc Rs r h s

/-- The map between the objects of the two local reductions belongs to `T`, by the rule test. -/
theorem mem_frontΩ (hN : Rs.NChecks) (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)}
    (s : StepD Φ y) : Mem ((frontH r h s).obj Rs) ((frontJ r h s).obj Rs) (frontΩ Rs r h s) :=
  (mem_frontHc Rs r h s).adjoint.comp
    ((RuleD.NMem.all (Rs.rd r h) (hN r h).1 (hN r h).2 (s.obj Rs)).adjoint.comp (mem_frontJc Rs r h s))

/-- **The two orders at disjoint occurrences agree up to a map of `T`**: `κ_r J = H Ω`. -/
theorem front_key (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)} (s : StepD Φ y) :
    ((Rs.κ r h : ℝ) : ℂ) • (frontJ r h s).mapTo Rs (s.consL_out r.rhs).symm =
      (frontH r h s).mapTo Rs rfl ≫ frontΩ Rs r h s ▷ (strS ltr (s.consL r.rhs).out).V :=
  key_gen (splitE ltr (r.lhs Φ) y) (Rs.R r h) ((strS ltr r.rhs).wrapO (s.obj Rs).X (s.map Rs))
    ((strS ltr (r.lhs Φ)).wrapO (s.obj Rs).X (s.map Rs)) (d.adjoint ((Rs.rd r h).N (s.obj Rs).X))
    (frontHc Rs r h s) (frontJc Rs r h s) _ _ _ _ (frontH_mapTo Rs r h s) (frontJ_mapTo Rs r h s)
    ((Rs.rd r h).front_wrap (s.map Rs)) (frontHc_u Rs r h s)

/-- The conjugation of the identity of the unit by a map, with the unitors removed. -/
theorem conj_unit_gen {A X V : C} (m : X ⟶ A ⊗ V) :
    (d.adjoint (λ_ A).hom ▷ V ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ d.adjoint m ≫ 𝟙 _ ≫ 𝟙_ C ◁ m ≫ (α_ _ _ _).inv) ≫
      (λ_ A).hom ▷ V = d.adjoint m ≫ m := by
  rw [d.adjoint_leftUnitor]
  monoidal

/-- The range projection of a reduction is admissible (Section 44, the relations at the identity). -/
theorem SPath.adm_range (hN : Rs.NChecks) {w x : List (GLetter Φ.n)} (P : SPath Φ w) (hP : P.last = x) :
    (strS ltr x).Adm (A := P.obj Rs) (B := P.obj Rs) (d.adjoint (P.mapTo Rs hP) ≫ P.mapTo Rs hP) := by
  have h0 := SPath.adm_conjTo Rs hN P hP (A := ofWord _ .empty) (B₀ := ofWord _ .empty)
    (GStrand.Adm.id (S := strS ltr w) (ofWord _ .empty))
  have h1 := GStrand.Adm.post (Mem.leftUnitor _) (GStrand.Adm.pre (Mem.leftUnitor (P.obj Rs)).adjoint h0)
  refine GStrand.Adm.congr ?_ h1
  exact (conj_unit_gen (d := d) (P.mapTo Rs hP)).symm

/-- **Disjoint occurrences, rule at the front** (Lemma 44.1). -/
theorem lcPair_front (hN : Rs.NChecks) (r : Rule Φ.n) (h : r.Legal Φ) {y : List (GLetter Φ.n)}
    (s : StepD Φ y) : LCPair Rs (StepD.front r h y) (s.consL (r.lhs Φ)) := by
  refine ⟨(s.consL r.rhs).out, step (s.consL r.rhs) (done _), step (StepD.frontAfter r h s) (done _), rfl,
    (s.consL_out r.rhs).symm, ?_⟩
  have hκ : ((Rs.κ r h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Rs.κ_pos r h).ne'
  have hR := SPath.adm_range Rs hN (frontH r h s) rfl
  have hA := (GStrand.Adm.pre (mem_frontΩ Rs hN r h s).adjoint hR).smul ((Rs.κ r h : ℝ) : ℂ)⁻¹
  exact GStrand.Adm.congr (final_gen _ _ _ _ hκ (front_key Rs r h s)) hA

/-- **Disjoint occurrences** (Lemma 44.1: for disjoint occurrences both rules are applied in the two orders). -/
theorem lcPair_disjoint (hN : Rs.NChecks) {w : List (GLetter Φ.n)} (s₁ s₂ : StepD Φ w)
    (hd : s₁.p.length + (s₁.r.lhs Φ).length ≤ s₂.p.length) : LCPair Rs s₁ s₂ := by
  obtain ⟨p₁, q₁, r₁, h₁, hw₁⟩ := s₁
  obtain ⟨p₂, q₂, r₂, h₂, hw₂⟩ := s₂
  simp only at hd
  subst hw₁
  have hP := prefix_peel (r₁ := q₁) (r₂ := r₂.lhs Φ ++ q₂) (List.append_assoc _ _ _).symm hw₂
    (p₁ ++ r₁.lhs Φ).length le_rfl (by simpa using hd)
  rw [List.drop_length, List.append_nil] at hP
  set M := p₂.drop (p₁ ++ r₁.lhs Φ).length
  have hp₂ : p₂ = p₁ ++ (r₁.lhs Φ ++ M) := by rw [hP.2, ← hP.1, List.append_assoc]
  have hq : q₁ = M ++ (r₂.lhs Φ ++ q₂) := by
    have e := hw₂
    rw [hp₂] at e
    simp only [List.append_assoc] at e
    exact List.append_cancel_left (List.append_cancel_left e)
  let s : StepD Φ q₁ := ⟨M, q₂, r₂, h₂, hq⟩
  have e₁ : (⟨p₁, q₁, r₁, h₁, rfl⟩ : StepD Φ (p₁ ++ (r₁.lhs Φ ++ q₁))) =
      (StepD.front r₁ h₁ q₁).consL p₁ :=
    StepD.ext' ((StepD.consL_p p₁ (StepD.front r₁ h₁ q₁)).trans (List.append_nil p₁)).symm
      (StepD.consL_q p₁ (StepD.front r₁ h₁ q₁)).symm (StepD.consL_r p₁ (StepD.front r₁ h₁ q₁)).symm
  have e₂ : (⟨p₂, q₂, r₂, h₂, hw₂⟩ : StepD Φ (p₁ ++ (r₁.lhs Φ ++ q₁))) =
      (s.consL (r₁.lhs Φ)).consL p₁ := by
    refine StepD.ext' ?_ ?_ ?_
    · show p₂ = ((s.consL (r₁.lhs Φ)).consL p₁).p
      rw [StepD.consL_p, StepD.consL_p]; exact hp₂
    · show q₂ = ((s.consL (r₁.lhs Φ)).consL p₁).q
      rw [StepD.consL_q, StepD.consL_q]
    · show r₂ = ((s.consL (r₁.lhs Φ)).consL p₁).r
      rw [StepD.consL_r, StepD.consL_r]
  rw [e₁, e₂]
  exact LCPair.consL Rs p₁ (lcPair_front Rs hN r₁ h₁ s)

/-- **Local confluence from the overlap tests** (Lemma 44.1): two distinct steps at a valid string have
reductions reaching a common string with an admissible comparison. -/
theorem localConf_of_overlapTests (hN : Rs.NChecks) (hT : OverlapTests Rs) : LocalConf Rs := by
  intro w hv s₁ s₂ hne
  by_cases hov : s₁.Overlap s₂
  · exact lcPair_of_overlap Rs hT hv s₁ s₂ hne hov
  · simp only [StepD.Overlap, not_and_or, not_lt] at hov
    rcases hov with hd | hd
    · exact (lcPair_disjoint Rs hN s₂ s₁ hd).symm
    · exact lcPair_disjoint Rs hN s₁ s₂ hd

/-- **The comparison lemma from the graded checks** (Lemma 44.1): if `f` is admissible and `L, M` are complete
reductions, `L f M^*` is admissible; here for two complete reductions of a valid string. -/
theorem GradedChecks.comparison' (gc : GradedChecks (d := d) G) : ∀ w, CompAt gc.Rs w :=
  gc.comparison (localConf_of_overlapTests gc.Rs gc.nchecks)

end SymPlGH.Decision.Spaces.Graded
