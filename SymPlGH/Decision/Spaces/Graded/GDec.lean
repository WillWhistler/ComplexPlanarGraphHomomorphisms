module

public import SymPlGH.Decision.Spaces.Graded.GLiftIn

/-!
# Decoding answers and original maps through the maps of `T`

Section 44 (bending along a strand, answers, and recovery from the transported blocks) with
Section 43 (decoded values of the maps of `T`).

A map is recovered from its bend along a strand by contracting the conjugate with a new `V` (`unbend_bend`). Hence a
linear functional of a map lies in a submodule as soon as it does at the maps `j_u V ; g V ; unbend j_v^*` for the
maps `g` of `T` between the summands of any presentations at which the bent map belongs to `T` (`mem_of_bend`). An
answer between mixed words is recovered from its normal form, and the normal form from its conjugate by two complete
reductions, which is admissible (`ans_decode`): a linear functional of an answer is decided at the maps of `T`
between the summands of the conjugated objects, placed in the normal shapes. A map of the original problem is
decided at its blocks placed between the bridges (`Cut.gen_decode`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces PObj

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- Composition with two fixed maps, as a linear map. -/
def sandC {X X' Y Y' : C} (p : X' ⟶ X) (q : Y ⟶ Y') : (X ⟶ Y) →ₗ[ℂ] (X' ⟶ Y') where
  toFun g := p ≫ g ≫ q
  map_add' f g := by simp only [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by simp only [Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

/-- The sandwich `sandC p q g` is `p ≫ g ≫ q`. -/
theorem sandC_apply {X X' Y Y' : C} (p : X' ⟶ X) (q : Y ⟶ Y') (g : X ⟶ Y) : sandC p q g = p ≫ g ≫ q := rfl

/-- A composite with two fixed maps, whiskered on both sides, as a linear map of the middle map. -/
def whiskC (W Z : C) {P P' Q Q' : C} (a : P' ⟶ P) (b : Q ⟶ Q') : (P ⟶ Q) →ₗ[ℂ] (W ⊗ (P' ⊗ Z) ⟶ W ⊗ (Q' ⊗ Z)) where
  toFun G := W ◁ ((a ≫ G ≫ b) ▷ Z)
  map_add' F G := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add]
  map_smul' c F := by
    simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, RingHom.id_apply]

/-- The whiskered sandwich is `W ◁ ((a ≫ G ≫ b) ▷ Z)`. -/
theorem whiskC_apply (W Z : C) {P P' Q Q' : C} (a : P' ⟶ P) (b : Q ⟶ Q') (G : P ⟶ Q) :
    whiskC W Z a b G = W ◁ ((a ≫ G ≫ b) ▷ Z) := rfl

namespace GStrand

variable {τ : Type} {L : τ → C} {T : WordCat L d} (S : GStrand T)

/-- **Unbending along the strand**: contracting the conjugate with a new `V`. -/
def unbend {A B : C} (h : A ⟶ B ⊗ (S.V ⊗ S.Vb)) : A ⊗ S.V ⟶ B ⊗ S.V :=
  h ▷ S.V ≫ (α_ B (S.V ⊗ S.Vb) S.V).hom ≫ B ◁ ((α_ S.V S.Vb S.V).hom ≫ S.V ◁ S.ev ≫ (ρ_ S.V).hom)

/-- **A bent map is recovered by unbending** (the snake). -/
theorem unbend_bend {A B : C} (f : A ⊗ S.V ⟶ B ⊗ S.V) : S.unbend (S.bend f) = f := by
  have Sn := snake_through (Q := 𝟙_ C) S.c S.ev S.snake f
  have h : S.unbend (S.bend f) = A ◁ (ρ_ S.V).inv ≫
      (((ρ_ A).inv ≫ A ◁ S.c ≫ (α_ A S.V S.Vb).inv ≫ f ▷ S.Vb) ▷ (S.V ⊗ 𝟙_ C) ≫
        (α_ (B ⊗ S.V) S.Vb (S.V ⊗ 𝟙_ C)).hom ≫
          (B ⊗ S.V) ◁ ((α_ S.Vb S.V (𝟙_ C)).inv ≫ S.ev ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ (B ⊗ S.V)).hom := by
    unfold unbend bend
    monoidal
  rw [h, Sn]
  monoidal

/-- **A linear functional of a map is decided at the blocks of its bend**: for presentations of the source and of
the target of the bent map at which the bent map belongs to `T`, if the functional lies in a submodule at
`j_u V ; g V ; unbend j_v^*` for every map `g` of `T` between their summands, it does at the map. -/
theorem mem_of_bend {A B : C} (PA : Pres T A) (PB : Pres T (B ⊗ (S.V ⊗ S.Vb))) {f : A ⊗ S.V ⟶ B ⊗ S.V}
    (hf : Mem PA.obj PB.obj (S.bend f)) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ : (A ⊗ S.V ⟶ B ⊗ S.V) →ₗ[ℂ] E) (S' : Submodule ℂ E)
    (h : ∀ u v (g : real L (PA.P u) ⟶ real L (PB.P v)), g ∈ T.S _ _ →
      Φ (PA.j u ▷ S.V ≫ g ▷ S.V ≫ S.unbend (d.adjoint (PB.j v))) ∈ S') :
    Φ f ∈ S' := by
  have e := PObj.recover PA.obj PB.obj (S.bend f)
  rw [← S.unbend_bend f, ← e]
  have hsum : ∀ (x : PA.ι → PB.ι → (A ⟶ B ⊗ (S.V ⊗ S.Vb))),
      S.unbend (∑ i, ∑ k, x i k) = ∑ i, ∑ k, S.unbend (x i k) := by
    intro x
    unfold unbend
    simp only [CategoryTheory.sum_whiskerRight, Preadditive.sum_comp]
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hs : S.unbend (((PA.obj.w i * PB.obj.w k : ℝ) : ℂ) • (PA.obj.j i ≫
      (d.adjoint (PA.obj.j i) ≫ S.bend f ≫ PB.obj.j k) ≫ d.adjoint (PB.obj.j k))) =
      ((PA.obj.w i * PB.obj.w k : ℝ) : ℂ) • (PA.j i ▷ S.V ≫ (d.adjoint (PA.j i) ≫ S.bend f ≫ PB.j k) ▷ S.V ≫
        S.unbend (d.adjoint (PB.j k))) := by
    unfold unbend
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, comp_whiskerRight, Category.assoc]
  rw [hs, map_smul]
  exact Submodule.smul_mem _ _ (h i k _ (hf i k))

end GStrand

/-! ### Answers -/

section Answers

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {gc : GradedChecks (d := d) G} {gi : GradedInputs G gc}

/-- Answers along equal words. -/
theorem ans_cast {X X' Y Y' : Word (Λ ⊕ MK gc gi)} (hX : X = X') (hY : Y = Y')
    {φ : mreal gc gi X ⟶ mreal gc gi Y} (h : φ ∈ Ans gc gi X Y) :
    eqToHom (congrArg (mreal gc gi) hX).symm ≫ φ ≫ eqToHom (congrArg (mreal gc gi) hY) ∈ Ans gc gi X' Y' := by
  subst hX; subst hY; simpa using h

/-- **An answer is decided at the maps of `T` between the summands of its conjugated objects** (Section 44): for
complete reductions `M`, `L` of the strings of the two words into a common irreducible string `w'` and
presentations of `A_X M` and of `(A_Y L) (V V̄)` equivalent to the presented ones, a linear functional of an answer
lies in a submodule as soon as it does at every map `nmap_X ; A_X M ; j_u V ; g V ; unbend j_v^* ; A_Y L^* ;
nmap_Y^*` for a map `g` of `T` between the summands. -/
theorem ans_decode {X Y : Word (Λ ⊕ MK gc gi)} {F : mreal gc gi X ⟶ mreal gc gi Y} (hF : F ∈ Ans gc gi X Y)
    {w' : List (GLetter gc.Φ.n)} (Lp : SPath gc.Φ (nstr gc gi Y)) (Mp : SPath gc.Φ (nstr gc gi X))
    (hL : Lp.last = w') (hM : Mp.last = w') (hw : gc.Φ.Irreducible w')
    (PA : Pres (genWordCat d G) ((nobj gc gi X).X ⊗ (Mp.obj gc.Rs).X))
    (PB : Pres (genWordCat d G)
      (((nobj gc gi Y).X ⊗ (Lp.obj gc.Rs).X) ⊗ ((strS gc.ltr w').V ⊗ (strS gc.ltr w').Vb)))
    (hA : Mem PA.obj ((nobj gc gi X).tensor (Mp.obj gc.Rs)) (𝟙 _))
    (hB : Mem (((nobj gc gi Y).tensor (Lp.obj gc.Rs)).tensor (strS gc.ltr w').pv) PB.obj (𝟙 _))
    {E : Type*} [AddCommGroup E] [Module ℂ E] (Φ : (mreal gc gi X ⟶ mreal gc gi Y) →ₗ[ℂ] E)
    (S' : Submodule ℂ E)
    (h : ∀ u v (g : real (gl R D) (PA.P u) ⟶ real (gl R D) (PB.P v)), Generated d G g →
      Φ (nmap gc gi X ≫ (nobj gc gi X).X ◁ Mp.mapTo gc.Rs hM ≫ (α_ _ _ _).inv ≫ PA.j u ▷ (strS gc.ltr w').V ≫
        g ▷ (strS gc.ltr w').V ≫ (strS gc.ltr w').unbend (d.adjoint (PB.j v)) ≫ (α_ _ _ _).hom ≫
          (nobj gc gi Y).X ◁ d.adjoint (Lp.mapTo gc.Rs hL) ≫ d.adjoint (nmap gc gi Y)) ∈ S') :
    Φ F ∈ S' := by
  have hadm := hF.2 Lp Mp w' hL hM hw
  have hmem : Mem PA.obj PB.obj ((strS gc.ltr w').bend (conjLM gc.Rs Lp Mp hL hM (nform gc gi F))) := by
    have h3 := (hA.comp hadm).comp hB
    simpa only [Category.id_comp, Category.comp_id] using h3
  let Ψ := Φ.comp (sandC (nmap gc gi X ≫ (nobj gc gi X).X ◁ Mp.mapTo gc.Rs hM ≫ (α_ _ _ _).inv)
    ((α_ _ _ _).hom ≫ (nobj gc gi Y).X ◁ d.adjoint (Lp.mapTo gc.Rs hL) ≫ d.adjoint (nmap gc gi Y)))
  have key := (strS gc.ltr w').mem_of_bend PA PB hmem Ψ S' fun u v g hg => by
    simp only [Ψ, LinearMap.comp_apply, sandC_apply, Category.assoc]
    exact h u v g hg
  have e : Ψ (conjLM gc.Rs Lp Mp hL hM (nform gc gi F)) =
      ((Mp.scal gc.Rs * Lp.scal gc.Rs * (nscal gc gi X * nscal gc gi Y) : ℝ) : ℂ) • Φ F := by
    simp only [Ψ, LinearMap.comp_apply, sandC_apply]
    rw [← map_smul]
    congr 1
    unfold conjLM
    have hm := Mp.mapTo_iso gc.Rs hM
    have hl := Lp.mapTo_iso gc.Rs hL
    have hr := nform_recover gc gi F
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, hm]
    simp only [hl, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul]
    rw [hr, smul_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    push_cast; ring
  have hpos : ((Mp.scal gc.Rs * Lp.scal gc.Rs * (nscal gc gi X * nscal gc gi Y) : ℝ) : ℂ) ≠ 0 := by
    have := mul_pos (mul_pos (Mp.scal_pos gc.Rs) (Lp.scal_pos gc.Rs))
      (mul_pos (nscal_pos gc gi X) (nscal_pos gc gi Y))
    exact_mod_cast this.ne'
  have hk := Submodule.smul_mem S' (((Mp.scal gc.Rs * Lp.scal gc.Rs * (nscal gc gi X * nscal gc gi Y) : ℝ) : ℂ))⁻¹
    key
  rw [e, smul_smul, inv_mul_cancel₀ hpos, one_smul] at hk
  exact hk

end Answers

/-! ### Original maps through the bridges -/

namespace Cut

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} (br : Bridges d R D)

/-- **A map is decided at its transported blocks between the bridges** (Section 44): a linear functional of a map lies
in a
submodule as soon as it does at `phiW_X ; ambG ; D_i (J_p f̃_{pq} J_q^*) D'_k ; ambG^* ; phiW_Y^*` for all end
indices and paths. -/
theorem gen_decode {X Y : Word (Λ ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) {E : Type*} [AddCommGroup E]
    [Module ℂ E] (Φ : (real (gl R D) X ⟶ real (gl R D) Y) →ₗ[ℂ] E) (S' : Submodule ℂ E)
    (h : ∀ (i k : br.I) (p : Paths br (flatW X) i k) (q : Paths br (flatW Y) i k),
      Φ (phiW R D X ≫ ambG (br.a i) (br.a k) ≫ br.Db i ◁ ((J br _ i k p ≫ tilde br p q f ≫
        d.adjoint (J br _ i k q)) ▷ br.Db' k) ≫ d.adjoint (ambG (br.a i) (br.a k)) ≫ d.adjoint (phiW R D Y)) ∈ S') :
    Φ f ∈ S' := by
  rw [recovery br f]
  simp only [CategoryTheory.sum_whiskerRight, CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp,
    Preadditive.comp_sum, map_sum, Category.assoc]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun p _ =>
    Submodule.sum_mem _ fun q _ => h i k p q

end Cut

end SymPlGH.Decision.Spaces.Graded
