module

public import SymPlGH.Evaluation.Odd.Chains.RightActionBuild

/-!
# The right action on the cut wire and the Gram of its curry (in the proof of Lemma 15.16)

Lemma 15.16 and its proof (`M := pW` is an invertible `A`-`N` bimodule, with `r` the right action of `N` on
`M`; the right-action curry `j : N → Mᵛ M`, multiplied by `h_R^(1/2)`, is an isometry, since
`Tr_M(r_n^* r_(n')) = h_R^(-1) <n, n'>_N` with the standard form of `N`, in the normalisation in which `Mᵛ M`
carries the trace of `M`).

* `cutAct ι rW`: a right action `rW` of `N` on `W` commuting with the range projection `ι^* ι` of an
  isometry `ι : M → W` restricts to `r = ι (rW) ι^*` on `M`; `cutAct_assoc`, `cutAct_unit`,
  `cutAct_dagger`: the product, unit and dagger laws pass to `r`.
* `rightTrace A r : N → 1`: the trace of the right action over `M`, `n ↦ d((1 ⊗ r)(d^* ⊗ n))`.
* `jcurry_gram`: `j j^* = (t ⊗ 1) m^*` for `t = rightTrace A r` (a dagger action).
* `phiOf_coiso`: if `c̄ c t` is the counit of `N`, then `φ^* φ = 1` for `φ = c j^*` (the field
  `hcoiso` of the right-action data).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Cut

variable {N : FrobeniusAlgebra d} {M W : C} (ι : M ⟶ W) (rW : W ⊗ N.obj ⟶ W)

/-- **The restriction of a right action to the range of an isometry**: `r = (ι ⊗ 1) rW ι^*`. -/
def cutAct : M ⊗ N.obj ⟶ M := (ι ▷ N.obj) ≫ rW ≫ d.adjoint ι

variable {ι rW}

/-- The cut action on `M` is associative when the action on the wire is and commutes with the cut. -/
theorem cutAct_assoc (iso : ι ≫ d.adjoint ι = 𝟙 M)
    (comm : ((d.adjoint ι ≫ ι) ▷ N.obj) ≫ rW = rW ≫ (d.adjoint ι ≫ ι))
    (ra : (W ◁ N.mul) ≫ rW = (α_ W N.obj N.obj).inv ≫ (rW ▷ N.obj) ≫ rW) :
    (M ◁ N.mul) ≫ cutAct (d := d) ι rW =
      (α_ M N.obj N.obj).inv ≫ (cutAct (d := d) ι rW ▷ N.obj) ≫ cutAct (d := d) ι rW := by
  unfold cutAct
  have r1 : (M ◁ N.mul) ≫ (ι ▷ N.obj) ≫ rW ≫ d.adjoint ι =
      (ι ▷ (N.obj ⊗ N.obj)) ≫ (α_ W N.obj N.obj).inv ≫ (rW ▷ N.obj) ≫ rW ≫ d.adjoint ι := by
    rw [MonoidalCategory.whisker_exchange_assoc, reassoc_of% ra]
  have r2 : (α_ M N.obj N.obj).inv ≫ (((ι ▷ N.obj) ≫ rW ≫ d.adjoint ι) ▷ N.obj) ≫ (ι ▷ N.obj) ≫ rW ≫
      d.adjoint ι =
      (ι ▷ (N.obj ⊗ N.obj)) ≫ (α_ W N.obj N.obj).inv ≫ (rW ▷ N.obj) ≫ rW ≫ d.adjoint ι := by
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc (d.adjoint ι) ι, reassoc_of% comm,
      iso, Category.comp_id, ← MonoidalCategory.associator_inv_naturality_left_assoc]
  rw [r1, r2]

/-- The cut action on `M` is unital when the action on the wire is. -/
theorem cutAct_unit (iso : ι ≫ d.adjoint ι = 𝟙 M)
    (ru : (ρ_ W).inv ≫ (W ◁ N.unit) ≫ rW = 𝟙 W) :
    (ρ_ M).inv ≫ (M ◁ N.unit) ≫ cutAct (d := d) ι rW = 𝟙 M := by
  unfold cutAct
  calc (ρ_ M).inv ≫ (M ◁ N.unit) ≫ (ι ▷ N.obj) ≫ rW ≫ d.adjoint ι
      = ι ≫ ((ρ_ W).inv ≫ (W ◁ N.unit) ≫ rW) ≫ d.adjoint ι := by
        rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = 𝟙 M := by rw [ru, Category.id_comp, iso]

/-- The dagger condition on a right action of `N` on an object (the adjoint inserts the coproduct of
the unit). -/
def ActDagger (X : C) (ρ : X ⊗ N.obj ⟶ X) : Prop :=
  d.adjoint ρ = (ρ_ X).inv ≫ (X ◁ (N.unit ≫ d.adjoint N.mul)) ≫ (α_ X N.obj N.obj).inv ≫ (ρ ▷ N.obj)

/-- The cut action on `M` satisfies the dagger condition when the action on the wire does. -/
theorem cutAct_dagger (rd : ActDagger (d := d) W rW) :
    ActDagger (d := d) M (cutAct (d := d) ι rW) := by
  unfold ActDagger at *
  unfold cutAct
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_adjoint, rd, Category.assoc]
  symm
  simp only [MonoidalCategory.comp_whiskerRight]
  rw [← MonoidalCategory.associator_inv_naturality_left_assoc, MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.rightUnitor_inv_naturality_assoc]

end Cut

namespace EndAlgebra

variable (A : EndAlgebra d) {N : FrobeniusAlgebra d} (r : A.M ⊗ N.obj ⟶ A.M)

/-- **The trace of the right action over `M`**: `t(n) = d((1 ⊗ r)(d^* ⊗ n))`. -/
def rightTrace : N.obj ⟶ 𝟙_ C :=
  (λ_ N.obj).inv ≫ (d.adjoint A.ev ▷ N.obj) ≫ (α_ A.Md A.M N.obj).hom ≫ (A.Md ◁ r) ≫ A.ev

variable {A r}

/-- **The Gram of the curry**: `j j^* = (t ⊗ 1) m^*` for a dagger action. -/
theorem jcurry_gram (ra : (A.M ◁ N.mul) ≫ r = (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) ≫ r)
    (rd : A.RDagger r) :
    jcurry A r ≫ d.adjoint (jcurry A r) =
      d.adjoint N.mul ≫ (rightTrace A r ▷ N.obj) ≫ (λ_ N.obj).hom := by
  rw [adjoint_jcurry]
  unfold jcurry rightTrace
  have h := rr_adj ra rd
  calc ((λ_ N.obj).inv ≫ (d.adjoint A.ev ▷ N.obj) ≫ (α_ A.Md A.M N.obj).hom ≫ (A.Md ◁ r)) ≫
        (A.Md ◁ d.adjoint r) ≫ (α_ A.Md A.M N.obj).inv ≫ (A.ev ▷ N.obj) ≫ (λ_ N.obj).hom
      = (λ_ N.obj).inv ≫ (d.adjoint A.ev ▷ N.obj) ≫ (α_ A.Md A.M N.obj).hom ≫
          (A.Md ◁ (r ≫ d.adjoint r)) ≫ (α_ A.Md A.M N.obj).inv ≫ (A.ev ▷ N.obj) ≫
          (λ_ N.obj).hom := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (λ_ N.obj).inv ≫ (d.adjoint A.ev ▷ N.obj) ≫ (α_ A.Md A.M N.obj).hom ≫
          (A.Md ◁ ((A.M ◁ d.adjoint N.mul) ≫ (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj))) ≫
          (α_ A.Md A.M N.obj).inv ≫ (A.ev ▷ N.obj) ≫ (λ_ N.obj).hom := by rw [h]
    _ = d.adjoint N.mul ≫ (λ_ (N.obj ⊗ N.obj)).inv ≫ (d.adjoint A.ev ▷ (N.obj ⊗ N.obj)) ≫
          (α_ A.Md A.M (N.obj ⊗ N.obj)).hom ≫ (A.Md ◁ (α_ A.M N.obj N.obj).inv) ≫
          (A.Md ◁ (r ▷ N.obj)) ≫ (α_ A.Md A.M N.obj).inv ≫ (A.ev ▷ N.obj) ≫
          (λ_ N.obj).hom := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← MonoidalCategory.associator_naturality_right_assoc,
          ← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    _ = _ := by monoidal

/-- **The curry rescaled by `c` is an isometry** when `c̄ c t` is the counit of `N` (Step 5(iii)). -/
theorem phiOf_coiso (ra : (A.M ◁ N.mul) ≫ r = (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) ≫ r)
    (rd : A.RDagger r) {c : ℂ} (ht : (star c * c) • rightTrace A r = d.adjoint N.unit) :
    d.adjoint (phiOf A r c) ≫ phiOf A r c = 𝟙 N.obj := by
  unfold phiOf
  rw [LinearMap.map_smulₛₗ, d.adjoint_adjoint]
  change (star c • jcurry A r) ≫ (c • d.adjoint (jcurry A r)) = 𝟙 N.obj
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, jcurry_gram ra rd, ← Linear.comp_smul,
    ← Linear.smul_comp, ← MonoidalLinear.smul_whiskerRight, ht]
  have h := congrArg d.adjoint N.unit_mul
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_id, Category.assoc] at h
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint] at h
  simpa only [Category.assoc] using h

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
