module

public import SymPlGH.Evaluation.Odd.Chains.RightPassageUnitary

/-!
# The right-action data from a dagger right action (Section 15)

Lemma 15.16 and its proof (the right-action curry `j : N → Mᵛ M`, multiplied by `h_R^(1/2)`, is an
isometry). For a unital associative right action `r` of a
special dagger Frobenius algebra `N` on the cut wire `M` whose adjoint inserts the coproduct of the
unit (`r^* = (1 ⊗ m^* η)(r ⊗ 1)`):

* `rr_adj`: `r r^* = (1 ⊗ m^*)(r ⊗ 1)`;
* `radj_mul`: `(r^* ⊗ 1)(1 ⊗ m) = (1 ⊗ m^*)(r ⊗ 1)` (the coproduct of the unit read on both sides);
* `jcurry`: the curry `j = (1 ⊗ r)(d^* ⊗ 1) : N → Mᵛ M`; `phiOf c = c j^*`;
* `phiOf_linear`: `φ` is right `N`-linear; `unit_jcurry`: `η j = d^*`;
* `piOf`: the endomorphism of `E = M Mᵛ` bending `Θ = r (1 ⊗ φ)`; `piOf_theta`: its action on the wire
  is `Θ` (by the snake identity).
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

namespace EndAlgebra

variable (A : EndAlgebra d) {N : FrobeniusAlgebra d} (r : A.M ⊗ N.obj ⟶ A.M)

/-- The dagger condition on a right action: its adjoint inserts the coproduct of the unit. -/
def RDagger : Prop :=
  d.adjoint r = (ρ_ A.M).inv ≫ (A.M ◁ (N.unit ≫ d.adjoint N.mul)) ≫
    (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj)

variable {A r}

/-- For an associative dagger right action, `r ≫ r†` is the comultiplication of `N` followed by `r`
    on the first factor. -/
theorem rr_adj (ra : (A.M ◁ N.mul) ≫ r = (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) ≫ r)
    (rd : A.RDagger r) :
    r ≫ d.adjoint r = (A.M ◁ d.adjoint N.mul) ≫ (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) := by
  have cr := copUnit_right N
  rw [rd]
  calc r ≫ (ρ_ A.M).inv ≫ (A.M ◁ (N.unit ≫ d.adjoint N.mul)) ≫ (α_ A.M N.obj N.obj).inv ≫
        (r ▷ N.obj)
      = (ρ_ (A.M ⊗ N.obj)).inv ≫ ((A.M ⊗ N.obj) ◁ (N.unit ≫ d.adjoint N.mul)) ≫
          (r ▷ (N.obj ⊗ N.obj)) ≫ (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) := by
        rw [MonoidalCategory.rightUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc]
    _ = (ρ_ (A.M ⊗ N.obj)).inv ≫ ((A.M ⊗ N.obj) ◁ (N.unit ≫ d.adjoint N.mul)) ≫
          (α_ (A.M ⊗ N.obj) N.obj N.obj).inv ≫ (((r ▷ N.obj) ≫ r) ▷ N.obj) := by monoidal
    _ = (A.M ◁ ((ρ_ N.obj).inv ≫ (N.obj ◁ (N.unit ≫ d.adjoint N.mul)) ≫
          (α_ N.obj N.obj N.obj).inv ≫ (N.mul ▷ N.obj))) ≫ (α_ A.M N.obj N.obj).inv ≫
          (r ▷ N.obj) := by
        rw [show (r ▷ N.obj) ≫ r = (α_ A.M N.obj N.obj).hom ≫ (A.M ◁ N.mul) ≫ r by
          rw [ra]; simp]
        monoidal
    _ = _ := by rw [cr]

/-- For a dagger right action, the adjoint action intertwines the multiplication with the
    comultiplication. -/
theorem radj_mul (rd : A.RDagger r) :
    (d.adjoint r ▷ N.obj) ≫ (α_ A.M N.obj N.obj).hom ≫ (A.M ◁ N.mul) =
      (A.M ◁ d.adjoint N.mul) ≫ (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) := by
  have cl := copUnit_left N
  rw [rd]
  calc ((ρ_ A.M).inv ≫ (A.M ◁ (N.unit ≫ d.adjoint N.mul)) ≫ (α_ A.M N.obj N.obj).inv ≫
        (r ▷ N.obj)) ▷ N.obj ≫ (α_ A.M N.obj N.obj).hom ≫ (A.M ◁ N.mul)
      = (A.M ◁ ((λ_ N.obj).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ N.obj) ≫
          (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ N.mul))) ≫ (α_ A.M N.obj N.obj).inv ≫
          (r ▷ N.obj) := by
        have ex : ((r ▷ N.obj) ▷ N.obj) ≫ (α_ A.M N.obj N.obj).hom ≫ (A.M ◁ N.mul) =
            (α_ (A.M ⊗ N.obj) N.obj N.obj).hom ≫ ((A.M ⊗ N.obj) ◁ N.mul) ≫ (r ▷ N.obj) := by
          rw [MonoidalCategory.associator_naturality_left_assoc,
            ← MonoidalCategory.whisker_exchange]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [ex]
        monoidal
    _ = _ := by rw [cl]

variable (A r)

/-- **The curry of the right action** `j = (1 ⊗ r)(d^* ⊗ 1) : N → Mᵛ M`. -/
def jcurry : N.obj ⟶ A.Md ⊗ A.M :=
  (λ_ N.obj).inv ≫ (d.adjoint A.ev ▷ N.obj) ≫ (α_ A.Md A.M N.obj).hom ≫ (A.Md ◁ r)

/-- The rescaled adjoint curry `φ = c j^*`. -/
def phiOf (c : ℂ) : A.Md ⊗ A.M ⟶ N.obj := c • d.adjoint (jcurry A r)

variable {A r}

/-- The adjoint of the curried right action, written through the evaluation of the wire. -/
theorem adjoint_jcurry : d.adjoint (jcurry A r) =
    (A.Md ◁ d.adjoint r) ≫ (α_ A.Md A.M N.obj).inv ≫ (A.ev ▷ N.obj) ≫ (λ_ N.obj).hom := by
  unfold jcurry
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    d.adjoint_adjoint, Category.assoc]
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

/-- **`j^*` is right `N`-linear.** -/
theorem jadj_linear (ra : (A.M ◁ N.mul) ≫ r = (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) ≫ r)
    (rd : A.RDagger r) :
    (A.Md ◁ r) ≫ d.adjoint (jcurry A r) =
      (α_ A.Md A.M N.obj).inv ≫ (d.adjoint (jcurry A r) ▷ N.obj) ≫ N.mul := by
  rw [adjoint_jcurry]
  calc (A.Md ◁ r) ≫ (A.Md ◁ d.adjoint r) ≫ (α_ A.Md A.M N.obj).inv ≫ (A.ev ▷ N.obj) ≫
        (λ_ N.obj).hom
      = (A.Md ◁ ((A.M ◁ d.adjoint N.mul) ≫ (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj))) ≫
          (α_ A.Md A.M N.obj).inv ≫ (A.ev ▷ N.obj) ≫ (λ_ N.obj).hom := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, rr_adj ra rd]
    _ = (A.Md ◁ ((d.adjoint r ▷ N.obj) ≫ (α_ A.M N.obj N.obj).hom ≫ (A.M ◁ N.mul))) ≫
          (α_ A.Md A.M N.obj).inv ≫ (A.ev ▷ N.obj) ≫ (λ_ N.obj).hom := by rw [radj_mul rd]
    _ = (α_ A.Md A.M N.obj).inv ≫ (((A.Md ◁ d.adjoint r) ≫ (α_ A.Md A.M N.obj).inv ≫
          (A.ev ▷ N.obj) ≫ (λ_ N.obj).hom) ▷ N.obj) ≫ N.mul := by
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
          Category.assoc]
        have ex : (A.Md ◁ A.M ◁ N.mul) ≫ (α_ A.Md A.M N.obj).inv ≫ (A.ev ▷ N.obj) =
            (α_ A.Md A.M (N.obj ⊗ N.obj)).inv ≫ (A.ev ▷ (N.obj ⊗ N.obj)) ≫ (𝟙_ C ◁ N.mul) := by
          rw [MonoidalCategory.associator_inv_naturality_right_assoc,
            MonoidalCategory.whisker_exchange]
        rw [reassoc_of% ex]
        monoidal

/-- For a unital action, the unit followed by the curried action is the adjoint evaluation. -/
theorem unit_jcurry (ru : (ρ_ A.M).inv ≫ (A.M ◁ N.unit) ≫ r = 𝟙 A.M) :
    N.unit ≫ jcurry A r = d.adjoint A.ev := by
  unfold jcurry
  calc N.unit ≫ (λ_ N.obj).inv ≫ (d.adjoint A.ev ▷ N.obj) ≫ (α_ A.Md A.M N.obj).hom ≫
        (A.Md ◁ r)
      = d.adjoint A.ev ≫ (A.Md ◁ ((ρ_ A.M).inv ≫ (A.M ◁ N.unit) ≫ r)) := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc]
        monoidal
    _ = d.adjoint A.ev := by rw [ru, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- For an associative dagger right action, `phiOf` is linear. -/
theorem phiOf_linear (c : ℂ)
    (ra : (A.M ◁ N.mul) ≫ r = (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) ≫ r)
    (rd : A.RDagger r) :
    (A.Md ◁ r) ≫ phiOf A r c = (α_ A.Md A.M N.obj).inv ≫ (phiOf A r c ▷ N.obj) ≫ N.mul := by
  unfold phiOf
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]
  rw [jadj_linear ra rd]

/-- For a unital action, the unit followed by the adjoint of `phiOf` is `star c` times the adjoint
    evaluation. -/
theorem unit_phiOf_adj (c : ℂ) (ru : (ρ_ A.M).inv ≫ (A.M ◁ N.unit) ≫ r = 𝟙 A.M) :
    N.unit ≫ d.adjoint (phiOf A r c) = star c • d.adjoint A.ev := by
  unfold phiOf
  rw [LinearMap.map_smulₛₗ, d.adjoint_adjoint, Linear.comp_smul, unit_jcurry ru]
  rfl

variable (A r)

/-- **The curry of `Θ = r (1 ⊗ φ)`**: `Θ` bent by the unit of `E`. At `φ = phiOf A r c_R`, with `c_R` the
scale of the right trace, it is `c_R` times the orthogonal projection of `E` onto `A = M ⊗_N Mᵛ`: it maps
the unit of `E` to `c_R` times the unit. -/
def piOf (φ : A.Md ⊗ A.M ⟶ N.obj) : A.M ⊗ A.Md ⟶ A.M ⊗ A.Md :=
  (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ (α_ (A.M ⊗ A.Md) A.M A.Md).inv ≫
    (((α_ A.M A.Md A.M).hom ≫ (A.M ◁ φ) ≫ r) ▷ A.Md)

variable {A r}

/-- **`π` acts on the wire as `Θ`** (by the snake identity). -/
theorem piOf_theta (hs : A.Snake) (φ : A.Md ⊗ A.M ⟶ N.obj) :
    (piOf A r φ ▷ A.M) ≫ A.wireAct = (α_ A.M A.Md A.M).hom ≫ (A.M ◁ φ) ≫ r := by
  have h : A.Snake := hs
  unfold Snake at h
  set Θ := (α_ A.M A.Md A.M).hom ≫ (A.M ◁ φ) ≫ r with hΘ
  calc (piOf A r φ ▷ A.M) ≫ A.wireAct
      = ((A.M ⊗ A.Md) ◁ ((λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫
          (A.M ◁ A.ev) ≫ (ρ_ A.M).hom)) ≫ Θ := by
        unfold piOf wireAct
        rw [hΘ]
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        have ex : (((α_ A.M A.Md A.M).hom ≫ (A.M ◁ φ) ≫ r) ▷ A.Md ▷ A.M) ≫
            (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) =
            (α_ ((A.M ⊗ A.Md) ⊗ A.M) A.Md A.M).hom ≫ (((A.M ⊗ A.Md) ⊗ A.M) ◁ A.ev) ≫
              (((α_ A.M A.Md A.M).hom ≫ (A.M ◁ φ) ≫ r) ▷ 𝟙_ C) := by
          rw [MonoidalCategory.associator_naturality_left_assoc,
            MonoidalCategory.whisker_exchange]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc] at ex
        rw [reassoc_of% ex]
        monoidal
    _ = Θ := by rw [h, MonoidalCategory.whiskerLeft_id, Category.id_comp]

namespace FrobeniusProbe

variable {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **The right-action data of a dagger right action** (Section 15): `φ = c j^*` and `π` the bent
`Θ`, given the Gram normalization `φ^* φ = 1` (Step 5(iii)) and the naturality of the host passage
for `π` (Step 6). -/
def rightOfDagger (N : FrobeniusAlgebra d) (r : A.M ⊗ N.obj ⟶ A.M)
    (ra : (A.M ◁ N.mul) ≫ r = (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) ≫ r)
    (ru : (ρ_ A.M).inv ≫ (A.M ◁ N.unit) ≫ r = 𝟙 A.M) (rd : A.RDagger r) (c : ℂ)
    (hcoiso : d.adjoint (phiOf A r c) ≫ phiOf A r c = 𝟙 N.obj)
    (hcpi : (piOf A r (phiOf A r c) ▷ X.DF.obj) ≫ X.c.map =
      X.c.map ≫ (X.DF.obj ◁ piOf A r (phiOf A r c))) : X.RightActionData where
  N := N
  r := r
  φ := phiOf A r c
  r_assoc := ra
  r_unit := ru
  φ_linear := phiOf_linear c ra rd
  φ_coiso := hcoiso
  π := piOf A r (phiOf A r c)
  theta_eq := piOf_theta hs _
  c_pi := hcpi

/-- **The dagger data of the right action** (Section 15). -/
def rightOfDagger_dagger (N : FrobeniusAlgebra d) (r : A.M ⊗ N.obj ⟶ A.M)
    (ra : (A.M ◁ N.mul) ≫ r = (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) ≫ r)
    (ru : (ρ_ A.M).inv ≫ (A.M ◁ N.unit) ≫ r = 𝟙 A.M) (rd : A.RDagger r) (c : ℂ)
    (hcoiso : d.adjoint (phiOf A r c) ≫ phiOf A r c = 𝟙 N.obj)
    (hcpi : (piOf A r (phiOf A r c) ▷ X.DF.obj) ≫ X.c.map =
      X.c.map ≫ (X.DF.obj ◁ piOf A r (phiOf A r c))) :
    (X.rightOfDagger N r ra ru rd c hcoiso hcpi).Dagger where
  r_dagger := rd
  s := star c
  unit_phi := unit_phiOf_adj c ru

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
