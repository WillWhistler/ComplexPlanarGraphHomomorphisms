module

public import SymPlGH.Evaluation.Odd.Chains.RightCancel
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed

/-!
# The Morita cancellation of the corner of the wire over the corner algebra (Lemma 15.16 Steps 5–6)

See Lemma 15.16 and its proof (`A := pNp`, and `M := pW` is an invertible `A`-`N` bimodule; `pWp` is an
invertible `A`-bimodule, so `pWp ⊗_A −` is faithful, and the uniqueness of `b` on `D ⊗ pWp ⊗ A` gives `b = F(R_L)`
on `A`).

Let `R` be a right Morita datum of `M` over `N` (`φ : Mᵛ ⊗ M → N` right linear and coisometric), `p` an
endomorphism of the unit, `ιp : Mp → M` an isometry onto the right action of `p` on `M`, `ιd : Mdp → Mᵛ`
an isometry onto the left action of `p` on `Mᵛ`, and `i_A : A → N` an isometry onto `l(p) r(p)` that is
multiplicative and unital up to a scalar `s ≠ 0` for a special dagger Frobenius algebra `A`. If the right
action of `N` restricts through `ιp ⊗ i_A` to a map `r_S : Mp ⊗ A → Mp`, then:

* `RightMorita.corner`: `Mp` with the action `s⁻¹ r_S` of `A` and `φ_p = (ιd ⊗ ιp) φ i_A^*` is a right
  Morita datum: `φ_p` is right linear by the linearity of `φ`, and coisometric because `φ` carries the
  left action of `p` on `Mᵛ` and the right action of `p` on `M` to `l(p) r(p)` on `N`
  (`phi_unitLeft`, `phi_unitRight`);
* `RightMorita.corner_lift_injective`: the maps `(r_S ⊗ 1)(1_Mp ⊗ β)` determine `β` (the hypothesis
  `hinj` of `b_restrict_of_keep`).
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

namespace CornerRightMorita

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  simp only [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight]
  exact whisker_exchange (d.adjoint f) (d.adjoint g)

/-- An isometry is a monomorphism. -/
theorem cancel_isometry {X Y Z : C} (ι : Y ⟶ Z) (hι : ι ≫ d.adjoint ι = 𝟙 Y) {f g : X ⟶ Y}
    (h : f ≫ ι = g ≫ ι) : f = g := by
  have := congrArg (· ≫ d.adjoint ι) h
  simpa only [Category.assoc, hι, Category.comp_id] using this

end CornerRightMorita

namespace RightMorita

variable (R : RightMorita d)

/-- The right action of an endomorphism of the unit through the unit of `N`. -/
theorem unitRight_eq (p : 𝟙_ C ⟶ 𝟙_ C) :
    unitRight p R.M = (ρ_ R.M).inv ≫ (R.M ◁ (p ≫ R.N.unit)) ≫ R.r := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, R.unit_r]
  rfl

/-- The right action of an endomorphism of the unit on `N` through its product. -/
theorem unitRight_N (p : 𝟙_ C ⟶ 𝟙_ C) :
    unitRight p R.N.obj = (ρ_ R.N.obj).inv ≫ (R.N.obj ◁ (p ≫ R.N.unit)) ≫ R.N.mul := by
  have h : (R.N.obj ◁ R.N.unit) ≫ R.N.mul = (ρ_ R.N.obj).hom := by
    calc (R.N.obj ◁ R.N.unit) ≫ R.N.mul =
        (ρ_ R.N.obj).hom ≫ ((ρ_ R.N.obj).inv ≫ (R.N.obj ◁ R.N.unit) ≫ R.N.mul) := by simp
      _ = (ρ_ R.N.obj).hom := by rw [R.N.mul_unit, Category.comp_id]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h]
  rfl

/-- `φ` against a vector on the right factor, through the action. -/
theorem phi_vector (q : 𝟙_ C ⟶ R.N.obj) :
    (R.Md ◁ ((ρ_ R.M).inv ≫ (R.M ◁ q) ≫ R.r)) ≫ R.φ =
      R.φ ≫ (ρ_ R.N.obj).inv ≫ (R.N.obj ◁ q) ≫ R.N.mul := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [R.φ_linear]
  have e : (R.Md ◁ (ρ_ R.M).inv) ≫ (R.Md ◁ R.M ◁ q) ≫ (α_ R.Md R.M R.N.obj).inv ≫
      (R.φ ▷ R.N.obj) = R.φ ≫ (ρ_ R.N.obj).inv ≫ (R.N.obj ◁ q) := by
    calc (R.Md ◁ (ρ_ R.M).inv) ≫ (R.Md ◁ R.M ◁ q) ≫ (α_ R.Md R.M R.N.obj).inv ≫ (R.φ ▷ R.N.obj)
        = (ρ_ (R.Md ⊗ R.M)).inv ≫ ((R.Md ⊗ R.M) ◁ q) ≫ (R.φ ▷ R.N.obj) := by
          monoidal
      _ = (ρ_ (R.Md ⊗ R.M)).inv ≫ (R.φ ▷ 𝟙_ C) ≫ (R.N.obj ◁ q) := by
          rw [MonoidalCategory.whisker_exchange]
      _ = _ := by rw [MonoidalCategory.rightUnitor_inv_naturality_assoc]
  rw [reassoc_of% e]

/-- **`φ` carries the right action of `p` on `M` to the right action of `p` on `N`.** -/
theorem phi_unitRight (p : 𝟙_ C ⟶ 𝟙_ C) :
    (R.Md ◁ unitRight p R.M) ≫ R.φ = R.φ ≫ unitRight p R.N.obj := by
  rw [R.unitRight_eq p, R.unitRight_N p, R.phi_vector]

/-- **`φ` carries the left action of `p` on `Mᵛ` to the left action of `p` on `N`.** -/
theorem phi_unitLeft (p : 𝟙_ C ⟶ 𝟙_ C) :
    (unitLeft p R.Md ▷ R.M) ≫ R.φ = R.φ ≫ unitLeft p R.N.obj := by
  rw [unitLeft_whiskerRight, unitLeft_natural]

section Corner

variable (p : 𝟙_ C ⟶ 𝟙_ C) {Mp Mdp : C} (ιp : Mp ⟶ R.M) (hιp : ιp ≫ d.adjoint ιp = 𝟙 Mp)
  (hιr : d.adjoint ιp ≫ ιp = unitRight p R.M) (ιd : Mdp ⟶ R.Md)
  (hιd : ιd ≫ d.adjoint ιd = 𝟙 Mdp) (hιdr : d.adjoint ιd ≫ ιd = unitLeft p R.Md)
  (Na : FrobeniusAlgebra d) (iA : Na.obj ⟶ R.N.obj) (hiA : iA ≫ d.adjoint iA = 𝟙 Na.obj)
  (hrange : d.adjoint iA ≫ iA = unitLeft p R.N.obj ≫ unitRight p R.N.obj)
  (hAl : iA ≫ unitLeft p R.N.obj = iA) (hAr : iA ≫ unitRight p R.N.obj = iA)
  (s : ℂ) (hs : s ≠ 0) (hmul : (iA ⊗ₘ iA) ≫ R.N.mul = s • (Na.mul ≫ iA))
  (hunit : Na.unit ≫ iA = s • (p ≫ R.N.unit)) (rS : Mp ⊗ Na.obj ⟶ Mp)
  (hrS : (ιp ▷ Na.obj) ≫ (R.M ◁ iA) ≫ R.r = rS ≫ ιp)

include hιp hιr in
/-- The corner isometry of `M` is fixed by the right action of `p`. -/
theorem isometry_unitRight : ιp ≫ unitRight p R.M = ιp := by
  rw [← hιr, ← Category.assoc, hιp, Category.id_comp]

include hιd hιdr in
/-- The corner isometry of `Mᵛ` is fixed by the left action of `p`. -/
theorem isometry_unitLeft : ιd ≫ unitLeft p R.Md = ιd := by
  rw [← hιdr, ← Category.assoc, hιd, Category.id_comp]

include hιp hιr hιd hιdr hrange in
/-- The image of `Mdp ⊗ Mp` under `φ` lies in the range of `i_A`. -/
theorem phi_corner_range :
    (ιd ⊗ₘ ιp) ≫ R.φ ≫ d.adjoint iA ≫ iA = (ιd ⊗ₘ ιp) ≫ R.φ := by
  rw [hrange, ← Category.assoc R.φ, ← R.phi_unitLeft p, Category.assoc, ← R.phi_unitRight p,
    ← Category.assoc (unitLeft p R.Md ▷ R.M), ← MonoidalCategory.tensorHom_def,
    ← Category.assoc (ιd ⊗ₘ ιp), MonoidalCategory.tensorHom_comp_tensorHom,
    isometry_unitLeft R p ιd hιd hιdr, isometry_unitRight R p ιp hιp hιr]

include hιp hrS hmul hs in
/-- Associativity of the corner action up to the scalar `s`. -/
theorem corner_assoc_aux :
    (Mp ◁ Na.mul) ≫ rS = s⁻¹ • ((α_ Mp Na.obj Na.obj).inv ≫ (rS ▷ Na.obj) ≫ rS) := by
  apply CornerRightMorita.cancel_isometry ιp hιp
  have hm : Na.mul ≫ iA = s⁻¹ • ((iA ⊗ₘ iA) ≫ R.N.mul) := by
    rw [hmul, smul_smul, inv_mul_cancel₀ hs, one_smul]
  calc ((Mp ◁ Na.mul) ≫ rS) ≫ ιp
      = (Mp ◁ Na.mul) ≫ (ιp ▷ Na.obj) ≫ (R.M ◁ iA) ≫ R.r := by rw [Category.assoc, ← hrS]
    _ = (ιp ▷ (Na.obj ⊗ Na.obj)) ≫ (R.M ◁ (Na.mul ≫ iA)) ≫ R.r := by
        rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = s⁻¹ • ((ιp ▷ (Na.obj ⊗ Na.obj)) ≫ (R.M ◁ (iA ⊗ₘ iA)) ≫ (R.M ◁ R.N.mul) ≫ R.r) := by
        rw [hm, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = s⁻¹ • ((ιp ▷ (Na.obj ⊗ Na.obj)) ≫ (R.M ◁ (iA ⊗ₘ iA)) ≫ (α_ R.M R.N.obj R.N.obj).inv ≫
          (R.r ▷ R.N.obj) ≫ R.r) := by rw [R.r_assoc]
    _ = s⁻¹ • ((α_ Mp Na.obj Na.obj).inv ≫ ((ιp ▷ Na.obj) ▷ Na.obj) ≫ ((R.M ◁ iA) ▷ Na.obj) ≫
          ((R.M ⊗ R.N.obj) ◁ iA) ≫ (R.r ▷ R.N.obj) ≫ R.r) := by
        congr 1
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
        monoidal
    _ = s⁻¹ • ((α_ Mp Na.obj Na.obj).inv ≫ (((ιp ▷ Na.obj) ≫ (R.M ◁ iA) ≫ R.r) ▷ Na.obj) ≫
          (R.M ◁ iA) ≫ R.r) := by
        rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.comp_whiskerRight,
          MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
    _ = (s⁻¹ • ((α_ Mp Na.obj Na.obj).inv ≫ (rS ▷ Na.obj) ≫ rS)) ≫ ιp := by
        rw [hrS, Linear.smul_comp, MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
        rw [hrS]

include hιp hιr hrS hunit hs in
/-- Unitality of the corner action up to the scalar `s`. -/
theorem corner_unit_aux :
    (ρ_ Mp).inv ≫ (Mp ◁ Na.unit) ≫ rS = s • 𝟙 Mp := by
  apply CornerRightMorita.cancel_isometry ιp hιp
  rw [Category.assoc, Category.assoc, ← hrS, Linear.smul_comp, Category.id_comp]
  calc (ρ_ Mp).inv ≫ (Mp ◁ Na.unit) ≫ (ιp ▷ Na.obj) ≫ (R.M ◁ iA) ≫ R.r
      = (ρ_ Mp).inv ≫ (ιp ▷ 𝟙_ C) ≫ (R.M ◁ (Na.unit ≫ iA)) ≫ R.r := by
        rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = s • (ιp ≫ (ρ_ R.M).inv ≫ (R.M ◁ (p ≫ R.N.unit)) ≫ R.r) := by
        rw [hunit, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
          Linear.comp_smul, MonoidalCategory.rightUnitor_inv_naturality_assoc]
    _ = s • ιp := by rw [← R.unitRight_eq p, isometry_unitRight R p ιp hιp hιr]

include hιp hιr hιd hιdr hiA hrange hrS hmul in
/-- Linearity of the corner comparison up to the scalar `s`. -/
theorem corner_linear_aux :
    (Mdp ◁ rS) ≫ (ιd ⊗ₘ ιp) ≫ R.φ ≫ d.adjoint iA =
      s • ((α_ Mdp Mp Na.obj).inv ≫ (((ιd ⊗ₘ ιp) ≫ R.φ ≫ d.adjoint iA) ▷ Na.obj) ≫ Na.mul) := by
  have hr := phi_corner_range R p ιp hιp hιr ιd hιd hιdr Na iA hrange
  have key : (Mdp ◁ rS) ≫ (ιd ⊗ₘ ιp) ≫ R.φ =
      (α_ Mdp Mp Na.obj).inv ≫ (((ιd ⊗ₘ ιp) ≫ R.φ) ▷ Na.obj) ≫ (R.N.obj ◁ iA) ≫ R.N.mul := by
    calc (Mdp ◁ rS) ≫ (ιd ⊗ₘ ιp) ≫ R.φ
        = (ιd ▷ (Mp ⊗ Na.obj)) ≫ (R.Md ◁ (rS ≫ ιp)) ≫ R.φ := by
          simp only [MonoidalCategory.tensorHom_def, Category.assoc]
          rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (ιd ▷ (Mp ⊗ Na.obj)) ≫ (R.Md ◁ ((ιp ▷ Na.obj) ≫ (R.M ◁ iA))) ≫
            (α_ R.Md R.M R.N.obj).inv ≫ (R.φ ▷ R.N.obj) ≫ R.N.mul := by
          rw [← hrS, ← Category.assoc (ιp ▷ Na.obj), MonoidalCategory.whiskerLeft_comp_assoc,
            R.φ_linear]
      _ = (α_ Mdp Mp Na.obj).inv ≫ ((ιd ⊗ₘ ιp) ▷ Na.obj) ≫ ((R.Md ⊗ R.M) ◁ iA) ≫
            (R.φ ▷ R.N.obj) ≫ R.N.mul := by
          rw [MonoidalCategory.tensorHom_def]
          monoidal
      _ = _ := by
          rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.comp_whiskerRight,
            Category.assoc]
  have key2 : (((ιd ⊗ₘ ιp) ≫ R.φ) ▷ Na.obj) ≫ (R.N.obj ◁ iA) ≫ R.N.mul ≫ d.adjoint iA =
      s • ((((ιd ⊗ₘ ιp) ≫ R.φ ≫ d.adjoint iA) ▷ Na.obj) ≫ Na.mul) := by
    have e : (ιd ⊗ₘ ιp) ≫ R.φ = ((ιd ⊗ₘ ιp) ≫ R.φ ≫ d.adjoint iA) ≫ iA := by
      rw [Category.assoc, Category.assoc, hr]
    rw [e, MonoidalCategory.comp_whiskerRight, Category.assoc,
      ← MonoidalCategory.tensorHom_def_assoc, reassoc_of% hmul, Linear.smul_comp,
      Linear.comp_smul, Category.assoc, hiA, Category.comp_id]
  rw [← Category.assoc (Mdp ◁ rS), ← Category.assoc ((Mdp ◁ rS) ≫ (ιd ⊗ₘ ιp)), Category.assoc (Mdp ◁ rS),
    key]
  simp only [Category.assoc]
  rw [key2, Linear.comp_smul]

include hιr hιdr hiA hAl hAr in
/-- The corner comparison is a coisometry. -/
theorem corner_coiso_aux :
    d.adjoint ((ιd ⊗ₘ ιp) ≫ R.φ ≫ d.adjoint iA) ≫ ((ιd ⊗ₘ ιp) ≫ R.φ ≫ d.adjoint iA) = 𝟙 Na.obj := by
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, CornerRightMorita.adjoint_tensorHom]
  simp only [Category.assoc]
  rw [← Category.assoc (d.adjoint ιd ⊗ₘ d.adjoint ιp) (ιd ⊗ₘ ιp),
    MonoidalCategory.tensorHom_comp_tensorHom, hιdr, hιr, MonoidalCategory.tensorHom_def,
    Category.assoc, reassoc_of% (R.phi_unitRight p), reassoc_of% (R.phi_unitLeft p)]
  rw [← Category.assoc (d.adjoint R.φ), R.φ_coiso, Category.id_comp, ← Category.assoc iA, hAl,
    ← Category.assoc iA, hAr, hiA]

/-- **The corner right Morita datum** (in the proof of Lemma 15.16): `Mp` over `A` with the action `s⁻¹ r_S` and
`φ_p = (ιd ⊗ ιp) φ i_A^*`. -/
def corner : RightMorita d where
  M := Mp
  Md := Mdp
  N := Na
  r := s⁻¹ • rS
  φ := (ιd ⊗ₘ ιp) ≫ R.φ ≫ d.adjoint iA
  r_assoc := by
    rw [Linear.comp_smul, corner_assoc_aux R ιp hιp Na iA s hs hmul rS hrS]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
  r_unit := by
    rw [Linear.comp_smul, Linear.comp_smul, corner_unit_aux R p ιp hιp hιr Na iA s hs hunit rS hrS,
      smul_smul, inv_mul_cancel₀ hs, one_smul]
  φ_linear := by
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      corner_linear_aux R p ιp hιp hιr ιd hιd hιdr Na iA hiA hrange s hmul rS hrS, smul_smul,
      inv_mul_cancel₀ hs, one_smul]
  φ_coiso := corner_coiso_aux R p ιp hιr ιd hιdr Na iA hiA hAl hAr

/-- The lift through the corner Morita data is `s⁻¹` times the corner action. -/
theorem corner_lift {X Y : C} (β : X ⟶ Na.obj ⊗ Y) :
    (corner R p ιp hιp hιr ιd hιd hιdr Na iA hiA hrange hAl hAr s hs hmul hunit rS hrS).lift β =
      s⁻¹ • ((Mp ◁ β) ≫ (α_ Mp Na.obj Y).inv ≫ (rS ▷ Y)) := by
  unfold lift
  change (Mp ◁ β) ≫ (α_ Mp Na.obj Y).inv ≫ ((s⁻¹ • rS) ▷ Y) = _
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.comp_smul]

include hιp hιr hιd hιdr hiA hrange hAl hAr hs hmul hunit hrS in
/-- **The corner of the wire cancels against the corner algebra** (Lemma 15.16): the maps `(r_S ⊗ 1)(1_Mp ⊗ β)`
determine `β`. -/
theorem corner_lift_injective {X Y : C} (β β' : X ⟶ Na.obj ⊗ Y)
    (h : (Mp ◁ β) ≫ (α_ Mp Na.obj Y).inv ≫ (rS ▷ Y) = (Mp ◁ β') ≫ (α_ Mp Na.obj Y).inv ≫ (rS ▷ Y)) :
    β = β' := by
  apply (corner R p ιp hιp hιr ιd hιd hιdr Na iA hiA hrange hAl hAr s hs hmul hunit rS hrS).lift_injective
  rw [corner_lift, corner_lift, h]

end Corner

end RightMorita

section Restrict

variable (p : 𝟙_ C ⟶ 𝟙_ C)

/-- **The right action of `N` restricted to the corner** (Lemma 15.16, `hrS`): if the inclusion
`c_I : Y → W` carries an action `act` of `P` on `Y` to the action `r_W` of `N` on `W` through
`J : P → N`, up to a scalar `s`, then the cut action `(ι_M ⊗ 1) r_W ι_M^*` of `N` on `M = pW`,
restricted through `ιp = κ c_I ι_M^*` and `i_A = k J`, is the cut `s (κ ⊗ k) act κ^*` followed by `ιp`. -/
theorem cornerRestrict_act {W Y P N M Mp E : C} (ιM : M ⟶ W) (hιM : d.adjoint ιM ≫ ιM = unitLeft p W)
    (κ : Mp ⟶ Y) (hκ1 : κ ≫ d.adjoint κ = 𝟙 Mp) (hκ : d.adjoint κ ≫ κ = unitLeft p Y)
    (cI : Y ⟶ W) (J : P ⟶ N) (k : E ⟶ P) (act : Y ⊗ P ⟶ Y) (rW : W ⊗ N ⟶ W) (s : ℂ)
    (hact : (cI ⊗ₘ J) ≫ rW = s • (act ≫ cI)) :
    ((κ ≫ cI ≫ d.adjoint ιM) ▷ E) ≫ (M ◁ (k ≫ J)) ≫ ((ιM ▷ N) ≫ rW ≫ d.adjoint ιM) =
      (s • ((κ ⊗ₘ k) ≫ act ≫ d.adjoint κ)) ≫ κ ≫ cI ≫ d.adjoint ιM := by
  have hκp : κ ≫ unitLeft p Y = κ := by rw [← hκ, ← Category.assoc, hκ1, Category.id_comp]
  have lhs : ((κ ≫ cI ≫ d.adjoint ιM) ▷ E) ≫ (M ◁ (k ≫ J)) ≫ ((ιM ▷ N) ≫ rW ≫ d.adjoint ιM) =
      (κ ⊗ₘ k) ≫ (cI ⊗ₘ J) ≫ rW ≫ d.adjoint ιM := by
    have e1 : ((κ ≫ cI ≫ d.adjoint ιM) ▷ E) ≫ (M ◁ (k ≫ J)) ≫ (ιM ▷ N) =
        (κ ≫ cI ≫ d.adjoint ιM ≫ ιM) ⊗ₘ (k ≫ J) := by
      rw [← MonoidalCategory.tensorHom_def_assoc, ← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      simp only [Category.assoc]
    have e2 : κ ≫ cI ≫ d.adjoint ιM ≫ ιM = κ ≫ cI := by
      rw [hιM, ← unitLeft_natural, ← Category.assoc, hκp]
    rw [reassoc_of% e1, e2, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  have h3 : (κ ⊗ₘ k) ≫ act ≫ unitLeft p Y = (κ ⊗ₘ k) ≫ act := by
    rw [← unitLeft_natural p act, ← unitLeft_whiskerRight, ← Category.assoc,
      ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, hκp, Category.comp_id]
  rw [lhs, reassoc_of% hact, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp]
  congr 1
  simp only [Category.assoc]
  rw [← Category.assoc (d.adjoint κ) κ, hκ, reassoc_of% h3]

/-- **The corner inclusion is multiplicative up to the scalar of `J`**: if `k` splits a corner
subalgebra (`(k ⊗ k) m_P = m_E k`) and `(J ⊗ J) m_N = s m_P J`, then
`(i_A ⊗ i_A) m_N = s m_E i_A` for `i_A = k J`. -/
theorem cornerRestrict_mul {E P N : C} (k : E ⟶ P) (J : P ⟶ N) (mE : E ⊗ E ⟶ E) (mP : P ⊗ P ⟶ P)
    (mN : N ⊗ N ⟶ N) (s : ℂ) (hk : (k ⊗ₘ k) ≫ mP = mE ≫ k) (hJ : (J ⊗ₘ J) ≫ mN = s • (mP ≫ J)) :
    ((k ≫ J) ⊗ₘ (k ≫ J)) ≫ mN = s • (mE ≫ k ≫ J) := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hJ, Linear.comp_smul,
    reassoc_of% hk]

/-- **The corner inclusion is unital up to the scalar of `J`**: if `u_E k = u_P l(p)` and
`u_P J = s u_N`, then `u_E k J = s p u_N`. -/
theorem cornerRestrict_unit {E P N : C} (k : E ⟶ P) (J : P ⟶ N) (uE : 𝟙_ C ⟶ E) (uP : 𝟙_ C ⟶ P)
    (uN : 𝟙_ C ⟶ N) (s : ℂ) (hk : uE ≫ k = uP ≫ unitLeft p P) (hJ : uP ≫ J = s • uN) :
    uE ≫ k ≫ J = s • (p ≫ uN) := by
  rw [reassoc_of% hk, unitLeft_natural, reassoc_of% hJ, Linear.smul_comp, ← unitLeft_natural,
    unitLeft_unit]

end Restrict

end SymPlGH.Evaluation.Odd.Chains
