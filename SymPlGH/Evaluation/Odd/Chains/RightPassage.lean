module

public import SymPlGH.Evaluation.Odd.Chains.RightDict
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge

/-!
# The right-action passage of the descended probe (Section 15)

Lemma 15.16 and its proof (there is a unique unitary `b : P N → N P` with `χ(I ⊗ r) = (r ⊗ I)(I ⊗ b)(χ ⊗ I)`
on `P_p M N`, `r` the right action of `N` on `M`, natural for the product, unit and dagger Frobenius structure
of `N` and of `P`: the host passage maps `D ⊗ A` onto `A ⊗ D` by the opened `R_L`, so `χ` intertwines the left
`A`-action twisted by the opened `R_L` with the plain one; for `n` in `N`, `r_n` commutes with the left action
of `A`, so `Ψ := χ(I ⊗ r)(χ^* ⊗ I) : M P N → M P` is left `A`-linear, and the cancellation by `M` gives
`Ψ = (r ⊗ I)(I ⊗ b)` for a unique `b`).

`RightActionData` records the right action `r` of the opened neutral algebra `N` on the cut wire `M`,
the coisometry `φ : Mᵛ M → N` (the rescaled adjoint curry of `r`), and an element `π` of `E = M Mᵛ`
whose wire action is the left action `Θ = r(1 ⊗ φ)` of `A = M ⊗_N Mᵛ` (at the support pair `π` is
`c_R` times the orthogonal projection of `E` onto `A`), with the host passage natural for `π` ("the host
passage maps D ⊗ A onto A ⊗ D").

* `RightActionData.psi_thetaLinear`: `Ψ` is `A`-linear.
* `RightActionData.b`, `RightActionData.rAct`: the twist `b := cancel Ψ` with
  `χ (1 ⊗ r) = (r ⊗ 1)(1 ⊗ b)(χ ⊗ 1)`.
* `b_mulN`, `b_unitN`, `b_mulP`, `b_unitP`: `b` is natural for the products and units of `N` and
  of `P`.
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

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake}

/-- **The right action of the neutral algebra on the cut wire** (Section 15). -/
structure RightActionData (X : A.FrobeniusProbe hl hs) where
  N : FrobeniusAlgebra d
  r : A.M ⊗ N.obj ⟶ A.M
  φ : A.Md ⊗ A.M ⟶ N.obj
  r_assoc : (A.M ◁ N.mul) ≫ r = (α_ A.M N.obj N.obj).inv ≫ (r ▷ N.obj) ≫ r
  r_unit : (ρ_ A.M).inv ≫ (A.M ◁ N.unit) ≫ r = 𝟙 A.M
  φ_linear : (A.Md ◁ r) ≫ φ = (α_ A.Md A.M N.obj).inv ≫ (φ ▷ N.obj) ≫ N.mul
  φ_coiso : d.adjoint φ ≫ φ = 𝟙 N.obj
  π : A.M ⊗ A.Md ⟶ A.M ⊗ A.Md
  theta_eq : (π ▷ A.M) ≫ A.wireAct = (α_ A.M A.Md A.M).hom ≫ (A.M ◁ φ) ≫ r
  c_pi : (π ▷ X.DF.obj) ≫ X.c.map = X.c.map ≫ (X.DF.obj ◁ π)

namespace RightActionData

variable {X : A.FrobeniusProbe hl hs} (Rd : X.RightActionData)

/-- The right Morita datum of `M` over `N`. -/
abbrev morita : RightMorita d where
  M := A.M
  Md := A.Md
  N := Rd.N
  r := Rd.r
  φ := Rd.φ
  r_assoc := Rd.r_assoc
  r_unit := Rd.r_unit
  φ_linear := Rd.φ_linear
  φ_coiso := Rd.φ_coiso

/-- The action `Θ` of `E` on `M Y` through `A`. -/
def thetaOn (Y : C) : (A.M ⊗ A.Md) ⊗ (A.M ⊗ Y) ⟶ A.M ⊗ Y :=
  (α_ (A.M ⊗ A.Md) A.M Y).inv ≫ (Rd.morita.theta ▷ Y)

/-- `Ψ = χ (1_D ⊗ r)(χ^* ⊗ 1_N) : M (P N) → M P`. -/
def psi : A.M ⊗ (X.P ⊗ Rd.N.obj) ⟶ A.M ⊗ X.P :=
  (α_ A.M X.P Rd.N.obj).inv ≫ (d.adjoint X.chiL ▷ Rd.N.obj) ≫ (α_ X.DF.obj A.M Rd.N.obj).hom ≫
    (X.DF.obj ◁ Rd.r) ≫ X.chiL

/-- The coaction of the Morita data is `π` whiskered by `M`, followed by the wire action. -/
theorem theta_def : Rd.morita.theta = (Rd.π ▷ A.M) ≫ A.wireAct := by
  rw [Rd.theta_eq]; rfl

/-- The comparison `chiL` intertwines the transported coaction with the coaction on `P`. -/
theorem chi_theta :
    transportRaw X.c Rd.morita.theta ≫ X.chiL = ((A.M ⊗ A.Md) ◁ X.chiL) ≫ Rd.thetaOn X.P := by
  have t : (Rd.π ▷ (X.DF.obj ⊗ A.M)) ≫ transportRaw X.c A.wireAct =
      transportRaw X.c Rd.morita.theta := by
    rw [Rd.theta_def]
    calc (Rd.π ▷ (X.DF.obj ⊗ A.M)) ≫ transportRaw X.c A.wireAct
        = (α_ (A.M ⊗ A.Md) X.DF.obj A.M).inv ≫ (((Rd.π ▷ X.DF.obj) ≫ X.c.map) ▷ A.M) ≫
            (α_ X.DF.obj (A.M ⊗ A.Md) A.M).hom ≫ (X.DF.obj ◁ A.wireAct) := by
          unfold transportRaw; monoidal
      _ = (α_ (A.M ⊗ A.Md) X.DF.obj A.M).inv ≫ ((X.c.map ≫ (X.DF.obj ◁ Rd.π)) ▷ A.M) ≫
            (α_ X.DF.obj (A.M ⊗ A.Md) A.M).hom ≫ (X.DF.obj ◁ A.wireAct) := by rw [Rd.c_pi]
      _ = _ := by unfold transportRaw; monoidal
  rw [← t, Category.assoc, X.chiL_linear, ← MonoidalCategory.whisker_exchange_assoc]
  unfold thetaOn wireOn
  rw [Rd.theta_def]
  monoidal

/-- The adjoint comparison intertwines the coaction on `P` with the transported coaction. -/
theorem chiAdj_theta :
    Rd.thetaOn X.P ≫ d.adjoint X.chiL =
      ((A.M ⊗ A.Md) ◁ d.adjoint X.chiL) ≫ transportRaw X.c Rd.morita.theta := by
  have u1 := X.chiL_unitary.1
  have u2 := X.chiL_unitary.2
  calc Rd.thetaOn X.P ≫ d.adjoint X.chiL
      = ((A.M ⊗ A.Md) ◁ (d.adjoint X.chiL ≫ X.chiL)) ≫ Rd.thetaOn X.P ≫ d.adjoint X.chiL := by
        rw [u2, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = ((A.M ⊗ A.Md) ◁ d.adjoint X.chiL) ≫ (transportRaw X.c Rd.morita.theta ≫ X.chiL) ≫
          d.adjoint X.chiL := by
        rw [Rd.chi_theta]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [Category.assoc, u1, Category.comp_id]

/-- **`Ψ` is left `A`-linear** (Proof Step 6). -/
theorem psi_thetaLinear : Rd.morita.ThetaLinear Rd.psi := by
  have tr : Rd.thetaOn Rd.N.obj ≫ Rd.r = ((A.M ⊗ A.Md) ◁ Rd.r) ≫ Rd.morita.theta := by
    have h := Rd.morita.theta_r
    unfold thetaOn
    rw [h]; simp only [Category.assoc]
  have E' : transportRaw X.c (Rd.thetaOn Rd.N.obj) ≫ (X.DF.obj ◁ Rd.r) =
      ((A.M ⊗ A.Md) ◁ (X.DF.obj ◁ Rd.r)) ≫ transportRaw X.c Rd.morita.theta :=
    transportRaw_map X.c _ _ Rd.r tr
  have S1 : (transportRaw X.c Rd.morita.theta ▷ Rd.N.obj) ≫ (α_ X.DF.obj A.M Rd.N.obj).hom =
      (α_ (A.M ⊗ A.Md) (X.DF.obj ⊗ A.M) Rd.N.obj).hom ≫
        ((A.M ⊗ A.Md) ◁ (α_ X.DF.obj A.M Rd.N.obj).hom) ≫
        transportRaw X.c (Rd.thetaOn Rd.N.obj) := by
    unfold transportRaw thetaOn; monoidal
  suffices key : Rd.thetaOn (X.P ⊗ Rd.N.obj) ≫ Rd.psi = ((A.M ⊗ A.Md) ◁ Rd.psi) ≫ Rd.thetaOn X.P by
    unfold RightMorita.ThetaLinear
    unfold thetaOn at key
    simpa only [Category.assoc] using key.symm
  calc Rd.thetaOn (X.P ⊗ Rd.N.obj) ≫ Rd.psi
      = ((A.M ⊗ A.Md) ◁ (α_ A.M X.P Rd.N.obj).inv) ≫
          (α_ (A.M ⊗ A.Md) (A.M ⊗ X.P) Rd.N.obj).inv ≫
          ((Rd.thetaOn X.P ≫ d.adjoint X.chiL) ▷ Rd.N.obj) ≫ (α_ X.DF.obj A.M Rd.N.obj).hom ≫
          (X.DF.obj ◁ Rd.r) ≫ X.chiL := by
        unfold thetaOn psi; monoidal
    _ = ((A.M ⊗ A.Md) ◁ (α_ A.M X.P Rd.N.obj).inv) ≫
          (α_ (A.M ⊗ A.Md) (A.M ⊗ X.P) Rd.N.obj).inv ≫
          ((((A.M ⊗ A.Md) ◁ d.adjoint X.chiL) ≫ transportRaw X.c Rd.morita.theta) ▷
            Rd.N.obj) ≫ (α_ X.DF.obj A.M Rd.N.obj).hom ≫
          (X.DF.obj ◁ Rd.r) ≫ X.chiL := by rw [Rd.chiAdj_theta]
    _ = ((A.M ⊗ A.Md) ◁ ((α_ A.M X.P Rd.N.obj).inv ≫ (d.adjoint X.chiL ▷ Rd.N.obj))) ≫
          (α_ (A.M ⊗ A.Md) (X.DF.obj ⊗ A.M) Rd.N.obj).inv ≫
          ((transportRaw X.c Rd.morita.theta ▷ Rd.N.obj) ≫ (α_ X.DF.obj A.M Rd.N.obj).hom) ≫
          (X.DF.obj ◁ Rd.r) ≫ X.chiL := by monoidal
    _ = ((A.M ⊗ A.Md) ◁ ((α_ A.M X.P Rd.N.obj).inv ≫ (d.adjoint X.chiL ▷ Rd.N.obj) ≫
          (α_ X.DF.obj A.M Rd.N.obj).hom)) ≫
          (transportRaw X.c (Rd.thetaOn Rd.N.obj) ≫ (X.DF.obj ◁ Rd.r)) ≫ X.chiL := by
        rw [S1]; monoidal
    _ = ((A.M ⊗ A.Md) ◁ ((α_ A.M X.P Rd.N.obj).inv ≫ (d.adjoint X.chiL ▷ Rd.N.obj) ≫
          (α_ X.DF.obj A.M Rd.N.obj).hom ≫ (X.DF.obj ◁ Rd.r))) ≫
          (transportRaw X.c Rd.morita.theta ≫ X.chiL) := by
        rw [E']; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((A.M ⊗ A.Md) ◁ Rd.psi) ≫ Rd.thetaOn X.P := by
        rw [Rd.chi_theta]; unfold psi
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The right-action passage** `b : P N → N P` (Section 15): `b := cancel Ψ`. -/
def b : X.P ⊗ Rd.N.obj ⟶ Rd.N.obj ⊗ X.P := Rd.morita.cancel Rd.psi

/-- The lift of the comparison `b` is the right passage `psi`. -/
theorem lift_b : Rd.morita.lift Rd.b = Rd.psi :=
  (Rd.morita.eq_lift_cancel Rd.psi Rd.psi_thetaLinear).symm

/-- **The defining identity of `b`**: `χ (1_D ⊗ r) = (r ⊗ 1)(1_M ⊗ b)(χ ⊗ 1_N)` (Section 15). -/
theorem rAct : Rd.morita.RAct X.chiL Rd.b := by
  unfold RightMorita.RAct
  rw [Rd.lift_b]
  have u1 := X.chiL_unitary.1
  have c1 : (X.chiL ▷ Rd.N.obj) ≫ (d.adjoint X.chiL ▷ Rd.N.obj) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, u1, MonoidalCategory.id_whiskerRight]
  unfold psi
  simp only [Iso.hom_inv_id_assoc, reassoc_of% c1, Iso.inv_hom_id_assoc]

/-- **`b` is natural for the product of `N`.** -/
theorem b_mulN : (X.P ◁ Rd.N.mul) ≫ Rd.b = (α_ X.P Rd.N.obj Rd.N.obj).inv ≫ (Rd.b ▷ Rd.N.obj) ≫
    (α_ Rd.N.obj X.P Rd.N.obj).hom ≫ (Rd.N.obj ◁ Rd.b) ≫ (α_ Rd.N.obj Rd.N.obj X.P).inv ≫
      (Rd.N.mul ▷ X.P) :=
  RightMorita.RAct.mul_nat X.chiL_dictUnitary Rd.rAct

/-- **`b` is natural for the unit of `N`**: `b(x ⊗ 1) = 1 ⊗ x`. -/
theorem b_unitN : (ρ_ X.P).inv ≫ (X.P ◁ Rd.N.unit) ≫ Rd.b = (λ_ X.P).inv ≫ (Rd.N.unit ▷ X.P) :=
  RightMorita.RAct.unit_nat X.chiL_dictUnitary Rd.rAct

/-- **`b` is natural for the product of `P`.** -/
theorem b_mulP (he : A.EvNorm) : (X.mulP ▷ Rd.N.obj) ≫ Rd.b =
    Rd.morita.tensTwist Rd.b Rd.b ≫ (Rd.N.obj ◁ X.mulP) :=
  RightMorita.RAct.transfer (MoritaDict.tens_unitary X.chiL_dictUnitary X.chiL_dictUnitary)
    (X.rel_mul he) (Rd.rAct.tens Rd.rAct) Rd.rAct

/-- **`b` is natural for the unit of `P`.** -/
theorem b_unitP (he : A.EvNorm) : (X.unitP ▷ Rd.N.obj) ≫ Rd.b =
    Rd.morita.unitTwist ≫ (Rd.N.obj ◁ X.unitP) :=
  RightMorita.RAct.transfer MoritaDict.unitDict_unitary (X.rel_unit he)
    RightMorita.RAct.unitDict Rd.rAct

end RightActionData

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
