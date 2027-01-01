module

public import SymPlGH.Evaluation.Odd.Chains.RightPassage
public import SymPlGH.Evaluation.Odd.Chains.WireAverage

/-!
# The right-action passage is unitary (Section 15)

Lemma 15.16 and its proof (there is a unique unitary `b : P N → N P`; since
`Tr_M(r_n^* r_(n')) = h_R^(-1) <n, n'>_N`, `h_R^(1/2) j` is an isometry; `sigma` maps `P ⊗ ran j` into
`ran j ⊗ P`, onto by unitarity and dimension, so `b` is unitary, and a dagger map as `r_(n^*) = r_n^*`).

Inputs (`RightActionData.Dagger`): the right action is a dagger action (`r^*` inserts the coproduct
of the unit of `N`), and the evaluation of `M` is a multiple of the counit of `N` read through `φ`
(`η_N` read through `φ^*` is `s` times `d^*`: the curry of the unit is the normalised coevaluation).

* `RightActionData.b_counitN`: `b` is natural for the counit of `N`. The cancellation of `M` sends
  `Ψ` to `(ε_N ⊗ 1)b`; averaging over `E` (`EndAlgebra.cancel_avg`) and transporting the average
  across the host passage reduces it to the partial trace of `r` over `M`, which is `ε_N`
  (the trace identity of Step 5(iii)).
* `RightActionData.b_mate`: `b (μ_N^* ⊗ 1)(1 ⊗ b^*) = (1 ⊗ μ_N^*)(b ⊗ 1)`, from `Ψ Ψ^*`.
* `RightActionData.b_isometry`: `b^* b = 1`.
* `RightActionData.b_unitary`: with a dimension function for which isometries between objects of
  equal dimension are unitary (`DimData`) and `N` free on both sides
  (`dim (X ⊗ N) = dim (N ⊗ X)`), `b` is unitary.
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

/-- **Finite dimension** of the opened category: a dimension function for which an isometry
between objects of equal dimension is unitary (finite-dimensional Hilbert bimodules). -/
structure DimData (d : MonoidalDagger C) where
  dim : C → ℕ
  unitary_of_isometry : ∀ {X Y : C} (f : X ⟶ Y), f ≫ d.adjoint f = 𝟙 X → dim X = dim Y →
    d.adjoint f ≫ f = 𝟙 Y

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}

namespace RightActionData

/-- **The right action is a dagger action and the curry of the unit is the coevaluation**
(Section 15). -/
structure Dagger (Rd : X.RightActionData) where
  r_dagger : d.adjoint Rd.r = (ρ_ A.M).inv ≫ (A.M ◁ (Rd.N.unit ≫ d.adjoint Rd.N.mul)) ≫
    (α_ A.M Rd.N.obj Rd.N.obj).inv ≫ (Rd.r ▷ Rd.N.obj)
  s : ℂ
  unit_phi : Rd.N.unit ≫ d.adjoint Rd.φ = s • d.adjoint A.ev

variable (Rd : X.RightActionData)

/-- The wire action is associative. -/
theorem wireOn_assoc (Y : C) : (A.mul ▷ (A.M ⊗ Y)) ≫ FrobeniusProbe.wireOn Y =
    (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ Y)).hom ≫ ((A.M ⊗ A.Md) ◁ FrobeniusProbe.wireOn Y) ≫
      FrobeniusProbe.wireOn Y := by
  have h := A.wireAct_assoc
  calc (A.mul ▷ (A.M ⊗ Y)) ≫ FrobeniusProbe.wireOn Y
      = (α_ ((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) A.M Y).inv ≫ (((A.mul ▷ A.M) ≫ A.wireAct) ▷ Y) := by
        unfold FrobeniusProbe.wireOn; monoidal
    _ = _ := by rw [h]; unfold FrobeniusProbe.wireOn; monoidal

/-- The first part of `Ψ`: `M (P N) → D (M N)`. -/
def psiIn : A.M ⊗ (X.P ⊗ Rd.N.obj) ⟶ X.DF.obj ⊗ (A.M ⊗ Rd.N.obj) :=
  (α_ A.M X.P Rd.N.obj).inv ≫ (d.adjoint X.chiL ▷ Rd.N.obj) ≫ (α_ X.DF.obj A.M Rd.N.obj).hom

/-- The last part of `Ψ`: `D (M 1) → M P`. -/
def psiOut : X.DF.obj ⊗ (A.M ⊗ 𝟙_ C) ⟶ A.M ⊗ X.P := (X.DF.obj ◁ (ρ_ A.M).hom) ≫ X.chiL

/-- The right passage factors through its input, the action and its output. -/
theorem psi_split : Rd.psi = Rd.psiIn ≫ (X.DF.obj ◁ (Rd.r ≫ (ρ_ A.M).inv)) ≫ (psiOut (X := X)) := by
  unfold psi psiIn psiOut
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The input of the right passage is linear for the wire actions. -/
theorem psiIn_linear : FrobeniusProbe.wireOn (X.P ⊗ Rd.N.obj) ≫ Rd.psiIn =
    ((A.M ⊗ A.Md) ◁ Rd.psiIn) ≫ transportRaw X.c (FrobeniusProbe.wireOn Rd.N.obj) := by
  have h := congrArg (· ▷ Rd.N.obj) X.chiAdj_linear
  simp only [MonoidalCategory.comp_whiskerRight] at h
  have h' : ((((A.M ⊗ A.Md) ◁ d.adjoint X.chiL) ▷ Rd.N.obj) ≫
      (transportRaw X.c A.wireAct ▷ Rd.N.obj)) =
      ((FrobeniusProbe.wireOn X.P ▷ Rd.N.obj) ≫ (d.adjoint X.chiL ▷ Rd.N.obj)) := h
  calc FrobeniusProbe.wireOn (X.P ⊗ Rd.N.obj) ≫ Rd.psiIn
      = (α_ (A.M ⊗ A.Md) A.M (X.P ⊗ Rd.N.obj)).inv ≫ (α_ ((A.M ⊗ A.Md) ⊗ A.M) X.P Rd.N.obj).inv ≫
          ((α_ (A.M ⊗ A.Md) A.M X.P).hom ▷ Rd.N.obj) ≫
          ((FrobeniusProbe.wireOn X.P ▷ Rd.N.obj) ≫ (d.adjoint X.chiL ▷ Rd.N.obj)) ≫
          (α_ X.DF.obj A.M Rd.N.obj).hom := by
        unfold psiIn FrobeniusProbe.wireOn; monoidal
    _ = _ := by
        rw [← h']
        unfold psiIn transportRaw FrobeniusProbe.wireOn
        monoidal

/-- The output of the right passage is linear for the wire actions. -/
theorem psiOut_linear : transportRaw X.c (FrobeniusProbe.wireOn (𝟙_ C)) ≫ (psiOut (X := X)) =
    ((A.M ⊗ A.Md) ◁ (psiOut (X := X))) ≫ FrobeniusProbe.wireOn X.P := by
  have t : transportRaw X.c (FrobeniusProbe.wireOn (𝟙_ C)) ≫ (X.DF.obj ◁ (ρ_ A.M).hom) =
      ((A.M ⊗ A.Md) ◁ (X.DF.obj ◁ (ρ_ A.M).hom)) ≫ transportRaw X.c A.wireAct :=
    transportRaw_map X.c _ _ _ (by unfold FrobeniusProbe.wireOn; monoidal)
  unfold psiOut
  rw [reassoc_of% t, X.chiL_linear]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The trace identity** (Proof Step 5(iii)): `|s|²` times the partial trace of `r` over `M` is
the counit of `N`. -/
theorem cancel_r (D : Rd.Dagger) :
    (D.s * star D.s) • A.cancel (Rd.r ≫ (ρ_ A.M).inv) = d.adjoint Rd.N.unit := by
  have up := D.unit_phi
  have pe : Rd.φ ≫ d.adjoint Rd.N.unit = star D.s • A.ev := by
    have := congrArg d.adjoint up
    simpa [d.adjoint_comp, d.adjoint_adjoint, map_smulₛₗ] using this
  have lin := Rd.φ_linear
  have e : (D.s * star D.s) • A.cancel (Rd.r ≫ (ρ_ A.M).inv) =
      (λ_ Rd.N.obj).inv ≫ ((Rd.N.unit ≫ d.adjoint Rd.φ) ▷ Rd.N.obj) ≫
        (α_ A.Md A.M Rd.N.obj).hom ≫ (A.Md ◁ (Rd.r ≫ (ρ_ A.M).inv)) ≫
        (α_ A.Md A.M (𝟙_ C)).inv ≫ ((Rd.φ ≫ d.adjoint Rd.N.unit) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
    rw [up, pe]; unfold cancel
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [mul_comm]
  rw [e]
  calc (λ_ Rd.N.obj).inv ≫ ((Rd.N.unit ≫ d.adjoint Rd.φ) ▷ Rd.N.obj) ≫
        (α_ A.Md A.M Rd.N.obj).hom ≫ (A.Md ◁ (Rd.r ≫ (ρ_ A.M).inv)) ≫
        (α_ A.Md A.M (𝟙_ C)).inv ≫ ((Rd.φ ≫ d.adjoint Rd.N.unit) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom
      = (λ_ Rd.N.obj).inv ≫ ((Rd.N.unit ≫ d.adjoint Rd.φ) ▷ Rd.N.obj) ≫
          (α_ A.Md A.M Rd.N.obj).hom ≫ ((A.Md ◁ Rd.r) ≫ Rd.φ) ≫ d.adjoint Rd.N.unit := by monoidal
    _ = (λ_ Rd.N.obj).inv ≫ ((Rd.N.unit ≫ d.adjoint Rd.φ ≫ Rd.φ) ▷ Rd.N.obj) ≫ Rd.N.mul ≫
          d.adjoint Rd.N.unit := by rw [lin]; simp
    _ = d.adjoint Rd.N.unit := by
        rw [Rd.φ_coiso, Category.comp_id, ← Category.assoc, ← Category.assoc,
          Category.assoc (λ_ _).inv, Rd.N.unit_mul, Category.id_comp]

/-- `b (ε ⊗ 1) = |s|² · cancel Ψ`. -/
theorem b_counit_cancel (D : Rd.Dagger) :
    Rd.b ≫ (d.adjoint Rd.N.unit ▷ X.P) ≫ (λ_ X.P).hom = (D.s * star D.s) • A.cancel Rd.psi := by
  have up := D.unit_phi
  have pe : Rd.φ ≫ d.adjoint Rd.N.unit = star D.s • A.ev := by
    have := congrArg d.adjoint up
    simpa [d.adjoint_comp, d.adjoint_adjoint, map_smulₛₗ] using this
  unfold b RightMorita.cancel
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc]
  change (λ_ (X.P ⊗ Rd.N.obj)).inv ≫ ((Rd.N.unit ≫ d.adjoint Rd.φ) ▷ (X.P ⊗ Rd.N.obj)) ≫
      (α_ A.Md A.M (X.P ⊗ Rd.N.obj)).hom ≫ (A.Md ◁ Rd.psi) ≫ (α_ A.Md A.M X.P).inv ≫
      ((Rd.φ ≫ d.adjoint Rd.N.unit) ▷ X.P) ≫ (λ_ X.P).hom = _
  rw [up, pe]; unfold cancel
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [mul_comm]

/-- **`b` is natural for the counit of `N`** (the trace identity of Step 5(iii)). -/
theorem b_counitN (he : A.EvNorm) (D : Rd.Dagger) :
    Rd.b ≫ (d.adjoint Rd.N.unit ▷ X.P) ≫ (λ_ X.P).hom =
      (X.P ◁ d.adjoint Rd.N.unit) ≫ (ρ_ X.P).hom := by
  rw [Rd.b_counit_cancel D, ← A.cancel_avg hl he]
  have av : avgA (FrobeniusProbe.wireOn (X.P ⊗ Rd.N.obj)) (FrobeniusProbe.wireOn X.P) Rd.psi =
      A.M ◁ ((X.P ◁ A.cancel (Rd.r ≫ (ρ_ A.M).inv)) ≫ (ρ_ X.P).hom) := by
    have ew : avgA (FrobeniusProbe.wireOn Rd.N.obj) (FrobeniusProbe.wireOn (𝟙_ C))
        (Rd.r ≫ (ρ_ A.M).inv) = A.M ◁ A.cancel (Rd.r ≫ (ρ_ A.M).inv) := by
      rw [A.eq_whiskerLeft_cancel he (avgA (FrobeniusProbe.wireOn Rd.N.obj)
        (FrobeniusProbe.wireOn (𝟙_ C)) (Rd.r ≫ (ρ_ A.M).inv)) (by
        have l := avgA_linear hl (FrobeniusProbe.wireOn Rd.N.obj) (FrobeniusProbe.wireOn (𝟙_ C))
          (wireOn_assoc Rd.N.obj) (wireOn_assoc (𝟙_ C)) (Rd.r ≫ (ρ_ A.M).inv)
        unfold ELinear; rw [← Category.assoc]; exact l), A.cancel_avg hl he]
    rw [Rd.psi_split, avgA_pre _ _ Rd.psiIn_linear, avgA_post _ _ (psiOut_linear (X := X)),
      avgA_transport hl X.c X.c_unit X.c_comul, ew]
    have u2 := X.chiL_unitary.2
    calc Rd.psiIn ≫ (X.DF.obj ◁ (A.M ◁ A.cancel (Rd.r ≫ (ρ_ A.M).inv))) ≫ (psiOut (X := X))
        = (α_ A.M X.P Rd.N.obj).inv ≫ (d.adjoint X.chiL ▷ Rd.N.obj) ≫
            ((X.DF.obj ⊗ A.M) ◁ A.cancel (Rd.r ≫ (ρ_ A.M).inv)) ≫
            (ρ_ (X.DF.obj ⊗ A.M)).hom ≫ X.chiL := by unfold psiIn psiOut; monoidal
      _ = (α_ A.M X.P Rd.N.obj).inv ≫ ((A.M ⊗ X.P) ◁ A.cancel (Rd.r ≫ (ρ_ A.M).inv)) ≫
            (ρ_ (A.M ⊗ X.P)).hom ≫ d.adjoint X.chiL ≫ X.chiL := by
          rw [← MonoidalCategory.whisker_exchange_assoc,
            MonoidalCategory.rightUnitor_naturality_assoc]
      _ = _ := by rw [u2, Category.comp_id]; monoidal
  rw [av, A.cancel_whiskerLeft he, ← Linear.smul_comp, ← MonoidalLinear.whiskerLeft_smul,
    Rd.cancel_r D]

/-- `r r^*` is the lift of the coproduct of `N`. -/
theorem r_rAdj (D : Rd.Dagger) : Rd.r ≫ d.adjoint Rd.r =
    (A.M ◁ d.adjoint Rd.N.mul) ≫ (α_ A.M Rd.N.obj Rd.N.obj).inv ≫ (Rd.r ▷ Rd.N.obj) := by
  have cr := copUnit_right Rd.N
  have ra := Rd.r_assoc
  rw [D.r_dagger]
  calc Rd.r ≫ (ρ_ A.M).inv ≫ (A.M ◁ (Rd.N.unit ≫ d.adjoint Rd.N.mul)) ≫
        (α_ A.M Rd.N.obj Rd.N.obj).inv ≫ (Rd.r ▷ Rd.N.obj)
      = (ρ_ (A.M ⊗ Rd.N.obj)).inv ≫ ((A.M ⊗ Rd.N.obj) ◁ (Rd.N.unit ≫ d.adjoint Rd.N.mul)) ≫
          (Rd.r ▷ (Rd.N.obj ⊗ Rd.N.obj)) ≫ (α_ A.M Rd.N.obj Rd.N.obj).inv ≫
          (Rd.r ▷ Rd.N.obj) := by
        rw [MonoidalCategory.rightUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc]
    _ = (ρ_ (A.M ⊗ Rd.N.obj)).inv ≫ ((A.M ⊗ Rd.N.obj) ◁ (Rd.N.unit ≫ d.adjoint Rd.N.mul)) ≫
          (α_ (A.M ⊗ Rd.N.obj) Rd.N.obj Rd.N.obj).inv ≫
          (((Rd.r ▷ Rd.N.obj) ≫ Rd.r) ▷ Rd.N.obj) := by monoidal
    _ = (A.M ◁ ((ρ_ Rd.N.obj).inv ≫ (Rd.N.obj ◁ (Rd.N.unit ≫ d.adjoint Rd.N.mul)) ≫
          (α_ Rd.N.obj Rd.N.obj Rd.N.obj).inv ≫ (Rd.N.mul ▷ Rd.N.obj))) ≫
          (α_ A.M Rd.N.obj Rd.N.obj).inv ≫ (Rd.r ▷ Rd.N.obj) := by
        rw [show (Rd.r ▷ Rd.N.obj) ≫ Rd.r = (α_ A.M Rd.N.obj Rd.N.obj).hom ≫ (A.M ◁ Rd.N.mul) ≫ Rd.r
          by rw [ra]; simp]
        monoidal
    _ = _ := by rw [cr]

/-- For dagger right-action data, the adjoint of a lift is a lift of the adjoint. -/
theorem adjoint_lift (D : Rd.Dagger) {Y Z : C} (β : Y ⟶ Rd.N.obj ⊗ Z) :
    d.adjoint (Rd.morita.lift β) = Rd.morita.lift ((λ_ Z).inv ≫
      ((Rd.N.unit ≫ d.adjoint Rd.N.mul) ▷ Z) ≫ (α_ Rd.N.obj Rd.N.obj Z).hom) ≫
        (A.M ◁ d.adjoint β) := by
  unfold RightMorita.lift
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, adjoint_associator_inv,
    Category.assoc]
  rw [D.r_dagger]
  monoidal

/-- **The mate identity of `b`**: `b (μ^* ⊗ 1)(1 ⊗ b^*) = (1 ⊗ μ^*)(b ⊗ 1)`, from `Ψ Ψ^*`. -/
theorem b_mate (D : Rd.Dagger) :
    Rd.b ≫ (d.adjoint Rd.N.mul ▷ X.P) ≫ (α_ Rd.N.obj Rd.N.obj X.P).hom ≫
      (Rd.N.obj ◁ d.adjoint Rd.b) =
    (X.P ◁ d.adjoint Rd.N.mul) ≫ (α_ X.P Rd.N.obj Rd.N.obj).inv ≫ (Rd.b ▷ Rd.N.obj) ≫
      (α_ Rd.N.obj X.P Rd.N.obj).hom := by
  apply Rd.morita.lift_injective
  have cr := copUnit_right Rd.N
  have u1 := X.chiL_unitary.1
  have L : Rd.morita.lift (Rd.b ≫ (d.adjoint Rd.N.mul ▷ X.P) ≫ (α_ Rd.N.obj Rd.N.obj X.P).hom ≫
      (Rd.N.obj ◁ d.adjoint Rd.b)) = Rd.psi ≫ d.adjoint Rd.psi := by
    rw [← Rd.lift_b, Rd.adjoint_lift D, reassoc_of% (Rd.morita.lift_comp Rd.b _),
      Rd.morita.lift_postcomp]
    congr 1
    simp only [Category.assoc]
    congr 1
    conv_lhs => rw [← cr]
    monoidal
  have R : Rd.morita.lift ((X.P ◁ d.adjoint Rd.N.mul) ≫ (α_ X.P Rd.N.obj Rd.N.obj).inv ≫
      (Rd.b ▷ Rd.N.obj) ≫ (α_ Rd.N.obj X.P Rd.N.obj).hom) = Rd.psi ≫ d.adjoint Rd.psi := by
    have w := Rd.morita.lift_whiskerRight Rd.b Rd.N.obj
    have e : (X.P ◁ d.adjoint Rd.N.mul) ≫ (α_ X.P Rd.N.obj Rd.N.obj).inv ≫ (Rd.b ▷ Rd.N.obj) ≫
        (α_ Rd.N.obj X.P Rd.N.obj).hom = ((X.P ◁ d.adjoint Rd.N.mul) ≫
        (α_ X.P Rd.N.obj Rd.N.obj).inv) ≫ ((Rd.b ▷ Rd.N.obj) ≫ (α_ Rd.N.obj X.P Rd.N.obj).hom) := by
      simp only [Category.assoc]
    rw [e, ← Rd.morita.lift_precomp, ← w, Rd.lift_b]
    have rr := Rd.r_rAdj D
    calc (Rd.morita.M ◁ ((X.P ◁ d.adjoint Rd.N.mul) ≫ (α_ X.P Rd.N.obj Rd.N.obj).inv)) ≫
          (α_ Rd.morita.M (X.P ⊗ Rd.N.obj) Rd.N.obj).inv ≫ (Rd.psi ▷ Rd.N.obj) ≫
          (α_ Rd.morita.M X.P Rd.N.obj).hom
        = (α_ A.M X.P Rd.N.obj).inv ≫ ((A.M ⊗ X.P) ◁ d.adjoint Rd.N.mul) ≫
            (d.adjoint X.chiL ▷ (Rd.N.obj ⊗ Rd.N.obj)) ≫
            (α_ (X.DF.obj ⊗ A.M) Rd.N.obj Rd.N.obj).inv ≫
            ((α_ X.DF.obj A.M Rd.N.obj).hom ▷ Rd.N.obj) ≫
            (((X.DF.obj ◁ Rd.r) ≫ X.chiL) ▷ Rd.N.obj) ≫ (α_ A.M X.P Rd.N.obj).hom := by
          unfold psi; monoidal
      _ = (α_ A.M X.P Rd.N.obj).inv ≫ (d.adjoint X.chiL ▷ Rd.N.obj) ≫
            ((X.DF.obj ⊗ A.M) ◁ d.adjoint Rd.N.mul) ≫
            (α_ (X.DF.obj ⊗ A.M) Rd.N.obj Rd.N.obj).inv ≫
            ((α_ X.DF.obj A.M Rd.N.obj).hom ▷ Rd.N.obj) ≫
            (((X.DF.obj ◁ Rd.r) ≫ X.chiL) ▷ Rd.N.obj) ≫ (α_ A.M X.P Rd.N.obj).hom := by
          rw [← MonoidalCategory.whisker_exchange_assoc]
      _ = Rd.psi ≫ d.adjoint Rd.psi := by
          unfold psi
          simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
            d.adjoint_associator, adjoint_associator_inv, d.adjoint_adjoint, Category.assoc]
          rw [reassoc_of% u1, ← MonoidalCategory.whiskerLeft_comp_assoc, rr]
          monoidal
  rw [L, R]

/-- The counit law of `N`: `(ε ⊗ 1) μ^* = 1`. -/
theorem counit_comul : d.adjoint Rd.N.mul ≫ (d.adjoint Rd.N.unit ▷ Rd.N.obj) ≫
    (λ_ Rd.N.obj).hom = 𝟙 Rd.N.obj := by
  have h := congrArg d.adjoint Rd.N.unit_mul
  have li : d.adjoint (λ_ Rd.N.obj).inv = (λ_ Rd.N.obj).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  simpa [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_id, Category.assoc, li] using h

/-- **`b` is an isometry** (Section 15). -/
theorem b_isometry (he : A.EvNorm) (D : Rd.Dagger) : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ := by
  have m := congrArg (· ≫ (d.adjoint Rd.N.unit ▷ (X.P ⊗ Rd.N.obj)) ≫ (λ_ (X.P ⊗ Rd.N.obj)).hom)
    (Rd.b_mate D)
  have cn := Rd.b_counitN he D
  have cc := Rd.counit_comul
  simp only [Category.assoc] at m
  have L : Rd.b ≫ (d.adjoint Rd.N.mul ▷ X.P) ≫ (α_ Rd.N.obj Rd.N.obj X.P).hom ≫
      (Rd.N.obj ◁ d.adjoint Rd.b) ≫ (d.adjoint Rd.N.unit ▷ (X.P ⊗ Rd.N.obj)) ≫
      (λ_ (X.P ⊗ Rd.N.obj)).hom = Rd.b ≫ d.adjoint Rd.b := by
    rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.leftUnitor_naturality]
    calc Rd.b ≫ (d.adjoint Rd.N.mul ▷ X.P) ≫ (α_ Rd.N.obj Rd.N.obj X.P).hom ≫
          (d.adjoint Rd.N.unit ▷ (Rd.N.obj ⊗ X.P)) ≫ (λ_ (Rd.N.obj ⊗ X.P)).hom ≫ d.adjoint Rd.b
        = Rd.b ≫ ((d.adjoint Rd.N.mul ≫ (d.adjoint Rd.N.unit ▷ Rd.N.obj) ≫
            (λ_ Rd.N.obj).hom) ▷ X.P) ≫ d.adjoint Rd.b := by monoidal
      _ = _ := by rw [cc, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have R : (X.P ◁ d.adjoint Rd.N.mul) ≫ (α_ X.P Rd.N.obj Rd.N.obj).inv ≫ (Rd.b ▷ Rd.N.obj) ≫
      (α_ Rd.N.obj X.P Rd.N.obj).hom ≫ (d.adjoint Rd.N.unit ▷ (X.P ⊗ Rd.N.obj)) ≫
      (λ_ (X.P ⊗ Rd.N.obj)).hom = 𝟙 _ := by
    calc (X.P ◁ d.adjoint Rd.N.mul) ≫ (α_ X.P Rd.N.obj Rd.N.obj).inv ≫ (Rd.b ▷ Rd.N.obj) ≫
          (α_ Rd.N.obj X.P Rd.N.obj).hom ≫ (d.adjoint Rd.N.unit ▷ (X.P ⊗ Rd.N.obj)) ≫
          (λ_ (X.P ⊗ Rd.N.obj)).hom
        = (X.P ◁ d.adjoint Rd.N.mul) ≫ (α_ X.P Rd.N.obj Rd.N.obj).inv ≫
            ((Rd.b ≫ (d.adjoint Rd.N.unit ▷ X.P) ≫ (λ_ X.P).hom) ▷ Rd.N.obj) := by monoidal
      _ = X.P ◁ (d.adjoint Rd.N.mul ≫ (d.adjoint Rd.N.unit ▷ Rd.N.obj) ≫ (λ_ Rd.N.obj).hom) := by
          rw [cn]; monoidal
      _ = _ := by rw [cc, MonoidalCategory.whiskerLeft_id]
  rw [← L, m, R]

/-- **`b` is unitary** (Section 15): an isometry between objects of equal dimension. -/
theorem b_unitary (he : A.EvNorm) (D : Rd.Dagger) (dim : DimData d)
    (free : dim.dim (X.P ⊗ Rd.N.obj) = dim.dim (Rd.N.obj ⊗ X.P)) :
    Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _ :=
  ⟨Rd.b_isometry he D, dim.unitary_of_isometry _ (Rd.b_isometry he D) free⟩

end RightActionData

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
