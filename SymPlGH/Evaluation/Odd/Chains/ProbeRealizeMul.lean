module

public import SymPlGH.Evaluation.Odd.Chains.DescendedProduct

/-!
# The realized product of a descended probe (Lemma 15.16)

See Lemma 15.16 (the probe realized in `Mᵛ ⊗ (M Mᵛ) ⊗ M` by the left action of its corner),
Lemma 15.16 (the balanced product `P = Mᵛ ⊗_E (D M)` with the product transported from `D`).

* `EndAlgebra.snake_unit`: the snake of the coproduct of the unit of `E = M Mᵛ` against its counit `η^*`;
* `EndAlgebra.balancing_contract`: **contracting `M` against the balanced `Mᵛ` by the counit is the action**;
* `FrobeniusProbe.ι_contract`: on the splitting `ι` this contraction is `χ^*`;
* `FrobeniusProbe.ι_mulP`: **the product of the probe on its splitting** is `(m_D ⊗ 1)(1 ⊗ χ^*)` after `ι ⊗ 1`;
* `FrobeniusProbe.realize_mul`: **the realized product of the probe** — when `j : D → E` carries the product of `D`
  to `τ` times the product of `E`, the middle contraction `midK` of two realized elements `ι ≫ (1 ⊗ j ⊗ 1)` is `τ`
  times the realization of their product.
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

variable {A : EndAlgebra d}

/-- The contraction `M ⊗ (Mᵛ ⊗ Y) → Y` by the counit `η^*` of `E = M Mᵛ`. -/
def contr (A : EndAlgebra d) (Y : C) : A.M ⊗ (A.Md ⊗ Y) ⟶ Y :=
  (α_ A.M A.Md Y).inv ≫ (d.adjoint A.unit ▷ Y) ≫ (λ_ Y).hom

/-- The contraction of the wire is natural. -/
theorem contr_natural {Y Y' : C} (f : Y ⟶ Y') : (A.M ◁ (A.Md ◁ f)) ≫ A.contr Y' = A.contr Y ≫ f := by
  unfold contr
  rw [MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.leftUnitor_naturality]
  simp only [Category.assoc]

/-- **The snake of the unit coproduct of `E` against its counit.** -/
theorem snake_unit (hl : A.Laws) :
    (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ (A.unit ≫ d.adjoint A.mul)) ≫
        (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫ ((A.mul ≫ d.adjoint A.unit) ▷ (A.M ⊗ A.Md)) ≫
        (λ_ (A.M ⊗ A.Md)).hom = 𝟙 _ := by
  have hfr := hl.frobenius
  have hu : d.adjoint A.mul ≫ (d.adjoint A.unit ▷ (A.M ⊗ A.Md)) ≫ (λ_ (A.M ⊗ A.Md)).hom = 𝟙 _ := by
    have hl' : d.adjoint (λ_ (A.M ⊗ A.Md)).inv = (λ_ (A.M ⊗ A.Md)).hom := by
      rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
    have h := congrArg d.adjoint hl.unit_mul
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_id, hl', Category.assoc] at h
    exact h
  calc (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ (A.unit ≫ d.adjoint A.mul)) ≫
        (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫ ((A.mul ≫ d.adjoint A.unit) ▷ (A.M ⊗ A.Md)) ≫
        (λ_ (A.M ⊗ A.Md)).hom
      = ((ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫
          (((A.M ⊗ A.Md) ◁ d.adjoint A.mul) ≫ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫
            (A.mul ▷ (A.M ⊗ A.Md)))) ≫ (d.adjoint A.unit ▷ (A.M ⊗ A.Md)) ≫ (λ_ (A.M ⊗ A.Md)).hom := by
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = 𝟙 _ := by
        rw [hfr]
        simp only [Category.assoc]
        rw [reassoc_of% hl.mul_unit, hu]

/-- **Contracting `M` against the balanced `Mᵛ` by the counit of `E` is the action** (Lemma 15.16). -/
theorem balancing_contract (hl : A.Laws) (Y : DaggerModule (A.toFrobenius hl)) :
    (A.M ◁ balancing Y) ≫ A.contr Y.obj = descentAction Y := by
  have hB : balancing Y = ((A.Md ◁ (λ_ Y.obj).inv) ≫ (A.Md ◁ ((A.unit ≫ d.adjoint A.mul) ▷ Y.obj)) ≫
      (A.Md ◁ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y.obj).hom) ≫
      (A.Md ◁ (α_ A.M A.Md ((A.M ⊗ A.Md) ⊗ Y.obj)).hom) ≫
      (α_ A.Md A.M (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ Y.obj))).inv ≫
      (A.ev ▷ (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ Y.obj))) ≫ (λ_ (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ Y.obj))).hom) ≫
      (A.Md ◁ Y.act) := by
    unfold balancing
    simp only [Category.assoc]
  have hs := snake_unit hl
  rw [hB, MonoidalCategory.whiskerLeft_comp, Category.assoc, contr_natural]
  have e : (A.M ◁ ((A.Md ◁ (λ_ Y.obj).inv) ≫ (A.Md ◁ ((A.unit ≫ d.adjoint A.mul) ▷ Y.obj)) ≫
      (A.Md ◁ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y.obj).hom) ≫
      (A.Md ◁ (α_ A.M A.Md ((A.M ⊗ A.Md) ⊗ Y.obj)).hom) ≫
      (α_ A.Md A.M (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ Y.obj))).inv ≫
      (A.ev ▷ (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ Y.obj))) ≫ (λ_ (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ Y.obj))).hom)) ≫
      A.contr ((A.M ⊗ A.Md) ⊗ Y.obj) =
      (α_ A.M A.Md Y.obj).inv ≫ (((ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ (A.unit ≫ d.adjoint A.mul)) ≫
        (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫ ((A.mul ≫ d.adjoint A.unit) ▷ (A.M ⊗ A.Md)) ≫
        (λ_ (A.M ⊗ A.Md)).hom) ▷ Y.obj) := by
    unfold contr mul
    monoidal
  rw [reassoc_of% e, hs, MonoidalCategory.id_whiskerRight, Category.id_comp]
  rfl

/-- The part of the balancing projection before the action: `Mᵛ → Mᵛ ⊗ E`, `n ↦ n e₁ ⊗ e₂`. -/
def balTheta (A : EndAlgebra d) : A.Md ⟶ A.Md ⊗ (A.M ⊗ A.Md) :=
  (ρ_ A.Md).inv ≫ (A.Md ◁ (A.unit ≫ d.adjoint A.mul)) ≫ (A.Md ◁ (α_ A.M A.Md (A.M ⊗ A.Md)).hom) ≫
    (α_ A.Md A.M (A.Md ⊗ (A.M ⊗ A.Md))).inv ≫ (A.ev ▷ (A.Md ⊗ (A.M ⊗ A.Md))) ≫
    (λ_ (A.Md ⊗ (A.M ⊗ A.Md))).hom

/-- The balancing projection of a dagger module through `balTheta` and the action. -/
theorem balancing_eq_balTheta {hl : A.Laws} (Y : DaggerModule (A.toFrobenius hl)) :
    balancing Y = (A.balTheta ▷ Y.obj) ≫ (α_ A.Md (A.M ⊗ A.Md) Y.obj).hom ≫ (A.Md ◁ Y.act) := by
  unfold balancing balTheta
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

end EndAlgebra

/-- Coherence of the coaction `θ` with the action `a` and a map `h`, rewritten through associators. -/
theorem theta_coh {Md E Y Q Z P' : C} (θ : Md ⟶ Md ⊗ E) (a : E ⊗ Y ⟶ Y) (h : Y ⊗ Q ⟶ Z)
    (ι : P' ⟶ Md ⊗ Y) :
    (ι ▷ Q) ≫ (α_ Md Y Q).hom ≫ (θ ▷ (Y ⊗ Q)) ≫ (α_ Md E (Y ⊗ Q)).hom ≫
        (Md ◁ ((α_ E Y Q).inv ≫ (a ▷ Q) ≫ h)) =
      ((ι ≫ (θ ▷ Y) ≫ (α_ Md E Y).hom ≫ (Md ◁ a)) ▷ Q) ≫ (α_ Md Y Q).hom ≫ (Md ◁ h) := by
  monoidal

namespace EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- The inclusion of the descended probe is fixed by the balancing projection. -/
theorem ι_balancing : X.ιT ≫ balancing X.T1 = X.ιT := by
  have h : X.ιT ≫ d.adjoint X.ιT ≫ X.ιT = X.ιT := by
    rw [← Category.assoc, show X.ιT ≫ d.adjoint X.ιT = 𝟙 _ from X.iso, Category.id_comp]
  rw [← show d.adjoint X.ιT ≫ X.ιT = balancing X.T1 from X.range]
  exact h

/-- **The contraction of `M` against the splitting is `χ^*`** (Lemma 15.16). -/
theorem ι_contract : (A.M ◁ X.ιT) ≫ A.contr X.T1.obj = d.adjoint X.chi := by
  conv_lhs => rw [← X.ι_balancing]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, balancing_contract hl X.T1, X.chi_adjoint]

/-- The transported product read on `(D M) P`: `(m_D ⊗ 1)(1 ⊗ χ^*)`. -/
def mulH : X.T1.obj ⊗ X.P ⟶ X.T1.obj :=
  (α_ X.DF.obj A.M X.P).hom ≫ X.splitB ≫ X.mulT

/-- **`mulH` is `E`-linear.** -/
theorem mulH_linear :
    ((A.M ⊗ A.Md) ◁ X.mulH) ≫ X.T1.act = (α_ (A.M ⊗ A.Md) X.T1.obj X.P).inv ≫ (X.T1.act ▷ X.P) ≫ X.mulH := by
  have m' : ((A.M ⊗ A.Md) ◁ X.mulT) ≫ X.T1.act = X.T2.act ≫ X.mulT := X.mulD_linear.symm
  have t : transportRaw X.c (wireOn X.P) ≫ X.splitB = ((A.M ⊗ A.Md) ◁ X.splitB) ≫ X.T2.act :=
    transportRaw_map X.c (wireOn X.P) X.T1.act (d.adjoint X.chi) X.chiAdj_linear.symm
  have r : ((A.M ⊗ A.Md) ◁ (α_ X.DF.obj A.M X.P).hom) ≫ transportRaw X.c (wireOn X.P) =
      (α_ (A.M ⊗ A.Md) X.T1.obj X.P).inv ≫ (X.T1.act ▷ X.P) ≫ (α_ X.DF.obj A.M X.P).hom := by
    simp only [T1, DaggerModule.transport, DaggerModule.transportAct, wireModule, transportRaw, wireOn]
    monoidal
  have h1 : (((A.M ⊗ A.Md) ◁ (α_ X.DF.obj A.M X.P).hom) ≫ ((A.M ⊗ A.Md) ◁ X.splitB) ≫
      ((A.M ⊗ A.Md) ◁ X.mulT)) ≫ X.T1.act =
      (α_ (A.M ⊗ A.Md) X.T1.obj X.P).inv ≫ (X.T1.act ▷ X.P) ≫ (α_ X.DF.obj A.M X.P).hom ≫ X.splitB ≫ X.mulT := by
    simp only [Category.assoc]
    rw [m', ← reassoc_of% t, reassoc_of% r]
    exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
  have w : (A.M ⊗ A.Md) ◁ X.mulH = ((A.M ⊗ A.Md) ◁ (α_ X.DF.obj A.M X.P).hom) ≫
      ((A.M ⊗ A.Md) ◁ X.splitB) ≫ ((A.M ⊗ A.Md) ◁ X.mulT) := by
    unfold mulH
    erw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
    rfl
  rw [w]
  exact h1

/-- **The product of the probe on its splitting** (Lemma 15.16): `ι (m_P) = (1 ⊗ mulH)(ι ⊗ 1)`. -/
theorem ι_mulP (he : A.EvNorm) :
    (X.ιT ▷ X.P) ≫ (α_ A.Md X.T1.obj X.P).hom ≫ (A.Md ◁ X.mulH) = X.mulP ≫ X.ιT := by
  set g := (X.ιT ▷ X.P) ≫ (α_ A.Md X.T1.obj X.P).hom ≫ (A.Md ◁ X.mulH) with hg
  -- `g` lies in the balanced range
  have hbal : g ≫ balancing X.T1 = g := by
    have hl' := X.mulH_linear
    have e1 : g ≫ balancing X.T1 = (X.ιT ▷ X.P) ≫ (α_ A.Md X.T1.obj X.P).hom ≫ (A.balTheta ▷ (X.T1.obj ⊗ X.P)) ≫
        (α_ A.Md (A.M ⊗ A.Md) (X.T1.obj ⊗ X.P)).hom ≫
        (A.Md ◁ (((A.M ⊗ A.Md) ◁ X.mulH) ≫ X.T1.act)) := by
      rw [hg, balancing_eq_balTheta]
      have ex : (A.Md ◁ X.mulH) ≫ (A.balTheta ▷ X.T1.obj) =
          (A.balTheta ▷ (X.T1.obj ⊗ X.P)) ≫ ((A.Md ⊗ (A.M ⊗ A.Md)) ◁ X.mulH) :=
        MonoidalCategory.whisker_exchange _ _
      simp only [Category.assoc]
      rw [reassoc_of% ex, MonoidalCategory.associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]
    have hg' : g = ((X.ιT ≫ balancing X.T1) ▷ X.P) ≫ (α_ A.Md X.T1.obj X.P).hom ≫ (A.Md ◁ X.mulH) := by
      rw [X.ι_balancing]
    rw [e1, hl']
    conv_rhs => rw [hg', balancing_eq_balTheta]
    exact theta_coh A.balTheta X.T1.act X.mulH X.ιT
  -- after `M ◁ -` and the action, `g` gives the transported product
  have hφ : (A.M ◁ g) ≫ descentAction X.T1 = (A.M ◁ (X.mulP ≫ X.ιT)) ≫ descentAction X.T1 := by
    have l := X.mulH_linear
    have lhs : (A.M ◁ g) ≫ descentAction X.T1 =
        (α_ A.M X.P X.P).inv ≫ (d.adjoint X.chi ▷ X.P) ≫ X.mulH := by
      rw [X.chi_adjoint]
      unfold descentAction
      rw [hg]
      have ex : (A.M ◁ (A.Md ◁ X.mulH)) ≫ (α_ A.M A.Md X.T1.obj).inv =
          (α_ A.M A.Md (X.T1.obj ⊗ X.P)).inv ≫ ((A.M ⊗ A.Md) ◁ X.mulH) :=
        MonoidalCategory.associator_inv_naturality_right _ _ _
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% ex, l]
      simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      monoidal
    rw [lhs, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← X.chi_adjoint, X.whiskerLeft_mulP he]
    unfold mulPhi
    rw [Category.assoc, Category.assoc, X.chi_unitary.1, Category.comp_id]
    have a1 : X.splitT ≫ X.mulT = X.splitA ≫ (X.splitB ≫ X.mulT) := Category.assoc _ _ _
    have a2 : X.splitA ≫ (X.splitB ≫ X.mulT) = (α_ A.M X.P X.P).inv ≫ ((d.adjoint X.chi ▷ X.P) ≫
        ((α_ X.DF.obj A.M X.P).hom ≫ (X.splitB ≫ X.mulT))) := by
      unfold splitA
      simp only [Category.assoc]
      exact congrArg _ (Category.assoc _ _ _)
    exact (a1.trans a2).symm
  -- cancel
  have hh : A.M ◁ (g ≫ d.adjoint X.ιT) = A.M ◁ X.mulP := by
    have u := X.chi_unitary.2
    have e : (A.M ◁ (g ≫ d.adjoint X.ιT)) ≫ d.adjoint X.chi = (A.M ◁ X.mulP) ≫ d.adjoint X.chi := by
      calc (A.M ◁ (g ≫ d.adjoint X.ιT)) ≫ d.adjoint X.chi
          = (A.M ◁ (g ≫ d.adjoint X.ιT ≫ X.ιT)) ≫ descentAction X.T1 := by
            rw [X.chi_adjoint, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc]
        _ = (A.M ◁ g) ≫ descentAction X.T1 := by
            rw [show d.adjoint X.ιT ≫ X.ιT = balancing X.T1 from X.range, hbal]
        _ = (A.M ◁ (X.mulP ≫ X.ιT)) ≫ descentAction X.T1 := hφ
        _ = (A.M ◁ X.mulP) ≫ d.adjoint X.chi := by
            rw [X.chi_adjoint, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have := congrArg (· ≫ X.chi) e
    simp only [Category.assoc, u, Category.comp_id] at this
    exact this
  have hc : g ≫ d.adjoint X.ιT = X.mulP := by
    rw [← A.cancel_whiskerLeft he (g ≫ d.adjoint X.ιT), hh, A.cancel_whiskerLeft he]
  rw [← hbal, ← show d.adjoint X.ιT ≫ X.ιT = balancing X.T1 from X.range, ← Category.assoc, hc]

/-- `χ^*` typed on `D ⊗ M`. -/
def chiAdjD : A.M ⊗ X.P ⟶ X.DF.obj ⊗ A.M := d.adjoint X.chi

/-- `mulH` typed on `D ⊗ M`: `(m_D ⊗ 1)(1 ⊗ χ^*)`. -/
def mulHD : (X.DF.obj ⊗ A.M) ⊗ X.P ⟶ X.DF.obj ⊗ A.M :=
  (α_ X.DF.obj A.M X.P).hom ≫ (X.DF.obj ◁ X.chiAdjD) ≫ (α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M)

/-- The inclusion followed by the contraction is the adjoint dual comparison. -/
theorem ι_contractD : (A.M ◁ X.ι) ≫ A.contr (X.DF.obj ⊗ A.M) = X.chiAdjD := X.ι_contract

/-- For a normalized evaluation, the inclusion intertwines the descended multiplication. -/
theorem ι_mulPD (he : A.EvNorm) :
    (X.ι ▷ X.P) ≫ (α_ A.Md (X.DF.obj ⊗ A.M) X.P).hom ≫ (A.Md ◁ X.mulHD) = X.mulP ≫ X.ι := X.ι_mulP he

/-- **The realization of the probe** through a map `j : D → E` (Section 15): `ι` followed by `j` on the middle. -/
def realizeP (j : X.DF.obj ⟶ A.M ⊗ A.Md) : X.P ⟶ A.Md ⊗ ((A.M ⊗ A.Md) ⊗ A.M) :=
  X.ι ≫ (A.Md ◁ (j ▷ A.M))

/-- **The middle contraction** of two realized words `Mᵛ E M`: the inner `M Mᵛ` by the counit of `E`, then the
product of the two `E`. -/
def midK (A : EndAlgebra d) :
    (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ A.M)) ⊗ (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ A.M)) ⟶ A.Md ⊗ ((A.M ⊗ A.Md) ⊗ A.M) :=
  (α_ A.Md ((A.M ⊗ A.Md) ⊗ A.M) (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ A.M))).hom ≫
    (A.Md ◁ ((α_ (A.M ⊗ A.Md) A.M (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ A.M))).hom ≫
      ((A.M ⊗ A.Md) ◁ A.contr ((A.M ⊗ A.Md) ⊗ A.M)) ≫ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).inv ≫
      (A.mul ▷ A.M)))

/-- **The realized product of the probe** (Lemma 15.16): when `j` carries the product of `D` to `τ` times
the product of `E`, the middle contraction of two realized elements is `τ` times the realization of their
product. -/
theorem realize_mul (he : A.EvNorm) (j : X.DF.obj ⟶ A.M ⊗ A.Md) (τ : ℂ)
    (hj : (j ⊗ₘ j) ≫ A.mul = τ • (X.DF.mul ≫ j)) :
    (X.realizeP j ⊗ₘ X.realizeP j) ≫ midK A = τ • (X.mulP ≫ X.realizeP j) := by
  -- the right factor: contracting `M` against it gives `χ^*` followed by `j`
  have hc : (A.M ◁ X.realizeP j) ≫ A.contr ((A.M ⊗ A.Md) ⊗ A.M) = X.chiAdjD ≫ (j ▷ A.M) := by
    unfold realizeP
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, contr_natural, ← Category.assoc, X.ι_contractD]
  -- the inner identity on `(D M) P`
  have hin : ((j ▷ A.M) ▷ X.P) ≫ (α_ (A.M ⊗ A.Md) A.M X.P).hom ≫ ((A.M ⊗ A.Md) ◁ (X.chiAdjD ≫ (j ▷ A.M))) ≫
      (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).inv ≫ (A.mul ▷ A.M) = τ • (X.mulHD ≫ (j ▷ A.M)) := by
    have ex : (j ▷ (A.M ⊗ X.P)) ≫ ((A.M ⊗ A.Md) ◁ X.chiAdjD) =
        (X.DF.obj ◁ X.chiAdjD) ≫ (j ▷ (X.DF.obj ⊗ A.M)) := (MonoidalCategory.whisker_exchange _ _).symm
    have hj' : ((j ⊗ₘ j) ≫ A.mul) ▷ A.M = τ • ((X.DF.mul ≫ j) ▷ A.M) := by
      rw [hj, MonoidalLinear.smul_whiskerRight]
    have e1 : ((j ▷ A.M) ▷ X.P) ≫ (α_ (A.M ⊗ A.Md) A.M X.P).hom ≫
        ((A.M ⊗ A.Md) ◁ (X.chiAdjD ≫ (j ▷ A.M))) ≫ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).inv ≫ (A.mul ▷ A.M) =
        (α_ X.DF.obj A.M X.P).hom ≫ ((j ▷ (A.M ⊗ X.P)) ≫ ((A.M ⊗ A.Md) ◁ X.chiAdjD)) ≫
          ((A.M ⊗ A.Md) ◁ (j ▷ A.M)) ≫ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).inv ≫ (A.mul ▷ A.M) := by
      monoidal
    have e2 : (α_ X.DF.obj A.M X.P).hom ≫ ((X.DF.obj ◁ X.chiAdjD) ≫ (j ▷ (X.DF.obj ⊗ A.M))) ≫
          ((A.M ⊗ A.Md) ◁ (j ▷ A.M)) ≫ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).inv ≫ (A.mul ▷ A.M) =
        (α_ X.DF.obj A.M X.P).hom ≫ (X.DF.obj ◁ X.chiAdjD) ≫ (α_ X.DF.obj X.DF.obj A.M).inv ≫
          (((j ⊗ₘ j) ≫ A.mul) ▷ A.M) := by
      rw [MonoidalCategory.tensorHom_def]
      monoidal
    rw [e1, ex, e2, hj']
    unfold mulHD
    rw [Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  have e3 : (X.realizeP j ⊗ₘ X.realizeP j) ≫ midK A =
      (X.ι ▷ X.P) ≫ (α_ A.Md (X.DF.obj ⊗ A.M) X.P).hom ≫
        (A.Md ◁ (((j ▷ A.M) ▷ X.P) ≫ (α_ (A.M ⊗ A.Md) A.M X.P).hom ≫
          ((A.M ⊗ A.Md) ◁ ((A.M ◁ X.realizeP j) ≫ A.contr ((A.M ⊗ A.Md) ⊗ A.M))) ≫
          (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).inv ≫ (A.mul ▷ A.M))) := by
    unfold midK
    conv_lhs => unfold realizeP
    rw [MonoidalCategory.tensorHom_def]
    unfold realizeP
    monoidal
  rw [e3, hc, hin, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul,
    MonoidalCategory.whiskerLeft_comp, reassoc_of% (X.ι_mulPD he)]
  rfl

end EndAlgebra.FrobeniusProbe

end SymPlGH.Evaluation.Odd.Chains
