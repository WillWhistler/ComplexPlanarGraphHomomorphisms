module

public import SymPlGH.Evaluation.Odd.Chains.DescendedFrobenius

/-!
# The product of the descended probe (Lemma 15.16)

See Lemma 15.16.

For a `FrobeniusProbe` with `d d^* = 1`, the factor `χ : D M → M P` is unitary and `E`-linear, and
the transported product `Φ = χ (m_D ⊗ 1_M)(1_D ⊗ χ^*)(χ^* ⊗ 1_P) : M (P P) → M P` is `E`-linear
(`FrobeniusProbe.mulPhi_linear`), so `Φ = 1_M ⊗ m_P` for `m_P := cancel Φ`
(`FrobeniusProbe.whiskerLeft_mulP`).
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

/-- The action transported across a passage, for a raw action map. -/
def transportRaw {E D N : C} (c : Passage d E D) (a : E ⊗ N ⟶ N) : E ⊗ (D ⊗ N) ⟶ D ⊗ N :=
  (α_ E D N).inv ≫ (c.map ▷ N) ≫ (α_ D E N).hom ≫ (D ◁ a)

/-- Transport of an action along a passage is natural for maps of the acted-on objects. -/
theorem transportRaw_map {E D N N' : C} (c : Passage d E D) (a : E ⊗ N ⟶ N) (a' : E ⊗ N' ⟶ N')
    (g : N ⟶ N') (hg : a ≫ g = (E ◁ g) ≫ a') :
    transportRaw c a ≫ (D ◁ g) = (E ◁ (D ◁ g)) ≫ transportRaw c a' := by
  unfold transportRaw
  rw [reassoc_of% (DaggerModule.whisker_exchange_three c.map g)]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hg]
  rw [MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.associator_naturality_right_assoc]

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- The splitting `ι`, typed on the module `D M`. -/
def ιT : X.P ⟶ A.Md ⊗ X.T1.obj := X.ι

/-- The Morita factor `χ = b_0^* : D M → M P`. -/
def chi : X.T1.obj ⟶ A.M ⊗ X.P :=
  d.adjoint (descentAction X.T1) ≫ (A.M ◁ d.adjoint X.ιT)

/-- The adjoint of the comparison `chi` is the inclusion followed by the descent action. -/
theorem chi_adjoint : d.adjoint X.chi = (A.M ◁ X.ιT) ≫ descentAction X.T1 := by
  unfold chi
  rw [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint, d.adjoint_adjoint]

/-- The comparison `chi` of the descended probe is unitary. -/
theorem chi_unitary : X.chi ≫ d.adjoint X.chi = 𝟙 X.T1.obj ∧
    d.adjoint X.chi ≫ X.chi = 𝟙 (A.M ⊗ X.P) := by
  have h := moritaDescent X.T1 X.ιT X.iso X.range
  rw [chi_adjoint]
  exact ⟨h.1, h.2⟩

/-- The wire action of `E` on `M X`. -/
def wireOn (Y : C) : (A.M ⊗ A.Md) ⊗ (A.M ⊗ Y) ⟶ A.M ⊗ Y :=
  (α_ (A.M ⊗ A.Md) A.M Y).inv ≫ (A.wireAct ▷ Y)

/-- The adjoint of `chi` intertwines the transported action with the wire action. -/
theorem chiAdj_linear :
    ((A.M ⊗ A.Md) ◁ d.adjoint X.chi) ≫ X.T1.act = wireOn X.P ≫ d.adjoint X.chi := by
  rw [chi_adjoint, MonoidalCategory.whiskerLeft_comp, Category.assoc, descentAction_linear]
  unfold wireOn
  simp only [Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.associator_inv_naturality_right_assoc]

/-- The comparison `chi` intertwines the transported action with the wire action. -/
theorem chi_linear' : X.T1.act ≫ X.chi = ((A.M ⊗ A.Md) ◁ X.chi) ≫ wireOn X.P :=
  chi_linear X.T1 X.ιT X.chi X.chi_adjoint X.chi_unitary.2 X.chi_unitary.1

/-- The product of `D` on `D (D M)`, typed on the transported modules. -/
def mulT : X.T2.obj ⟶ X.T1.obj := (α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M)

/-- `M (P P) → D (M P)`. -/
def splitA : A.M ⊗ (X.P ⊗ X.P) ⟶ X.DF.obj ⊗ (A.M ⊗ X.P) :=
  (α_ A.M X.P X.P).inv ≫ (d.adjoint X.chi ▷ X.P) ≫ (α_ X.DF.obj A.M X.P).hom

/-- `D (M P) → D (D M)`. -/
def splitB : X.DF.obj ⊗ (A.M ⊗ X.P) ⟶ X.T2.obj := X.DF.obj ◁ d.adjoint X.chi

/-- The first part of the transported product: `M (P P) → D (D M)`. -/
def splitT : A.M ⊗ (X.P ⊗ X.P) ⟶ X.T2.obj := X.splitA ≫ X.splitB

/-- **The transported product** `Φ = χ (m_D ⊗ 1)(1 ⊗ χ^*)(χ^* ⊗ 1) : M (P P) → M P`. -/
def mulPhi : A.M ⊗ (X.P ⊗ X.P) ⟶ A.M ⊗ X.P := X.splitT ≫ X.mulT ≫ X.chi

/-- The splitting map of the product is linear for the wire actions. -/
theorem split_linear :
    ((A.M ⊗ A.Md) ◁ X.splitA) ≫ transportRaw X.c (wireOn X.P) = wireOn (X.P ⊗ X.P) ≫ X.splitA := by
  unfold splitA
  have h := congrArg (· ▷ X.P) X.chiAdj_linear
  simp only [MonoidalCategory.comp_whiskerRight] at h
  have r : wireOn (X.P ⊗ X.P) ≫ (α_ A.M X.P X.P).inv ≫ (d.adjoint X.chi ▷ X.P) ≫
      (α_ X.DF.obj A.M X.P).hom =
      (α_ (A.M ⊗ A.Md) A.M (X.P ⊗ X.P)).inv ≫ (α_ ((A.M ⊗ A.Md) ⊗ A.M) X.P X.P).inv ≫
        (((α_ (A.M ⊗ A.Md) A.M X.P).hom ▷ X.P)) ≫ ((wireOn X.P ▷ X.P) ≫ (d.adjoint X.chi ▷ X.P)) ≫
        (α_ X.DF.obj A.M X.P).hom := by
    unfold wireOn; monoidal
  rw [r, ← h]
  simp only [T1, DaggerModule.transport, DaggerModule.transportAct, wireModule, transportRaw, wireOn]
  monoidal

/-- **The transported product is `E`-linear.** -/
theorem mulPhi_linear :
    wireOn (X.P ⊗ X.P) ≫ X.mulPhi = ((A.M ⊗ A.Md) ◁ X.mulPhi) ≫ wireOn X.P := by
  have m' : X.T2.act ≫ X.mulT = ((A.M ⊗ A.Md) ◁ X.mulT) ≫ X.T1.act := X.mulD_linear
  have t : transportRaw X.c (wireOn X.P) ≫ X.splitB =
      ((A.M ⊗ A.Md) ◁ X.splitB) ≫ X.T2.act :=
    transportRaw_map X.c (wireOn X.P) X.T1.act (d.adjoint X.chi) X.chiAdj_linear.symm
  unfold mulPhi splitT
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← X.chi_linear', ← reassoc_of% m', ← reassoc_of% t, reassoc_of% X.split_linear]

/-- **The product of `P`** (Lemma 15.16): `m_P := cancel Φ`. -/
def mulP : X.P ⊗ X.P ⟶ X.P := A.cancel X.mulPhi

/-- For a normalized evaluation, `M ◁ mulP` is the transported multiplication. -/
theorem whiskerLeft_mulP (he : A.EvNorm) : A.M ◁ X.mulP = X.mulPhi :=
  (A.eq_whiskerLeft_cancel he X.mulPhi (by
    have h := X.mulPhi_linear
    simp only [wireOn, Category.assoc] at h
    exact h)).symm

end FrobeniusProbe


end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
