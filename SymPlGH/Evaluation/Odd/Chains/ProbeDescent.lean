module

public import SymPlGH.Evaluation.Odd.Chains.ChainMate
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge

/-!
# The descent of an endomorphism of the probe (Lemma 15.16)

Lemma 15.16 and its proof (`P_B` passes the S-host and the seed cables, so in the representative of the
descended probe it induces a projection by acting on the probe in the middle), with the unitary Morita factor
`χ : D M → M P` and cancellation by `M`.

At a descended probe `X` (`FrobeniusProbe`) of `E = M Mᵛ` with `d d^* = 1`:

* `HostComm g`: an endomorphism `g` of the probe `D` commuting with the host passage `c`; closed under
  identities, composition and adjoints;
* `transportRaw_natural`: then `g ⊗ 1_M` commutes with the action of `E` on `D M` through `c`;
* `descend g := cancel (χ^* (g ⊗ 1_M) χ)`, an endomorphism of `P`: `χ^* (g ⊗ 1_M) χ` is `E`-linear
  (`descendConj_linear`, from the `E`-linearity of `χ`), so `1_M ⊗ descend g = χ^* (g ⊗ 1_M) χ`
  (`whiskerLeft_descend`) and `(g ⊗ 1_M) χ = χ (1_M ⊗ descend g)` (`chi_descend`);
* `descend_comp`, `descend_id`, `descend_adjoint`: the descent is multiplicative, unital and preserves
  adjoints.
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

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- An endomorphism of the probe `D` commuting with the host passage `c : E ⊗ D → D ⊗ E`. -/
def HostComm (g : X.DF.obj ⟶ X.DF.obj) : Prop :=
  ((A.M ⊗ A.Md) ◁ g) ≫ X.c.map = X.c.map ≫ (g ▷ (A.M ⊗ A.Md))

/-- The identity commutes with the host. -/
theorem hostComm_id : X.HostComm (𝟙 _) := by
  unfold HostComm; simp

/-- Maps commuting with the host are closed under composition. -/
theorem hostComm_comp {g g' : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) (hg' : X.HostComm g') :
    X.HostComm (g ≫ g') := by
  unfold HostComm at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg', ← Category.assoc, hg, Category.assoc,
    comp_whiskerRight]

/-- Commutation with the host is preserved by adjoints. -/
theorem hostComm_adjoint {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) : X.HostComm (d.adjoint g) := by
  unfold HostComm at *
  have h := congrArg d.adjoint hg
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at h
  calc ((A.M ⊗ A.Md) ◁ d.adjoint g) ≫ X.c.map
      = (X.c.map ≫ d.adjoint X.c.map) ≫ ((A.M ⊗ A.Md) ◁ d.adjoint g) ≫ X.c.map := by
        rw [X.c.unitary_left, Category.id_comp]
    _ = X.c.map ≫ (d.adjoint X.c.map ≫ ((A.M ⊗ A.Md) ◁ d.adjoint g)) ≫ X.c.map := by
        simp only [Category.assoc]
    _ = X.c.map ≫ ((d.adjoint g ▷ (A.M ⊗ A.Md)) ≫ d.adjoint X.c.map) ≫ X.c.map := by rw [h]
    _ = X.c.map ≫ (d.adjoint g ▷ (A.M ⊗ A.Md)) := by
        rw [Category.assoc, X.c.unitary_right, Category.comp_id]

/-- The transported action of `E` on `D M` commutes with `g ⊗ 1_M` for `g` commuting with the host. -/
theorem transportRaw_natural {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    transportRaw X.c A.wireAct ≫ (g ▷ A.M) =
      ((A.M ⊗ A.Md) ◁ (g ▷ A.M)) ≫ transportRaw X.c A.wireAct := by
  unfold HostComm at hg
  simp only [transportRaw, Category.assoc]
  rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, ← hg,
    comp_whiskerRight_assoc, ← associator_inv_naturality_middle_assoc]

/-- **The descent of an endomorphism of the probe** (Lemma 15.16: acting on the
probe in the middle of the representative of Lemma 15.16): the endomorphism of `P` whose whiskering by
`M` is `χ^* (g ⊗ 1_M) χ`. -/
def descend (g : X.DF.obj ⟶ X.DF.obj) : X.P ⟶ X.P :=
  A.cancel (d.adjoint X.chiL ≫ (g ▷ A.M) ≫ X.chiL)

/-- The conjugate of a host-commuting map by `chiL` is linear for the endomorphism algebra. -/
theorem descendConj_linear {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    A.ELinear (d.adjoint X.chiL ≫ (g ▷ A.M) ≫ X.chiL) := by
  have l1 : ((A.M ⊗ A.Md) ◁ d.adjoint X.chiL) ≫ transportRaw X.c A.wireAct =
      wireOn X.P ≫ d.adjoint X.chiL := X.chiAdj_linear
  have l2 := X.chiL_linear
  have l3 := X.transportRaw_natural hg
  have key : wireOn X.P ≫ d.adjoint X.chiL ≫ (g ▷ A.M) ≫ X.chiL =
      ((A.M ⊗ A.Md) ◁ (d.adjoint X.chiL ≫ (g ▷ A.M) ≫ X.chiL)) ≫ wireOn X.P := by
    rw [← Category.assoc (wireOn X.P), ← l1, Category.assoc, ← Category.assoc (transportRaw X.c A.wireAct),
      l3, Category.assoc, l2]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  unfold ELinear
  simpa only [wireOn, Category.assoc] using key

/-- For a normalized evaluation, `M ◁ descend g` is `g ▷ M` conjugated by the left comparison
    `chiL`. -/
theorem whiskerLeft_descend (he : A.EvNorm) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    A.M ◁ X.descend g = d.adjoint X.chiL ≫ (g ▷ A.M) ≫ X.chiL :=
  (A.eq_whiskerLeft_cancel he _ (X.descendConj_linear hg)).symm

/-- **`χ` intertwines `g ⊗ 1_M` with `1_M ⊗ descend g`.** -/
theorem chi_descend (he : A.EvNorm) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    (g ▷ A.M) ≫ X.chiL = X.chiL ≫ (A.M ◁ X.descend g) := by
  rw [X.whiskerLeft_descend he hg, ← Category.assoc, ← Category.assoc, X.chiL_unitary.1, Category.id_comp]

/-- Descent is multiplicative on maps commuting with the host. -/
theorem descend_comp (he : A.EvNorm) {g g' : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g)
    (hg' : X.HostComm g') : X.descend (g ≫ g') = X.descend g ≫ X.descend g' := by
  apply A.whiskerLeft_injective he
  rw [MonoidalCategory.whiskerLeft_comp, X.whiskerLeft_descend he (X.hostComm_comp hg hg'),
    X.whiskerLeft_descend he hg, X.whiskerLeft_descend he hg', comp_whiskerRight]
  simp only [Category.assoc]
  rw [← Category.assoc X.chiL (d.adjoint X.chiL), X.chiL_unitary.1, Category.id_comp]

/-- Descent preserves the identity. -/
theorem descend_id (he : A.EvNorm) : X.descend (𝟙 _) = 𝟙 _ := by
  apply A.whiskerLeft_injective he
  rw [X.whiskerLeft_descend he X.hostComm_id, id_whiskerRight, Category.id_comp, X.chiL_unitary.2,
    MonoidalCategory.whiskerLeft_id]

/-- Descent commutes with adjoints on maps commuting with the host. -/
theorem descend_adjoint (he : A.EvNorm) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    X.descend (d.adjoint g) = d.adjoint (X.descend g) := by
  apply A.whiskerLeft_injective he
  rw [X.whiskerLeft_descend he (X.hostComm_adjoint hg), ← d.adjoint_whiskerLeft, X.whiskerLeft_descend he hg,
    d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerRight, Category.assoc]

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
