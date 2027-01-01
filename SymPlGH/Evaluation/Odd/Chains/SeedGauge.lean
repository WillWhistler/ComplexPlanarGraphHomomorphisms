module

public import SymPlGH.Evaluation.Odd.Chains.DescendedAlgebra2
public import SymPlGH.Evaluation.Odd.Chains.ChainData

/-!
# The seed gauge and the opposite positions of the descended probe (Section 15)

Lemma 15.16 and its proof (for every right position `k`, `z^R_k P = P z^R_k`; the S-host fixes the seed line
of the corner, so `χ(d ⊗ p v) = p v ⊗ u(d)` defines a `pK`-bimodule isomorphism `u : D → pP` of special dagger
Frobenius algebras, the seed gauge).

* `FrobeniusProbe.chi_fixed`: a state `s` of `E = M Mᵛ` fixed by the host passage acts on `D M` as on
  `M`, and `χ` carries `1_D ⊗ s` to `s ⊗ 1_P`.
* `FrobeniusProbe.unitCommutes_of_fixed`: if `s` is the curry of the right multiplication by an
  endomorphism `z` of the unit (an opposite position), then `z P = P z` (Step 4: "c_p fixes u_s.
  Unbending … by right K-linearity and surjectivity of χ, 1_M ⊗ r_P(s) = 1_M ⊗ l_P(s), and M is
  faithful").
* `FrobeniusProbe.SeedData` and the gauge `u : D → P`: an isometry with `u^* u` the left action of
  `p`, carrying the product, unit and coproduct of `D` to those of `P` (`gauge_isometry`,
  `gauge_range`, `gauge_mul`, `gauge_unit`, `gauge_comul`), with `χ (1_D ⊗ v) = v ⊗ u` (`gauge_seed`).

The seed statements rest on a general fact about dictionaries (`MoritaDict.SeedPasses`,
`MoritaDict.Rel.seed`): when two dictionaries pass the seed `v`, corresponding maps agree after
inserting `v`.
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

/-- The left action of an endomorphism `z` of the unit on `X`. -/
def unitLeft (z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X := (λ_ X).inv ≫ (z ▷ X) ≫ (λ_ X).hom

/-- The right action of an endomorphism `z` of the unit on `X`. -/
def unitRight (z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X := (ρ_ X).inv ≫ (X ◁ z) ≫ (ρ_ X).hom

/-- Left action by a unit endomorphism is natural. -/
theorem unitLeft_natural (z : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    unitLeft z X ≫ f = f ≫ unitLeft z Y := by
  unfold unitLeft
  simp only [Category.assoc]
  rw [← MonoidalCategory.leftUnitor_naturality, ← MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.leftUnitor_inv_naturality_assoc]

/-- Right action by a unit endomorphism is natural. -/
theorem unitRight_natural (z : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    unitRight z X ≫ f = f ≫ unitRight z Y := by
  unfold unitRight
  simp only [Category.assoc]
  rw [← MonoidalCategory.rightUnitor_naturality, MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.rightUnitor_inv_naturality_assoc]

namespace MoritaDict

variable {M : C}

/-- The dictionary `u` passes the seed `v : 1 → M` with the map `s` on the words:
`u (1_Y ⊗ v) = v ⊗ s`. -/
def SeedPasses (v : 𝟙_ C ⟶ M) {Y X : C} (u : Y ⊗ M ⟶ M ⊗ X) (s : Y ⟶ X) : Prop :=
  (ρ_ Y).inv ≫ (Y ◁ v) ≫ u = s ≫ (λ_ X).inv ≫ (v ▷ X)

/-- The seed passes through the unit dictionary with the identity gauge. -/
theorem SeedPasses.unitDict (v : 𝟙_ C ⟶ M) : SeedPasses v (unitDict M) (𝟙 (𝟙_ C)) := by
  unfold SeedPasses MoritaDict.unitDict; monoidal

/-- Passing of the seed is preserved by tensor products of dictionaries. -/
theorem SeedPasses.tensor {v : 𝟙_ C ⟶ M} {Y X Y' X' : C} {u₁ : Y ⊗ M ⟶ M ⊗ X}
    {u₂ : Y' ⊗ M ⟶ M ⊗ X'} {s : Y ⟶ X} {s' : Y' ⟶ X'} (h : SeedPasses v u₁ s)
    (h' : SeedPasses v u₂ s') : SeedPasses v (MoritaDict.tens u₁ u₂) ((Y ◁ s') ≫ (s ▷ X')) := by
  unfold SeedPasses at *
  calc (ρ_ (Y ⊗ Y')).inv ≫ ((Y ⊗ Y') ◁ v) ≫ MoritaDict.tens u₁ u₂
      = (Y ◁ ((ρ_ Y').inv ≫ (Y' ◁ v) ≫ u₂)) ≫ (α_ Y M X').inv ≫ (u₁ ▷ X') ≫ (α_ M X X').hom := by
        unfold tens; monoidal
    _ = (Y ◁ s') ≫ (Y ◁ ((λ_ X').inv ≫ (v ▷ X'))) ≫ (α_ Y M X').inv ≫ (u₁ ▷ X') ≫
          (α_ M X X').hom := by
        rw [h', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (Y ◁ s') ≫ (((ρ_ Y).inv ≫ (Y ◁ v) ≫ u₁) ▷ X') ≫ (α_ M X X').hom := by monoidal
    _ = (Y ◁ s') ≫ ((s ≫ (λ_ X).inv ≫ (v ▷ X)) ▷ X') ≫ (α_ M X X').hom := by rw [h]
    _ = ((Y ◁ s') ≫ (s ▷ X')) ≫ (λ_ (X ⊗ X')).inv ≫ (v ▷ (X ⊗ X')) := by monoidal

/-- **Corresponding maps agree on the seed**: if `g` corresponds to `f` and both dictionaries pass
the seed `v` with `v^* v = p`, then `g s₂ = s₁ f` after the left action of `p`. -/
theorem Rel.seed {v : 𝟙_ C ⟶ M} {p : 𝟙_ C ⟶ 𝟙_ C} (hv : v ≫ d.adjoint v = p) {Y₁ X₁ Y₂ X₂ : C}
    {u₁ : Y₁ ⊗ M ⟶ M ⊗ X₁} {u₂ : Y₂ ⊗ M ⟶ M ⊗ X₂} {g : Y₁ ⟶ Y₂} {f : X₁ ⟶ X₂}
    {s₁ : Y₁ ⟶ X₁} {s₂ : Y₂ ⟶ X₂} (h : Rel u₁ u₂ g f) (h₁ : SeedPasses v u₁ s₁)
    (h₂ : SeedPasses v u₂ s₂) : g ≫ s₂ ≫ unitLeft p X₂ = s₁ ≫ f ≫ unitLeft p X₂ := by
  unfold Rel at h
  unfold SeedPasses at h₁ h₂
  have e : g ≫ s₂ ≫ (λ_ X₂).inv ≫ (v ▷ X₂) = s₁ ≫ f ≫ (λ_ X₂).inv ≫ (v ▷ X₂) := by
    calc g ≫ s₂ ≫ (λ_ X₂).inv ≫ (v ▷ X₂) = g ≫ (ρ_ Y₂).inv ≫ (Y₂ ◁ v) ≫ u₂ := by rw [h₂]
      _ = (ρ_ Y₁).inv ≫ (Y₁ ◁ v) ≫ (g ▷ M) ≫ u₂ := by
          rw [MonoidalCategory.rightUnitor_inv_naturality_assoc,
            MonoidalCategory.whisker_exchange_assoc]
      _ = (ρ_ Y₁).inv ≫ (Y₁ ◁ v) ≫ u₁ ≫ (M ◁ f) := by rw [h]
      _ = s₁ ≫ (λ_ X₁).inv ≫ (v ▷ X₁) ≫ (M ◁ f) := by
          rw [reassoc_of% h₁]
      _ = s₁ ≫ f ≫ (λ_ X₂).inv ≫ (v ▷ X₂) := by
          rw [← MonoidalCategory.whisker_exchange, ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
  have e' := congrArg (· ≫ (d.adjoint v ▷ X₂) ≫ (λ_ X₂).hom) e
  simp only [Category.assoc] at e'
  have hp : (v ▷ X₂) ≫ (d.adjoint v ▷ X₂) = p ▷ X₂ := by
    rw [← MonoidalCategory.comp_whiskerRight, hv]
  unfold unitLeft
  rw [reassoc_of% hp] at e'
  exact e'

end MoritaDict

namespace EndAlgebra

variable {A : EndAlgebra d}

/-- The action on the wire of a state `s : 1 → M Mᵛ`. -/
def stateAct (A : EndAlgebra d) (s : 𝟙_ C ⟶ A.M ⊗ A.Md) : A.M ⟶ A.M :=
  (λ_ A.M).inv ≫ (s ▷ A.M) ≫ A.wireAct

/-- The state `s` of `E` passes `D` literally. -/
def FixesState {D : C} (c : Passage d (A.M ⊗ A.Md) D) (s : 𝟙_ C ⟶ A.M ⊗ A.Md) : Prop :=
  (λ_ D).inv ≫ (s ▷ D) ≫ c.map = (ρ_ D).inv ≫ (D ◁ s)

namespace FrobeniusProbe

open MoritaDict

variable {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- `χ` intertwines the transported action with the wire action, typed on `D ⊗ M`. -/
theorem chiL_linear :
    transportRaw X.c A.wireAct ≫ X.chiL = ((A.M ⊗ A.Md) ◁ X.chiL) ≫ wireOn X.P :=
  X.chi_linear'

/-- **A state fixed by the host passage passes `χ`**: `χ (1_D ⊗ s) = (s ⊗ 1_P) χ`. -/
theorem chi_fixed {s : 𝟙_ C ⟶ A.M ⊗ A.Md} (hfix : FixesState X.c s) :
    (X.DF.obj ◁ A.stateAct s) ≫ X.chiL = X.chiL ≫ (A.stateAct s ▷ X.P) := by
  unfold FixesState at hfix
  have L : (λ_ (X.DF.obj ⊗ A.M)).inv ≫ (s ▷ (X.DF.obj ⊗ A.M)) ≫ transportRaw X.c A.wireAct =
      X.DF.obj ◁ A.stateAct s := by
    calc (λ_ (X.DF.obj ⊗ A.M)).inv ≫ (s ▷ (X.DF.obj ⊗ A.M)) ≫ transportRaw X.c A.wireAct
        = (((λ_ X.DF.obj).inv ≫ (s ▷ X.DF.obj) ≫ X.c.map) ▷ A.M) ≫
            (α_ X.DF.obj (A.M ⊗ A.Md) A.M).hom ≫ (X.DF.obj ◁ A.wireAct) := by
          unfold transportRaw; monoidal
      _ = (((ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ s)) ▷ A.M) ≫
            (α_ X.DF.obj (A.M ⊗ A.Md) A.M).hom ≫ (X.DF.obj ◁ A.wireAct) := by rw [hfix]
      _ = X.DF.obj ◁ A.stateAct s := by unfold stateAct; monoidal
  have R : (λ_ (X.DF.obj ⊗ A.M)).inv ≫ (s ▷ (X.DF.obj ⊗ A.M)) ≫ ((A.M ⊗ A.Md) ◁ X.chiL) ≫
      wireOn X.P = X.chiL ≫ (A.stateAct s ▷ X.P) := by
    rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    unfold wireOn stateAct; monoidal
  rw [← L, Category.assoc, Category.assoc, X.chiL_linear, R]

/-- **Opposite positions commute with `P`** (Section 15): if the curry `s` of the right
multiplication by `z` is fixed by the host passage, then `z P = P z`. -/
theorem unitCommutes_of_fixed (he : A.EvNorm) (z : 𝟙_ C ⟶ 𝟙_ C) {s : 𝟙_ C ⟶ A.M ⊗ A.Md}
    (hfix : FixesState X.c s) (hact : A.stateAct s = unitRight z A.M) :
    UnitCommutes z X.P := by
  have h1 := X.chi_fixed hfix
  rw [hact] at h1
  have h2 : (X.DF.obj ◁ unitRight z A.M) ≫ X.chiL = X.chiL ≫ (A.M ◁ unitRight z X.P) := by
    have a : X.DF.obj ◁ unitRight z A.M = unitRight z (X.DF.obj ⊗ A.M) := by
      unfold unitRight; monoidal
    have b : unitRight z (A.M ⊗ X.P) = A.M ◁ unitRight z X.P := by
      unfold unitRight; monoidal
    rw [a, unitRight_natural, b]
  have h3 : X.chiL ≫ (A.M ◁ unitRight z X.P) = X.chiL ≫ (A.M ◁ unitLeft z X.P) := by
    rw [← h2, h1]
    congr 1
    unfold unitRight unitLeft; monoidal
  have h4 : A.M ◁ unitRight z X.P = A.M ◁ unitLeft z X.P := by
    have u := X.chiL_unitary.2
    calc A.M ◁ unitRight z X.P = d.adjoint X.chiL ≫ X.chiL ≫ (A.M ◁ unitRight z X.P) := by
          rw [← Category.assoc, u, Category.id_comp]
      _ = A.M ◁ unitLeft z X.P := by rw [h3, ← Category.assoc, u, Category.id_comp]
  exact (A.whiskerLeft_injective he h4).symm

/-- **The seed of the corner** (Section 15): the seed `v : 1 → M` with `v^* v = p` and `p v = v`, the
state `s_v` of `E` acting on `M` by `v v^*` and fixed by the host passage, and `D` supported on the
right by `p`. -/
structure SeedData where
  p : 𝟙_ C ⟶ 𝟙_ C
  v : 𝟙_ C ⟶ A.M
  sv : 𝟙_ C ⟶ A.M ⊗ A.Md
  v_norm : v ≫ d.adjoint v = p
  v_supp : p ≫ v = v
  sv_act : A.stateAct sv = d.adjoint v ≫ v
  sv_fixed : FixesState X.c sv
  D_supp : unitRight p X.DF.obj = 𝟙 X.DF.obj

namespace SeedData

variable {X} (G : X.SeedData)

/-- **The seed gauge** `u : D → P`, `χ (d ⊗ v) = v ⊗ u(d)`. -/
def gauge : X.DF.obj ⟶ X.P :=
  (ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v) ≫ X.chiL ≫ (d.adjoint G.v ▷ X.P) ≫ (λ_ X.P).hom

/-- The seed passes through the left comparison `chiL` with the gauge. -/
theorem gauge_seed : SeedPasses G.v X.chiL G.gauge := by
  unfold SeedPasses gauge
  have hc := X.chi_fixed G.sv_fixed
  rw [G.sv_act] at hc
  calc (ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v) ≫ X.chiL
      = (ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v) ≫ (X.DF.obj ◁ (d.adjoint G.v ≫ G.v)) ≫ X.chiL := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc G.v, G.v_norm, G.v_supp]
    _ = ((ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ G.v) ≫ X.chiL ≫ (d.adjoint G.v ▷ X.P) ≫
          (λ_ X.P).hom) ≫ (λ_ X.P).inv ≫ (G.v ▷ X.P) := by
        rw [hc]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.comp_whiskerRight]

/-- The adjoint seed absorbs the gauge projection. -/
theorem adjoint_seed_supp : d.adjoint G.v ≫ G.p = d.adjoint G.v := by
  have := congrArg d.adjoint G.v_supp
  rw [d.adjoint_comp, ← G.v_norm, d.adjoint_comp, d.adjoint_adjoint] at this
  rw [← G.v_norm, ← Category.assoc, Category.assoc, this]

/-- The gauge is supported on the gauge projection. -/
theorem gauge_supp : G.gauge ≫ unitLeft G.p X.P = G.gauge := by
  unfold gauge unitLeft
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, G.adjoint_seed_supp]

/-- **The seed gauge is an isometry.** -/
theorem gauge_isometry : G.gauge ≫ d.adjoint G.gauge = 𝟙 X.DF.obj := by
  have hc := X.chi_fixed G.sv_fixed
  rw [G.sv_act] at hc
  have cc := X.chiL_unitary.1
  have adjg : d.adjoint G.gauge = (λ_ X.P).inv ≫ (G.v ▷ X.P) ≫ d.adjoint X.chiL ≫
      (X.DF.obj ◁ d.adjoint G.v) ≫ (ρ_ X.DF.obj).hom := by
    unfold gauge
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
      d.adjoint_leftUnitor, Category.assoc]
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  rw [adjg]
  unfold gauge
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, ← reassoc_of% hc, reassoc_of% cc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have : (G.v ≫ d.adjoint G.v ≫ G.v) ≫ d.adjoint G.v = G.p := by
    rw [← Category.assoc G.v, G.v_norm, G.v_supp, G.v_norm]
  rw [this]
  exact G.D_supp

/-- **The range of the seed gauge** is the corner `p P`. -/
theorem gauge_range : d.adjoint G.gauge ≫ G.gauge = unitLeft G.p X.P := by
  have hc := X.chi_fixed G.sv_fixed
  rw [G.sv_act] at hc
  have cc := X.chiL_unitary.2
  have adjg : d.adjoint G.gauge = (λ_ X.P).inv ≫ (G.v ▷ X.P) ≫ d.adjoint X.chiL ≫
      (X.DF.obj ◁ d.adjoint G.v) ≫ (ρ_ X.DF.obj).hom := by
    unfold gauge
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
      d.adjoint_leftUnitor, Category.assoc]
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  rw [adjg]
  unfold gauge unitLeft
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hc, reassoc_of% cc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  have : (G.v ≫ d.adjoint G.v ≫ G.v) ≫ d.adjoint G.v = G.p := by
    rw [← Category.assoc G.v, G.v_norm, G.v_supp, G.v_norm]
  rw [this]

/-- The tensor gauge is supported on the gauge projection of `P ⊗ P`. -/
theorem tens_gauge_supp :
    ((X.DF.obj ◁ G.gauge) ≫ (G.gauge ▷ X.P)) ≫ unitLeft G.p (X.P ⊗ X.P) =
      (X.DF.obj ◁ G.gauge) ≫ (G.gauge ▷ X.P) := by
  have e : unitLeft G.p (X.P ⊗ X.P) = unitLeft G.p X.P ▷ X.P := by
    unfold unitLeft; monoidal
  rw [e, Category.assoc, ← MonoidalCategory.comp_whiskerRight, G.gauge_supp]

/-- **The seed gauge is multiplicative.** -/
theorem gauge_mul (he : A.EvNorm) :
    X.DF.mul ≫ G.gauge = ((X.DF.obj ◁ G.gauge) ≫ (G.gauge ▷ X.P)) ≫ X.mulP := by
  have h := Rel.seed G.v_norm (X.rel_mul he) (G.gauge_seed.tensor G.gauge_seed) G.gauge_seed
  rw [G.gauge_supp, ← unitLeft_natural] at h
  simpa only [Category.assoc, reassoc_of% G.tens_gauge_supp] using h

/-- **The seed gauge is unital on the corner**: `u η_D = p η_P`. -/
theorem gauge_unit (he : A.EvNorm) : X.DF.unit ≫ G.gauge = X.unitP ≫ unitLeft G.p X.P := by
  have h := Rel.seed G.v_norm (X.rel_unit he) (SeedPasses.unitDict G.v) G.gauge_seed
  rw [G.gauge_supp, Category.id_comp] at h
  exact h

end SeedData

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
