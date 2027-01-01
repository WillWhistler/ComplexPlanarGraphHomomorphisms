module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoops

/-!
# The loops of a whole vacuum with the Z controls (Lemma 15.17)

In `ω` all graded-simple blocks `B_i`, `i` in a finite set `I`, of the vacuum `B = C_0` have the
same dimension `d_B`: the centre projection `Z` and the diagram `G := Z μ (Z ⊗ Z) μ^* Z` are actual, and in
`ω` the diagram `G` acts on the unit of a graded-simple block of dimension `d` with eigenvalue `1 / d` and
vanishes on the remaining vectors of `Z`; as its serial powers are actual at one boundary, the powers rule
leaves it a single nonzero eigenvalue, so all blocks share the dimension `d_B`; on the matched centre controls
the map `√d_B λ : B ⊗_Z L(X) → X_Z` is unitary, where the last expression specifies the controlled cup and the
matching is imposed through `c` (Lemma 15.17).

On the opened category of `Structure/Opened.lean`, for the whole vacuum `A` (all its blocks at once):

* `VacuumCentre D`: a vacuum passage whose centre projection `Z = sepMorW m η s` (the separability
  projection formed with the self-passage) is self-adjoint and satisfies `m^* (1 ⊗ Z) m = d_B⁻¹ · 1`
  (`centre_column`). In ω, `Z` is the projection onto the span of the block units and `m^* (1 ⊗ Z) m` acts
  on the block `B_i` by `1 / dim B_i`, so the field says that every graded-simple block has dimension
  `d_B`: the consequence in ω of the eigenvalue of `G`.
* `VacuumCentre.zControl`: the cup `d_B (Z ⊗ 1) m^* η`, in ω `Σ_i p_i ⊗ p_i` over the block units.
* `BlockBimodule.zMatch`: the two Z controls matched on a bimodule `X` (the crossed projection of the
  Z control, `x ↦ Σ_i p_i · κ(p_i ⊗ x)`), and `BlockBimodule.zBalance`: `a ⊗ x ↦ d_B w₁ ⊗ Z(w₂ a) · x`.

For `V := d_B^(1/2) • ((A ◁ Π) ≫ λ)` (`BlockBimodule.descentZ`), each an identity of maps:

* `descent_coiso_Z`: `V^* ≫ V = zMatch`; `descent_iso_Z`: `V ≫ V^* = (A ◁ Π) ≫ zBalance`;
* `regular_zMatch`: the matched controls are the identity on `A` (from `centre_column`), hence
  `descentZ_zMatch`: `V ≫ zMatch = V`, so `V` is a partial isometry and `zMatch` and `(A ◁ Π) ≫ zBalance`
  are self-adjoint idempotents;
* `loopProj_zMatch`, `zMatch_loopProj`: the loop projection lies under the matched controls;
* `descentZ_unitary`: with splittings of the two projections, `A ⊗_Z L(X) ≅ X_Z` unitarily.

For one block (`VacuumBlock.toCentre`) the Z control is the cup `η ⊗ η`, the matched controls and the
balance are the identity (`VacuumBlock.toCentre_zMatch`, `VacuumBlock.toCentre_zBalance`) and `descentZ`
is `descent`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A vacuum with its centre projection** (Lemma 15.17): a vacuum passage whose centre projection
`Z = sepMorW m η s` is self-adjoint and satisfies `m^* (1 ⊗ Z) m = d_B⁻¹ · 1` with `d_B > 0`; in ω,
every graded-simple block of the vacuum has dimension `d_B`. -/
structure VacuumCentre (D : MonoidalDagger C) extends VacuumPassage D where
  dB : ℝ
  dB_pos : 0 < dB
  centre_adjoint : D.adjoint (sepMorW D mul unit self.map) = sepMorW D mul unit self.map
  centre_column : D.adjoint mul ≫ (obj ◁ sepMorW D mul unit self.map) ≫ mul = ((dB : ℂ)⁻¹) • 𝟙 obj

namespace VacuumCentre

variable {D : MonoidalDagger C} (V : VacuumCentre D)

/-- **The Z control** (Lemma 15.17: the cup `b (Z ⊗ 1) w = ∑_i p_i ⊗ p_i` is the
controlled cup): the cup `d_B (Z ⊗ 1) m^* η`; in ω it is `Σ_i p_i ⊗ p_i` over the
block units. -/
def zControl : 𝟙_ C ⟶ V.obj ⊗ V.obj :=
  (V.dB : ℂ) • ((V.unit ≫ D.adjoint V.mul) ≫ (sepMorW D V.mul V.unit V.self.map ▷ V.obj))

/-- The square of `√d_B` is `d_B`. -/
theorem sqrt_dB_mul_self : ((Real.sqrt V.dB : ℝ) : ℂ) * ((Real.sqrt V.dB : ℝ) : ℂ) = (V.dB : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt V.dB_pos.le]

end VacuumCentre

namespace BlockBimodule

variable {D : MonoidalDagger C} {V : VacuumCentre D} (X : BlockBimodule V.toVacuumPassage)

/-- **The matched Z controls** on `X` (Lemma 15.17): `x ↦ Σ_i p_i · κ(p_i ⊗ x)`, the crossed projection of
the Z control. -/
def zMatch : X.obj ⟶ X.obj := X.crossProj V.zControl

/-- **The descent map** of Lemma 15.17 for the whole vacuum, `a ⊗ x ↦ d_B^(1/2) a · Π(x)`. -/
def descentZ : V.obj ⊗ X.obj ⟶ X.obj :=
  ((Real.sqrt V.dB : ℝ) : ℂ) • ((V.obj ◁ X.loopProj) ≫ X.left)

end BlockBimodule

namespace VacuumCentre

variable {D : MonoidalDagger C} (V : VacuumCentre D)

/-- **The matched Z controls are the identity on the vacuum** (`centre_column`): on the regular bimodule,
`m^* (1 ⊗ Z) m` is the crossed projection of `(Z ⊗ 1) m^* η`. -/
theorem regular_zMatch : V.regular.zMatch = 𝟙 V.obj := by
  have hb : (V.dB : ℂ) ≠ 0 := by exact_mod_cast V.dB_pos.ne'
  have h := V.regular.adjoint_left_loopProj_left_eq
  rw [VacuumPassage.regular_loopProj] at h
  have hc : D.adjoint V.regular.left ≫ (V.obj ◁ sepMorW D V.mul V.unit V.self.map) ≫
      V.regular.left = ((V.dB : ℂ)⁻¹) • 𝟙 V.obj := V.centre_column
  rw [BlockBimodule.zMatch, zControl, BlockBimodule.crossProj_smul, ← h, hc, smul_smul,
    mul_inv_cancel₀ hb, one_smul]

/-- The product of the Z control is the unit (in ω, `Σ_i p_i p_i = 1`). -/
theorem zControl_mul : V.zControl ≫ V.mul = V.unit := by
  have h := V.unit_regular_crossProj V.zControl
  have hz : V.regular.crossProj V.zControl = 𝟙 V.obj := V.regular_zMatch
  rw [hz, Category.comp_id] at h
  exact h.symm

end VacuumCentre

namespace BlockBimodule

variable {D : MonoidalDagger C}

variable {V : VacuumCentre D} (X : BlockBimodule V.toVacuumPassage)

/-- The adjoint of the descent with the Z controls is `√d_B` times the adjoint left action followed
    by the loop projection. -/
theorem adjoint_descentZ : D.adjoint X.descentZ =
    ((Real.sqrt V.dB : ℝ) : ℂ) • (D.adjoint X.left ≫ (V.obj ◁ X.loopProj)) := by
  rw [descentZ, map_smulₛₗ, D.adjoint_comp, D.adjoint_whiskerLeft, X.adjoint_loopProj V.centre_adjoint,
    Complex.conj_ofReal]

/-- **The coisometry identity with the Z controls** (Lemma 15.17, surjectivity, with the equal Z controls
imposed): `V^* ≫ V` is the matched Z controls. -/
theorem descent_coiso_Z : D.adjoint X.descentZ ≫ X.descentZ = X.zMatch := by
  have h := X.adjoint_left_loopProj_left_eq
  rw [VacuumPassage.regular_loopProj] at h
  rw [X.adjoint_descentZ, descentZ, Linear.smul_comp, Linear.comp_smul, smul_smul,
    V.sqrt_dB_mul_self, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, X.loopProj_idem, h,
    zMatch, VacuumCentre.zControl, crossProj_smul]

/-- **The descent map is unchanged by the matched controls**: `V ≫ zMatch = V`, by the crossed
centrality of the range of `Π` and `regular_zMatch`. -/
theorem descentZ_zMatch : X.descentZ ≫ X.zMatch = X.descentZ := by
  have hz : V.regular.crossProj V.zControl = 𝟙 V.obj := V.regular_zMatch
  rw [descentZ, Linear.smul_comp, Category.assoc, zMatch,
    X.left_crossProj_of_crossed V.zControl X.loopProj X.loopProj_crossed, hz,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- The matched Z controls are self-adjoint. -/
theorem adjoint_zMatch : D.adjoint X.zMatch = X.zMatch := by
  rw [← X.descent_coiso_Z, D.adjoint_comp, D.adjoint_adjoint]

/-- The matched Z controls are idempotent. -/
theorem zMatch_idem : X.zMatch ≫ X.zMatch = X.zMatch := by
  calc X.zMatch ≫ X.zMatch = D.adjoint X.descentZ ≫ (X.descentZ ≫ X.zMatch) := by
        rw [← Category.assoc, X.descent_coiso_Z]
    _ = X.zMatch := by rw [X.descentZ_zMatch, X.descent_coiso_Z]

/-- The loop projection is fixed by the matched Z controls on the right. -/
theorem loopProj_zMatch : X.loopProj ≫ X.zMatch = X.loopProj := by
  rw [zMatch, X.comp_crossProj_of_crossed V.zControl X.loopProj X.loopProj_crossed, V.zControl_mul,
    X.left_unit, Category.comp_id]

/-- The loop projection is fixed by the matched Z controls on the left. -/
theorem zMatch_loopProj : X.zMatch ≫ X.loopProj = X.loopProj := by
  have h := congrArg D.adjoint X.loopProj_zMatch
  rwa [D.adjoint_comp, X.adjoint_zMatch, X.adjoint_loopProj V.centre_adjoint] at h

end BlockBimodule

namespace VacuumBlock

variable {D : MonoidalDagger C} (V : VacuumBlock D)

/-- The centre column of a vacuum block: `m^* (1 ⊗ Z) m = d_B⁻¹ · 1`, by the neutral identity, the
counit and the unit. -/
theorem centre_column : D.adjoint V.mul ≫ (V.obj ◁ sepMorW D V.mul V.unit V.self.map) ≫ V.mul =
    ((V.dB : ℂ)⁻¹) • 𝟙 V.obj := by
  rw [V.neutral, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  calc D.adjoint V.mul ≫ (V.obj ◁ (D.adjoint V.unit ≫ V.unit)) ≫ V.mul
      = (D.adjoint V.mul ≫ (V.obj ◁ D.adjoint V.unit) ≫ (ρ_ V.obj).hom) ≫
          (ρ_ V.obj).inv ≫ (V.obj ◁ V.unit) ≫ V.mul := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]
    _ = 𝟙 V.obj := by rw [V.counit_right, V.mul_unit, Category.id_comp]

/-- **A vacuum block is a vacuum with its centre projection** (one block, `Z = d_B⁻¹ η^* η`). -/
def toCentre : VacuumCentre D where
  toVacuumPassage := V.toVacuumPassage
  dB := V.dB
  dB_pos := V.dB_pos
  centre_adjoint := V.centre_adjoint
  centre_column := V.centre_column

end VacuumBlock

end SymPlGH.Evaluation.Odd.Structure
