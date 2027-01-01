module

public import SymPlGH.Evaluation.Odd.Chains.WireBlockAct
public import SymPlGH.Evaluation.Odd.Chains.WireRightLegPass
public import SymPlGH.Evaluation.Odd.Chains.BlockActRightLeg
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.MidCapsWords
public import SymPlGH.Evaluation.Odd.Chains.EndLaws
public import SymPlGH.Evaluation.Odd.Chains.DoubleCutHost
public import SymPlGH.Evaluation.Odd.Chains.WireModule
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal

/-!
# The range of a chart from its isometry and a trace count (Lemma 15.16)

See Lemma 15.16 (the chart is unitary after a scalar), Lemma 15.16
(the projection `e` has rank `m` in every block, so the double cut has the dimension of the host).

In a ℂ-linear dagger category with a faithful linear trace on the endomorphisms of an object `Z`:

* `proj_eq_of_le_of_trace`: **a projection below a projection with the same trace is that projection** (their
  difference is a projection of trace zero);
* `chart_range_of_iso_trace`: **a chart `G : X → Z` isometric up to `κ > 0` from a projection `p` (`G G^* = κ p`,
  `p G = G`) whose range lies in a projection `π` (`G π = G`) is isometric onto `π` (`G^* G = κ π`) as soon as the
  traces match, `tr_Z (G^* G) = κ tr_Z π`**; with a cyclic pair of traces this is `tr_X p = tr_Z π`
  (`chart_range_of_iso_trace_cyclic`);
* `BimCat.matTrace`: the trace of the matrix of an endomorphism of bimodules, faithful (`BimCat.matTrace_faithful`)
  and cyclic across two objects (`BimCat.matTrace_cyclic`).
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

/-- **A projection below a projection with the same faithful trace is that projection.** -/
theorem proj_eq_of_le_of_trace {Z : C} (tr : (Z ⟶ Z) →ₗ[ℂ] ℂ)
    (faithful : ∀ f : Z ⟶ Z, tr (d.adjoint f ≫ f) = 0 → f = 0) {P₀ π : Z ⟶ Z} (hPa : d.adjoint P₀ = P₀)
    (hP : P₀ ≫ P₀ = P₀) (hπa : d.adjoint π = π) (hπ : π ≫ π = π) (hle : P₀ ≫ π = P₀) (htr : tr P₀ = tr π) : P₀ = π := by
  have hle' : π ≫ P₀ = P₀ := by
    have h := congrArg d.adjoint hle
    rw [d.adjoint_comp, hπa, hPa] at h
    exact h
  have hq : d.adjoint (π - P₀) ≫ (π - P₀) = π - P₀ := by
    rw [map_sub, hπa, hPa, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, hπ, hle, hle', hP]
    abel
  have h0 : tr (d.adjoint (π - P₀) ≫ (π - P₀)) = 0 := by rw [hq, map_sub, htr, sub_self]
  exact (sub_eq_zero.mp (faithful _ h0)).symm

/-- **A chart isometric up to `κ` from `p` with range in `π` is isometric onto `π` when the traces match.** -/
theorem chart_range_of_iso_trace {X Z : C} (tr : (Z ⟶ Z) →ₗ[ℂ] ℂ)
    (faithful : ∀ f : Z ⟶ Z, tr (d.adjoint f ≫ f) = 0 → f = 0) {G : X ⟶ Z} {p : X ⟶ X} {π : Z ⟶ Z} {κ : ℝ}
    (hκ : 0 < κ) (hiso : G ≫ d.adjoint G = (κ : ℂ) • p) (hpG : p ≫ G = G) (hπa : d.adjoint π = π)
    (hπ : π ≫ π = π) (hGπ : G ≫ π = G) (htr : tr (d.adjoint G ≫ G) = (κ : ℂ) * tr π) :
    d.adjoint G ≫ G = (κ : ℂ) • π := by
  have hk : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  set P₀ := ((κ : ℂ)⁻¹) • (d.adjoint G ≫ G) with hPdef
  have hκr : (starRingEnd ℂ) ((κ : ℂ)⁻¹) = (κ : ℂ)⁻¹ := by rw [map_inv₀, Complex.conj_ofReal]
  have hPa : d.adjoint P₀ = P₀ := by
    rw [hPdef, map_smulₛₗ, d.adjoint_comp, d.adjoint_adjoint, hκr]
  have hP : P₀ ≫ P₀ = P₀ := by
    rw [hPdef, Linear.smul_comp, Linear.comp_smul, smul_smul]
    have e : (d.adjoint G ≫ G) ≫ (d.adjoint G ≫ G) = (κ : ℂ) • (d.adjoint G ≫ G) := by
      calc (d.adjoint G ≫ G) ≫ (d.adjoint G ≫ G) = d.adjoint G ≫ (G ≫ d.adjoint G) ≫ G := by
            simp only [Category.assoc]
        _ = (κ : ℂ) • (d.adjoint G ≫ G) := by rw [hiso, Linear.smul_comp, Linear.comp_smul, hpG]
    rw [e, smul_smul, mul_assoc, inv_mul_cancel₀ hk, mul_one]
  have hle : P₀ ≫ π = P₀ := by rw [hPdef, Linear.smul_comp, Category.assoc, hGπ]
  have htrP : tr P₀ = tr π := by
    rw [hPdef, map_smul, htr, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  have h := proj_eq_of_le_of_trace tr faithful hPa hP hπa hπ hle htrP
  rw [← h, hPdef, smul_smul, mul_inv_cancel₀ hk, one_smul]

namespace BimCat

open Matrix
open scoped ComplexOrder

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The trace of the matrix of an endomorphism of a bimodule. -/
def matTrace (M : BimCat F) : (M ⟶ M) →ₗ[ℂ] ℂ where
  toFun f := (mat f).trace
  map_add' f g := by rw [mat_add, Matrix.trace_add]
  map_smul' c f := by rw [mat_smul, Matrix.trace_smul, RingHom.id_apply]

/-- The matrix trace of an endomorphism is the trace of its matrix. -/
theorem matTrace_apply {M : BimCat F} (f : M ⟶ M) : matTrace M f = (mat f).trace := rfl

/-- **The matrix trace is faithful**: `tr (f^* f) = 0` forces `f = 0`. -/
theorem matTrace_faithful {M : BimCat F} (f : M ⟶ M)
    (h : matTrace M ((bimMonoidalDagger (F := F)).adjoint f ≫ f) = 0) : f = 0 := by
  have h' : (mat f * (mat f)ᴴ).trace = 0 := h
  have h0 : mat f = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h'
  exact mat_injective (h0.trans rfl)

/-- **The matrix trace is cyclic across two objects.** -/
theorem matTrace_cyclic {M N : BimCat F} (G : M ⟶ N) :
    matTrace N ((bimMonoidalDagger (F := F)).adjoint G ≫ G) =
      matTrace M (G ≫ (bimMonoidalDagger (F := F)).adjoint G) := by
  change (mat G * (mat G)ᴴ).trace = ((mat G)ᴴ * mat G).trace
  exact Matrix.trace_mul_comm _ _

end BimCat

end SymPlGH.Evaluation.Odd.Chains
