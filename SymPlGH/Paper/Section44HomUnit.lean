module

public import SymPlGH.Decision.Compile.Bal.CornerShape
public import SymPlGH.Evaluation.Odd.Chains.BimUnit

/-!
# The vectors of a realized object (Theorem 44.4, Step 5; (VB4))

In the realization of a category in the bimodules over the reference `K`, a vector `1 ⟶ X` is
determined by the image of the unit of `K`: the unit bimodule is the regular bimodule, whose left
action carries the coordinates of `1` to all coordinate vectors. So the vectors on `X` span at most
`dim G(X)` dimensions (`finrank_hom_unit_le`): at most `dim 𝒩` scalars (`finrank_end_unit_le`),
and at most `(dim Ex)^j` vectors on a string of `j ≥ 1` exchangeable wires (`finrank_states_le_card`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedRows

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile.Bal
open scoped Matrix

universe u v

section Regular

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)

/-- The coordinates of the unit of the reference. -/
def unitCoord : Fin F.k → ℂ := fun i => F.τ (F.b i)

/-- The left action carries the coordinates of the unit to the coordinates of `a`. -/
theorem leftMat_mulVec_unitCoord (a : K) : F.leftMat a *ᵥ unitCoord F = fun i => F.τ (F.b i * a) := by
  funext i
  have h := F.sum_coord 1 (F.sandwich (F.b i * a) 1)
  simp only [RefFrobenius.sandwich_apply, mul_one] at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, unitCoord]
  refine Finset.sum_congr rfl fun l _ => ?_
  change F.τ (F.b i * (a * F.b l)) * F.τ (F.b l) = F.τ (F.b l) * F.τ (F.b i * a * F.b l)
  rw [mul_comm, mul_assoc]

/-- The left action of a basis element carries the coordinates of the unit to a coordinate vector. -/
theorem leftMat_b_mulVec_unitCoord (l : Fin F.k) : F.leftMat (F.b l) *ᵥ unitCoord F = Pi.single l 1 := by
  rw [leftMat_mulVec_unitCoord]
  funext i
  rw [F.orthonormal]
  by_cases h : i = l
  · subst h; simp
  · simp [h]

/-- **A map out of the unit bimodule is determined by the image of the unit.** -/
theorem eq_zero_of_mulVec_unitCoord {M : BimCat F} (m : unitObj F ⟶ M) (h : mat m *ᵥ unitCoord F = 0) : m = 0 := by
  apply mat_injective
  ext x l
  have e : mat m *ᵥ (F.leftMat (F.b l) *ᵥ unitCoord F) = M.bim.left (F.b l) *ᵥ (mat m *ᵥ unitCoord F) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    exact m.left_comm (F.b l)
  rw [h, Matrix.mulVec_zero, leftMat_b_mulVec_unitCoord] at e
  have := congrFun e x
  simp only [Matrix.mulVec_single, Pi.zero_apply] at this
  simpa using this

end Regular

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The vectors on a realized object span at most its dimension.** -/
theorem finrank_hom_unit_le (X : C) : Module.finrank ℂ (𝟙_ C ⟶ X) ≤ Fintype.card (G.obj X).bim.ι := by
  let r : (𝟙_ C ⟶ X) →ₗ[ℂ] ((G.obj X).bim.ι → ℂ) :=
    { toFun := fun f => mat (G.ε.hom ≫ G.map f) *ᵥ unitCoord F
      map_add' := fun f g => by
        rw [map_add, Preadditive.comp_add, mat_add, Matrix.add_mulVec]
      map_smul' := fun c f => by
        rw [map_smul, Linear.comp_smul, mat_smul, Matrix.smul_mulVec]; rfl }
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 := eq_zero_of_mulVec_unitCoord F (G.ε.hom ≫ G.map f) hf
    have h1 : G.map f = 0 := by
      have := congrArg (fun g => G.ε.inv ≫ g) h0
      simpa using this
    exact G.injective (h1.trans (map_zero G.map).symm)
  calc Module.finrank ℂ (𝟙_ C ⟶ X) ≤ Module.finrank ℂ ((G.obj X).bim.ι → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hr
    _ = _ := Module.finrank_fintype_fun_eq_card ℂ

include G in
/-- **The scalars span at most the dimension of the reference.** -/
theorem finrank_end_unit_le : Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) ≤ F.k := by
  refine (finrank_hom_unit_le G _).trans (le_of_eq ?_)
  rw [← card_eq_of_iso G.ε]
  exact Fintype.card_fin _

/-- **The vectors on a string of `j ≥ 1` exchangeable wires** span at most the `j`-th power of the
largest dimension of the two wires. -/
theorem finrank_states_le_card (D : Bool → C) (U : Word Bool) (hU : 0 < wlen U) :
    Module.finrank ℂ (𝟙_ C ⟶ real D U) ≤
      max (Fintype.card (G.obj (D false)).bim.ι) (Fintype.card (G.obj (D true)).bim.ι) ^ wlen U :=
  (finrank_hom_unit_le G _).trans (card_real_le G D U hU)

end Functor

end SymPlGH.Paper.PrintedRows
