module

public import SymPlGH.Decision.Compile.Bal.CornerShape
public import SymPlGH.Decision.Spaces.Pair.StrandBound
public import SymPlGH.Tensor.Symmetry.DirectSum

@[expose] public section

attribute [local simp] Function.swap

/-!
# Sizes of realized objects

Theorem 43.9: all dimensions count ordinary complex coordinates, including for bimodules. For a
realization `G` of a monoidal dagger category in bimodules: an isometry does not increase the size
(`card_le_of_isometry`, from the strand bound), a tensor product has at most the product of the sizes (`card_tensor_obj_le`), an
orthogonal sum has at most the sum of the sizes of its summands (`card_le_of_orthDecomp`), and the unit has the
size of the reference (`card_unit_obj`). For the self-adjoint ranges a range has at most the size of its ambient
object (`card_ranges_le`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile.Bal
open SymPlGH.Tensor.Symmetry

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The realized size of a tensor product.** -/
theorem card_tensor_obj_le (X Y : C) :
    Fintype.card (G.obj (X ⊗ Y)).bim.ι ≤ Fintype.card (G.obj X).bim.ι * Fintype.card (G.obj Y).bim.ι := by
  rw [← card_eq_of_iso (G.μ X Y)]
  exact card_tensor_le _ _

/-- **The realized unit has the size of the unit bimodule.** -/
theorem card_unit_obj : Fintype.card (G.obj (𝟙_ C)).bim.ι = Fintype.card (𝟙_ (BimCat F)).bim.ι :=
  (card_eq_of_iso G.ε).symm

/-- **The realized size of an orthogonal sum** is at most the sum of the sizes of its summands. -/
theorem card_le_of_orthDecomp {X : C} {n : ℕ} {A : Fin n → C} (O : OrthDecomp d X n A) :
    Fintype.card (G.obj X).bim.ι ≤ ∑ j, Fintype.card (G.obj (A j)).bim.ι := by
  classical
  have h1 : (1 : Matrix (G.obj X).bim.ι (G.obj X).bim.ι ℂ) =
      ∑ j, mat (G.map (O.ι j)) * mat (G.map (d.adjoint (O.ι j))) := by
    have := congrArg (fun f => mat (G.map f)) O.total
    simp only [map_sum, G.map_id, mat_id] at this
    rw [← this]
    have e : ∀ (s : Finset (Fin n)) (g : Fin n → (G.obj X ⟶ G.obj X)),
        mat (∑ j ∈ s, g j) = ∑ j ∈ s, mat (g j) := fun s g => map_sum (matAddHom (M := G.obj X) (N := G.obj X)) g s
    rw [e]
    simp only [G.map_comp, mat_comp]
  let P : Matrix (G.obj X).bim.ι (Σ j, (G.obj (A j)).bim.ι) ℂ :=
    Matrix.of fun x y => mat (G.map (O.ι y.1)) x y.2
  let Q : Matrix (Σ j, (G.obj (A j)).bim.ι) (G.obj X).bim.ι ℂ :=
    Matrix.of fun y x => mat (G.map (d.adjoint (O.ι y.1))) y.2 x
  have hPQ : P * Q = 1 := by
    rw [h1]
    ext x x'
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma, Matrix.sum_apply]
  have := card_le_of_mul_eq_one P Q hPQ
  rwa [Fintype.card_sigma] at this

/-- **A self-adjoint range is realized with at most the size of its ambient object.** -/
theorem card_ranges_le (P : TargetRanges d) :
    Fintype.card (G.ranges.obj P).bim.ι ≤ Fintype.card (G.obj P.obj.X).bim.ι := by
  have h : mat (adj (G.rι P)) * mat (G.rι P) = 1 := by
    rw [← mat_comp, G.rι_iso, mat_id]
  exact card_le_of_mul_eq_one _ _ h

end SymPlGH.Decision.Bounded
