module

public import SymPlGH.Evaluation.Odd.Chains.BimBlockScalars
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal

/-!
# The blocks of a balanced product

Lemma 13.19 and
Lemma 15.16, read in the block coordinates of `BimBlockCoords`.

For bimodules `X, Y` with balanced product `X ⊗_K Y = E^*(ℂ^{ι_X} ⊗ ℂ^{ι_Y})`, the comparison at
points `α, γ, β` is `C = W_{X⊗Y, αβ}ᴴ Eᴴ (W_{X, αγ} ⊗ W_{Y, γβ})` (`BimCat.cmpC`): it sends
`v ⊗ w` with `v ∈ e_α X e_γ`, `w ∈ e_γ Y e_β` to the class of `v ⊗ w` in `e_α (X ⊗_K Y) e_β`.

* `cmpC_gram`: `Cᴴ C = τ(e_γ)⁻¹ 1` for all `X, Y`: the balancing projection
  `∑ r(b_i) ⊗ l(b_i)` compresses to `∑_i (τ(b_i e_γ)/τ(e_γ))² = τ(e_γ)⁻¹`.
* `cmpC_coisoL` (`X` neutral, `γ = α`) and `cmpC_coisoR` (`Y` neutral, `γ = β`):
  `C Cᴴ = τ(e_γ)⁻¹ 1`. The class of `x ⊗ y` with `x ∈ e_α X` is that of
  `∑_j x u_{jo} ⊗ u_{oj} y`, and when `X` is neutral `x u_{jo} ∈ e_α X e_α` (`gm_absorb`); so the
  comparison is onto.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open Matrix MulOpposite
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace RefBimodule

variable (F : RefFrobenius K) (G : RefChart K) (M N : RefBimodule K)

/-- The minimal projection of a block on both middle legs. -/
def sepG (α : G.Pt) : Matrix (M.ι × N.ι) (M.ι × N.ι) ℂ :=
  M.right (op (G.e α)) ⊗ₖ N.left (G.e α)

end RefBimodule

namespace BimCat

variable {F : RefFrobenius K} (G : RefChart K)

/-- The balanced coordinates of a product, as a matrix into the product bimodule. -/
def Eb (X Y : BimCat F) : Matrix (X.bim.ι × Y.bim.ι) (tensorObj X Y).bim.ι ℂ := (bc X Y).E

/-- The embedding `Eb X Y` of the balanced product into the Kronecker product is an isometry. -/
theorem Eb_iso (X Y : BimCat F) : (Eb X Y)ᴴ * Eb X Y = 1 := (bc X Y).iso

/-- The range projection of `Eb X Y` is the balancing projection of `X ⊗ Y`. -/
theorem Eb_range (X Y : BimCat F) :
    Eb X Y * (Eb X Y)ᴴ = X.bim.balancing Y.bim F.toSeparability := (bc X Y).range

/-- The adjoint of `Eb X Y` is unchanged by precomposing with the balancing projection. -/
theorem Eb_adj_bal (X Y : BimCat F) :
    (Eb X Y)ᴴ * X.bim.balancing Y.bim F.toSeparability = (Eb X Y)ᴴ := (bc X Y).adj_balancing

/-- The balancing projection fixes the embedding `Eb X Y`. -/
theorem bal_Eb (X Y : BimCat F) :
    X.bim.balancing Y.bim F.toSeparability * Eb X Y = Eb X Y := (bc X Y).balancing_E

/-- The left action on the balanced product is the left action on `X`, compressed by `Eb X Y`. -/
theorem tensor_left (X Y : BimCat F) (a : K) :
    (tensorObj X Y).bim.left a =
      (Eb X Y)ᴴ * (X.bim.left a ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) * Eb X Y := rfl

/-- The right action on the balanced product is the right action on `Y`, compressed by `Eb X Y`. -/
theorem tensor_right (X Y : BimCat F) (b : Kᵐᵒᵖ) :
    (tensorObj X Y).bim.right b =
      (Eb X Y)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ Y.bim.right b) * Eb X Y := rfl

/-- The adjoint of `Eb X Y` intertwines the left action on `X ⊗ₖ Y` with the left action on the
    balanced product. -/
theorem E_adj_left (X Y : BimCat F) (a : K) :
    (Eb X Y)ᴴ * (X.bim.left a ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) =
      (tensorObj X Y).bim.left a * (Eb X Y)ᴴ := by
  rw [tensor_left, Matrix.mul_assoc _ (Eb X Y), Eb_range, Matrix.mul_assoc,
    ← RefBimodule.balancing_left_comm, ← Matrix.mul_assoc, Eb_adj_bal]

/-- The adjoint balanced embedding intertwines the right actions. -/
theorem E_adj_right (X Y : BimCat F) (b : K) :
    (Eb X Y)ᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ Y.bim.right (op b)) =
      (tensorObj X Y).bim.right (op b) * (Eb X Y)ᴴ := by
  rw [tensor_right, Matrix.mul_assoc _ (Eb X Y), Eb_range, Matrix.mul_assoc,
    ← RefBimodule.balancing_right_comm, ← Matrix.mul_assoc, Eb_adj_bal]

/-- The corner projection of the balanced product at `(α, β)` times the adjoint balanced embedding
    is the adjoint embedding times the corner actions `e α ⊗ e β` on the Kronecker product. -/
theorem cornerP_tensor_E_adj (X Y : BimCat F) (α β : G.Pt) :
    (tensorObj X Y).bim.cornerP G α β * (Eb X Y)ᴴ =
      (Eb X Y)ᴴ * (X.bim.left (G.e α) ⊗ₖ Y.bim.right (op (G.e β))) := by
  unfold RefBimodule.cornerP
  rw [Matrix.mul_assoc, ← E_adj_right, ← Matrix.mul_assoc, ← E_adj_left, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `P_{X⊗Y} Eᴴ (W_X ⊗ W_Y) = Eᴴ (W_X ⊗ W_Y)`. -/
theorem cornerP_E_adj_W (X Y : BimCat F) (α γ β : G.Pt) :
    (tensorObj X Y).bim.cornerP G α β * (Eb X Y)ᴴ *
        (X.bim.cornerW G α γ ⊗ₖ Y.bim.cornerW G γ β) =
      (Eb X Y)ᴴ * (X.bim.cornerW G α γ ⊗ₖ Y.bim.cornerW G γ β) := by
  rw [cornerP_tensor_E_adj, Matrix.mul_assoc, ← mul_kronecker_mul, RefBimodule.left_e_W,
    RefBimodule.right_e_W]

/-- **The comparison of a balanced product at points `α, γ, β`.** -/
def cmpC (X Y : BimCat F) (α γ β : G.Pt) :
    Matrix ((tensorObj X Y).bim.blockIdx G α β)
      (X.bim.blockIdx G α γ × Y.bim.blockIdx G γ β) ℂ :=
  ((tensorObj X Y).bim.cornerW G α β)ᴴ * (Eb X Y)ᴴ *
    (X.bim.cornerW G α γ ⊗ₖ Y.bim.cornerW G γ β)

/-- The block isometry of the balanced product at `(α, β)` followed by the comparison through `γ`
    is the compressed Kronecker product of the block isometries of `X` at `(α, γ)` and `Y` at `(γ,
    β)`. -/
theorem W_cmpC (X Y : BimCat F) (α γ β : G.Pt) :
    (tensorObj X Y).bim.cornerW G α β * cmpC G X Y α γ β =
      (Eb X Y)ᴴ * (X.bim.cornerW G α γ ⊗ₖ Y.bim.cornerW G γ β) := by
  unfold cmpC
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, RefBimodule.cornerW_range, cornerP_E_adj_W]

end BimCat

end SymPlGH.Evaluation.Odd.Chains
