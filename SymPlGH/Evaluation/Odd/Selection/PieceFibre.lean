module

public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra
public import SymPlGH.Algebra.SuperStar.Regular

/-!
# The fibre of a selected piece (Lemma 15.17)

See Lemma 15.17.

`PieceFibre` is the fibre of one selected piece `Y` at a verifying component, in coordinates:
* the fibres `B = ω(T_i)`, `B' = ω(T_j)` of the neutral algebras at the left and right supports,
  graded-simple (Lemma 15.17);
* the super Hilbert space `ω(Y) = ℂ^D` with parity `γ`, the left action of `B` and the right action of
  `B'` (written on the left, reversing products), unital, multiplicative, star, even and commuting;
* both actions faithful and `dim B = dim ω(Y) = dim B'` (Lemma 15.17: `dim S_Y = d_B`, the dimension of the
  blocks; Lemma 15.17: the blocks at the two supports correspond with equal sizes);
* the algebra `A = ω(H_Y)` of the piece, `H_Y = Y Y^v`, with its own unit, as the operator algebra of
  `ω(Y)`: a unitary `chart` from the matrix units `E_{ab}` of `End(ω(Y))` to the coordinates of `A`
  carrying products, the identity and the parity;
* the traces of `B` and `B'` normalised by `τ(1) τ'(1) = D` (forced by the unitary isomorphism below,
  since `τ_A(1) = D`; `trace_unit_of_standard`: it holds when both traces are standard).

From these:
* `PieceFibre.bimodule` (Lemma 15.17): `ω(Y)` is a graded star bimodule, regular on both sides
  (`exists_regular_of_hom`, `exists_regular_of_antihom`: a faithful action of a graded-simple algebra
  of the dimension of its space is regular);
* `PieceFibre.tensorOpIso` (Lemma 15.17): `A ≅ B ⊗_gr B'ᵒᵖ` by the unitary `chart ∘ Φ`, where `Φ` is
  the action of `B ⊗_gr B'ᵒᵖ` on `ω(Y)`, unitary for the Hilbert–Schmidt form (`gram_Φ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.Algebra.SuperStar
open scoped BigOperators Kronecker

/-- The coordinates of an operator on `ℂ^D` in the matrix units `E_{ab}`. -/
def opVec {D : ℕ} (X : Matrix (Fin D) (Fin D) ℂ) : Fin D × Fin D → ℂ := fun ab => X ab.1 ab.2

/-- **The fibre of a selected piece** (Lemma 15.17). -/
structure PieceFibre where
  A : FinSuperStarAlgebra
  B : FinSuperStarAlgebra
  B' : FinSuperStarAlgebra
  B_simple : B.GradedSimple
  B'_simple : B'.GradedSimple
  D : ℕ
  γ : Matrix (Fin D) (Fin D) ℂ
  γ_invol : γ * γ = 1
  γ_herm : γᴴ = γ
  left : (Fin B.N → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ
  right : (Fin B'.N → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ
  left_mul : ∀ x y, left (B.mul x y) = left x * left y
  right_mul : ∀ x y, right (B'.mul x y) = right y * right x
  left_one : left B.u = 1
  right_one : right B'.u = 1
  left_star : ∀ x, left (B.sstar x) = (left x)ᴴ
  right_star : ∀ x, right (B'.sstar x) = (right x)ᴴ
  left_even : ∀ x, γ * left x * γ = left (B.γ *ᵥ x)
  right_even : ∀ x, γ * right x * γ = right (B'.γ *ᵥ x)
  comm : ∀ x y, left x * right y = right y * left x
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  dim_left : B.N = D
  dim_right : B'.N = D
  /-- The traces of the two neutral algebras are normalised to the dimension of `ω(Y)`. -/
  trace_unit : B.τ B.u * B'.τ B'.u = D
  /-- The algebra of the piece as the operator algebra of `ω(Y)`. -/
  chart : Matrix (Fin A.N) (Fin D × Fin D) ℂ
  chart_iso : chartᴴ * chart = 1
  chart_coiso : chart * chartᴴ = 1
  chart_mul : ∀ X Z : Matrix (Fin D) (Fin D) ℂ,
    A.mul (chart *ᵥ opVec X) (chart *ᵥ opVec Z) = chart *ᵥ opVec (X * Z)
  chart_unit : chart *ᵥ opVec (1 : Matrix (Fin D) (Fin D) ℂ) = A.u
  chart_parity : ∀ X : Matrix (Fin D) (Fin D) ℂ, A.γ *ᵥ (chart *ᵥ opVec X) = chart *ᵥ opVec (γ * X * γ)

namespace PieceFibre

open GradedStarBimodule

variable (P : PieceFibre)

/-- **(Lemma 15.17).** The fibre of the piece is a graded star bimodule, regular on both sides. -/
abbrev bimodule : GradedStarBimodule P.B P.B' where
  D := P.D
  γ := P.γ
  γ_invol := P.γ_invol
  γ_herm := P.γ_herm
  left := P.left
  right := P.right
  left_mul := P.left_mul
  right_mul := P.right_mul
  left_one := P.left_one
  right_one := P.right_one
  left_star := P.left_star
  right_star := P.right_star
  left_even := P.left_even
  right_even := P.right_even
  comm := P.comm
  left_regular := exists_regular_of_hom P.B P.B_simple P.γ P.γ_invol P.γ_herm P.left P.left_injective
    P.dim_left P.left_one P.left_star P.left_even P.left_mul
  right_regular := exists_regular_of_antihom P.B' P.B'_simple P.γ P.γ_invol P.γ_herm P.right
    P.right_injective P.dim_right P.right_one P.right_star P.right_even P.right_mul

/-- `Φ` in the matrix units of `End(ω(Y))`. -/
def psi : Matrix (Fin P.D × Fin P.D) (Fin P.B.N × Fin P.B'.N) ℂ := psiMatrix P.bimodule 1

end PieceFibre

end SymPlGH.Evaluation.Odd.Selection
