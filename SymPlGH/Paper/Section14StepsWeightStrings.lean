module

public import SymPlGH.Paper.Section14StepsWireTypes
public import SymPlGH.Paper.Section14StepsSquareRangeCalib

/-!
# The strings of the weights and their readouts (Section 14.6, Lemma 14.19, `The wires of the weights')

With the square classes `Q` of `C`, the range of the squares `𝕎^{(e)}` is the wire type `sqType Q e` (basis
`Cl`, the passages `L^{(e)}`, `R^{(e)}` of Lemma 14.15). For a weight read off the wire `𝕄̂` (the top):

* the string of a weight of the left side is `𝕎^{(1)} 𝕎^{(-1)} ⋯ 𝕎^{(3-2j)} 𝕄̂` (`chainL Q 1 j top`), of the right
  side `𝕎^{(3)∨} 𝕎^{(5)∨} ⋯ 𝕎^{(2j+1)∨} 𝕄̂` (`chainR Q 3 j top`);
* its readout is the tensor product of the forms `φ_x` on the factors `𝕎` and the form `ψ_x` on the top
  (`chainFormL`, `chainFormR`): for the left side `φ_x(χ) = t^{1/2} (S χ)(x)` (`phiL`), for the right side
  `φ_y(λ) = t^{1/2} λ(y)` with the dual basis `e^{(1)}_J` (`phiR`), and `ψ_x(X) = (J^* X)(x)`;
* `chain_value` : on the vector `v^{⊗j} ⊗ w` (`chainVecL`, `chainVecR`) the readout takes the value
  `(∑_μ v_μ φ_x(μ))^j ∑_ζ w_ζ ψ_x(ζ)`;
* `phiL_pI` : `∑_μ p_I(μ) φ_x(μ) = α_x [cl(x) = I]`; `phiR_single` : `φ_y(J) = β_y [cl(y) = J]`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl)

/-- **The range of the squares `𝕎^{(e)}` as a wire type.** -/
def sqType (e : ℤ) : WireType ι where
  X := Cl
  L := Q.Lsq e
  R := Q.Rsq e

/-- The string `𝕎^{(e)} 𝕎^{(e-2)} ⋯` (`k` factors) followed by `top`. -/
def chainL : ℤ → ℕ → WireType ι → WireType ι
  | _, 0, top => top
  | e, k + 1, top => WireType.join (sqType Q e) (chainL (e - 2) k top)

/-- The string `𝕎^{(e)∨} 𝕎^{(e+2)∨} ⋯` (`k` factors) followed by `top`. -/
def chainR : ℤ → ℕ → WireType ι → WireType ι
  | _, 0, top => top
  | e, k + 1, top => WireType.join (sqType Q e).dual (chainR (e + 2) k top)

variable {top : WireType ι}

/-- The tensor product form `φ_x ⊗ ⋯ ⊗ φ_x ⊗ ψ_x` on `chainL`. -/
def chainFormL (φ : ι → Cl → ℂ) (ψ : ι → top.X → ℂ) : ∀ (e : ℤ) (k : ℕ), ι → (chainL Q e k top).X → ℂ
  | _, 0 => ψ
  | e, k + 1 => fun x p => φ x p.1 * chainFormL φ ψ (e - 2) k x p.2

/-- The tensor product form on `chainR`. -/
def chainFormR (φ : ι → Cl → ℂ) (ψ : ι → top.X → ℂ) : ∀ (e : ℤ) (k : ℕ), ι → (chainR Q e k top).X → ℂ
  | _, 0 => ψ
  | e, k + 1 => fun x p => φ x p.1 * chainFormR φ ψ (e + 2) k x p.2

/-- The tensor product vector `v ⊗ ⋯ ⊗ v ⊗ w` on `chainL`. -/
def chainVecL (v : Cl → ℂ) (w : top.X → ℂ) : ∀ (e : ℤ) (k : ℕ), (chainL Q e k top).X → ℂ
  | _, 0 => w
  | e, k + 1 => fun p => v p.1 * chainVecL v w (e - 2) k p.2

/-- The tensor product vector on `chainR`. -/
def chainVecR (v : Cl → ℂ) (w : top.X → ℂ) : ∀ (e : ℤ) (k : ℕ), (chainR Q e k top).X → ℂ
  | _, 0 => w
  | e, k + 1 => fun p => v p.1 * chainVecR v w (e + 2) k p.2

theorem chain_valueL (v : Cl → ℂ) (w : top.X → ℂ) (φ : ι → Cl → ℂ) (ψ : ι → top.X → ℂ) :
    ∀ (e : ℤ) (k : ℕ) (x : ι), ∑ ζ, chainVecL Q v w e k ζ * chainFormL Q φ ψ e k x ζ =
      (∑ μ, v μ * φ x μ) ^ k * ∑ ζ, w ζ * ψ x ζ
  | _, 0, x => by simp only [chainVecL, chainFormL, pow_zero, one_mul]; rfl
  | e, k + 1, x => by
    have ih := chain_valueL v w φ ψ (e - 2) k x
    change ∑ p : Cl × (chainL Q (e - 2) k top).X, v p.1 * chainVecL Q v w (e - 2) k p.2 *
      (φ x p.1 * chainFormL Q φ ψ (e - 2) k x p.2) = _
    rw [Fintype.sum_prod_type]
    simp only [show ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) from fun a b c d => by ring,
      ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ]
    ring

theorem chain_valueR (v : Cl → ℂ) (w : top.X → ℂ) (φ : ι → Cl → ℂ) (ψ : ι → top.X → ℂ) :
    ∀ (e : ℤ) (k : ℕ) (x : ι), ∑ ζ, chainVecR Q v w e k ζ * chainFormR Q φ ψ e k x ζ =
      (∑ μ, v μ * φ x μ) ^ k * ∑ ζ, w ζ * ψ x ζ
  | _, 0, x => by simp only [chainVecR, chainFormR, pow_zero, one_mul]; rfl
  | e, k + 1, x => by
    have ih := chain_valueR v w φ ψ (e + 2) k x
    change ∑ p : Cl × (chainR Q (e + 2) k top).X, v p.1 * chainVecR Q v w (e + 2) k p.2 *
      (φ x p.1 * chainFormR Q φ ψ (e + 2) k x p.2) = _
    rw [Fintype.sum_prod_type]
    simp only [show ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) from fun a b c d => by ring,
      ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ]
    ring

/-- The form `φ_x(χ) = t^{1/2} (S χ)(x)` on `𝕎`, in the basis `e^{(-1)}_J`. -/
def phiL (x : ι) (J : Cl) : ℂ := Q.st * Q.T x J

/-- The form `φ_y(λ) = t^{1/2} λ(y)` on `𝕎^∨`, in the dual basis `e^{(1)}_J`: `β_y [cl(y) = J]`. -/
def phiR (y : ι) (J : Cl) : ℂ := if Q.clR y = J then Q.β y else 0

theorem phiL_pI [Nonempty ι] (x : ι) (I : Cl) :
    ∑ μ, Q.pI I μ * phiL Q x μ = if Q.clL x = I then Q.α x else 0 := by
  have e1 : ∑ μ, Q.pI I μ * phiL Q x μ = Q.st * (Q.T *ᵥ Q.pI I) x := by
    simp only [phiL, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hcol : Q.eWL.col I = Q.eWL *ᵥ Pi.single I 1 := (mulVec_single_one _ _).symm
  have e2 : Q.T *ᵥ Q.pI I = Q.eWL.col I := by
    calc Q.T *ᵥ Q.pI I = (Q.S * (Q.eW * Q.eWᴴ) * Q.Sᴴ * Q.eWL) *ᵥ Pi.single I 1 := by
          rw [SquareClasses.pI, SquareClasses.T, hcol]; simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (Q.eWL * Q.eWLᴴ * Q.eWL) *ᵥ Pi.single I 1 := by rw [Q.S_proj, Q.sq_sq_adj]
      _ = Q.eWL.col I := by rw [Matrix.mul_assoc, Q.eWL_iso, Matrix.mul_one, hcol]
  rw [e1, e2]
  simp only [Matrix.col_apply, SquareClasses.eWL, Matrix.of_apply]
  split_ifs
  · rw [← mul_assoc, mul_inv_cancel₀ Q.st_ne_zero, one_mul]
  · rw [mul_zero]

/-- The form `ψ_x(X) = (J^* X)(x)` on the top `𝕄̂`, for `J` in the basis of `𝕄̂`. -/
def psiJ {r : ℕ} (J : Matrix (Fin r) ι ℂ) (x : ι) (g : Fin r) : ℂ := star (J g x)

theorem psiJ_value {r : ℕ} (J : Matrix (Fin r) ι ℂ) (f : ι → ℂ) (x : ι) :
    ∑ g, (J *ᵥ f) g * psiJ J x g = ((Jᴴ * J) *ᵥ f) x := by
  rw [← mulVec_mulVec]
  simp only [psiJ, mulVec, dotProduct, conjTranspose_apply]
  exact Finset.sum_congr rfl fun g _ => mul_comm (∑ y, J g y * f y) (star (J g x))

end SymPlGH.Paper.StepsWireSystem
