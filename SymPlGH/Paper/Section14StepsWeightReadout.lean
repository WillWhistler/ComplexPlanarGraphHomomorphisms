module

public import SymPlGH.Paper.Section14StepsWeightStrings
public import SymPlGH.Paper.Section14StepsDisplacementType

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readout of a weight of the right side (Section 14.6, Lemma 14.19, (W4) for `k_f`)

The dual `𝕎^∨` is identified with the span of the vectors `e^{(1)}_J` on the right colours, the columns of
`conj(e^{(-1)})` (`eWc`); the bases `(e^{(1)}_J)` and `(e^{(-1)}_J)` are dual to each other. Under this
identification the transposed arrays of `𝕎^{(e)}` are the compressions of the `P^{(e-2,e)}_{zx}`
(`Lsq_transpose`, `Pab_mul_eWc`), because `conj ρ^{e,e-2}_{zx} = ρ^{e-2,e}_{xz}` (`Pab_transpose`).

For the string `𝕏_f = 𝕎^{(3)∨} ⋯ 𝕎^{(2j+1)∨} 𝕄̂_f` and the readout `k_f` (`StepsWireSystem.chainFormR`):

* `chainR_slide` : the left colour slides past `k_f`, by (14.rectprod) applied `j` times and (14.Jleft);
* `chainR_absorb` : `k_f` absorbs the right colour, each factor being given by a vector matched at `y`: `q_y`
  for every `𝕎^{(e)}` and `J(P_Y e_y)` for `𝕄̂_f`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl)

/-- The vectors `e^{(1)}_J`, the columns of `conj(e^{(-1)})`. -/
def eWc : Matrix ι Cl ℂ := Q.eW.map star

theorem eWc_iso : (eWc Q)ᴴ * eWc Q = 1 := by
  ext I J
  have h := congrArg star (Matrix.ext_iff.mpr Q.eW_iso I J)
  simp only [Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star] at h
  simp only [eWc, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, star_star]
  rw [h]
  by_cases hIJ : I = J
  · subst hIJ; simp
  · simp [Matrix.one_apply, hIJ]

theorem st_eWc (y : ι) (J : Cl) : Q.st * eWc Q y J = phiR Q y J := by
  simp only [eWc, Matrix.map_apply, SquareClasses.eW, Matrix.of_apply, phiR]
  split_ifs
  · rw [star_mul', star_star, ← SquareClasses.star_st Q, star_inv₀, star_star, ← mul_assoc,
      SquareClasses.star_st Q, mul_inv_cancel₀ Q.st_ne_zero, one_mul]
  · simp

theorem Pab_transpose (a b : ℤ) (z x : ι) : (Pab C a b z x)ᵀ = Pab C b a x z := by
  ext y y'
  simp only [Pab, rankOne, transpose_apply, Matrix.smul_apply, vecMulVec_apply, rho, Pi.star_apply, star_mul',
    star_star, smul_eq_mul]
  ring

theorem Lsq_transpose (e : ℤ) (x z : ι) :
    (Q.Lsq e x z)ᵀ = (eWc Q)ᴴ * Pab C (e - 2) e z x * eWc Q := by
  rw [SquareClasses.Lsq, transpose_mul, transpose_mul, Pab_transpose]
  have h1 : (Q.eWᴴ)ᵀ = eWc Q := by ext; simp [eWc]
  have h2 : Q.eWᵀ = (eWc Q)ᴴ := by ext; simp [eWc]
  rw [h1, h2, Matrix.mul_assoc]

/-- **The transposed arrays of `𝕎^{(e)}` are the compressions of `P^{(e-2,e)}`**: `P^{(e-2,e)}_{zx} e^{(1)} =
e^{(1)} (L^{(e)}_{xz})^T`. -/
theorem Pab_mul_eWc (e : ℤ) (x z : ι)
    (hcomm : Q.eW * Q.eWᴴ * Pab C e (e - 2) x z = Pab C e (e - 2) x z * (Q.eW * Q.eWᴴ)) :
    Pab C (e - 2) e z x * eWc Q = eWc Q * (Q.Lsq e x z)ᵀ := by
  have hc' : eWc Q * (eWc Q)ᴴ * Pab C (e - 2) e z x = Pab C (e - 2) e z x * (eWc Q * (eWc Q)ᴴ) := by
    have h3 : (Q.eW * Q.eWᴴ)ᵀ = eWc Q * (eWc Q)ᴴ := by
      ext; simp [eWc, Matrix.mul_apply, mul_comm]
    have h4 : (Pab C e (e - 2) x z)ᵀ = Pab C (e - 2) e z x := Pab_transpose e (e - 2) x z
    rw [← h3, ← h4]
    calc (Q.eW * Q.eWᴴ)ᵀ * (Pab C e (e - 2) x z)ᵀ = (Pab C e (e - 2) x z * (Q.eW * Q.eWᴴ))ᵀ :=
          (transpose_mul _ _).symm
      _ = (Q.eW * Q.eWᴴ * Pab C e (e - 2) x z)ᵀ := by rw [hcomm]
      _ = _ := transpose_mul _ _
  rw [Lsq_transpose Q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc', Matrix.mul_assoc, Matrix.mul_assoc,
    eWc_iso, Matrix.mul_one]

omit [DecidableEq Cl] in
/-- **The left colour slides past a product of forms on a string** (14.rectprod): if it slides past the forms
`u` on `𝕏₁` with the exponents `a₁, b` and past `v` on `𝕏₂` with `b, a₂`, it slides past the entrywise products
`u ⊙ v` on `𝕏₁ 𝕏₂` with `a₁, a₂`. -/
theorem slide_join [Nonempty ι] {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    {a₁ a₂ b : ℤ} (hb : (pw C b).IsHadamard) (u : ι → X₁ → ℂ) (v : ι → X₂ → ℂ)
    (L₁ : ι → ι → Matrix X₁ X₁ ℂ) (L₂ : ι → ι → Matrix X₂ X₂ ℂ)
    (h₁ : ∀ z x, Pab C a₁ b z x * Matrix.of u = Matrix.of u * L₁ z x)
    (h₂ : ∀ z x, Pab C b a₂ z x * Matrix.of v = Matrix.of v * L₂ z x) (z x : ι) :
    Pab C a₁ a₂ z x * Matrix.of (fun y (p : X₁ × X₂) => u y p.1 * v y p.2) =
      Matrix.of (fun y (p : X₁ × X₂) => u y p.1 * v y p.2) * stringPass L₁ L₂ z x := by
  ext y ⟨μ, ζ⟩
  have col : ∀ (M : Matrix ι ι ℂ) (F : ι → X₁ × X₂ → ℂ) (q : X₁ × X₂),
      (M * Matrix.of F) y q = (M *ᵥ fun y' => F y' q) y := fun M F q => by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [col]
  have e := Pab_rectprod (a := a₁) (e := a₂) hb z x (fun y' => u y' μ) (fun y' => v y' ζ)
  have e' : (Pab C a₁ a₂ z x *ᵥ fun y' => u y' μ * v y' ζ) = ∑ x', (Pab C a₁ b x' x *ᵥ fun y' => u y' μ) *
      (Pab C b a₂ z x' *ᵥ fun y' => v y' ζ) := e
  rw [e']
  have c1 : ∀ x', (Pab C a₁ b x' x *ᵥ fun y' => u y' μ) = fun y' => ∑ μ', u y' μ' * L₁ x' x μ' μ := fun x' => by
    funext y'
    have := congrFun (congrFun (h₁ x' x) y') μ
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  have c2 : ∀ x', (Pab C b a₂ z x' *ᵥ fun y' => v y' ζ) = fun y' => ∑ ζ', v y' ζ' * L₂ z x' ζ' ζ := fun x' => by
    funext y'
    have := congrFun (congrFun (h₂ z x') y') ζ
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  simp only [c1, c2]
  simp only [Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply, Matrix.of_apply, stringPass, Matrix.sum_apply,
    kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x', ∑ ζ', ∑ μ', u y μ' * L₁ x' x μ' μ * (v y ζ' * L₂ z x' ζ' ζ)
      = ∑ x', ∑ μ', ∑ ζ', u y μ' * L₁ x' x μ' μ * (v y ζ' * L₂ z x' ζ' ζ) :=
        Finset.sum_congr rfl fun x' _ => Finset.sum_comm
    _ = ∑ μ', ∑ x', ∑ ζ', u y μ' * L₁ x' x μ' μ * (v y ζ' * L₂ z x' ζ' ζ) := Finset.sum_comm
    _ = ∑ μ', ∑ ζ', ∑ x', u y μ' * L₁ x' x μ' μ * (v y ζ' * L₂ z x' ζ' ζ) :=
        Finset.sum_congr rfl fun μ' _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun μ' _ => Finset.sum_congr rfl fun ζ' _ =>
        Finset.sum_congr rfl fun x' _ => by ring

theorem of_phiR : Matrix.of (phiR Q) = Q.st • eWc Q := by
  ext y J; simp [← st_eWc Q y J]

/-- **The left colour slides past the readout of a weight of the right side** (Lemma 14.19, (W4)): by
(14.rectprod) applied `k` times and the relation at the top. -/
theorem chainR_slide [Nonempty ι] {top : WireType ι} (ψ : ι → top.X → ℂ) :
    ∀ (k : ℕ) (e : ℤ), (∀ i < k, (pw C (e + 2 * i)).IsHadamard ∧ ∀ x z,
        Q.eW * Q.eWᴴ * Pab C (e + 2 * i) (e + 2 * i - 2) x z =
          Pab C (e + 2 * i) (e + 2 * i - 2) x z * (Q.eW * Q.eWᴴ)) →
      (∀ z x, Pab C (e + 2 * k - 2) 1 z x * Matrix.of ψ = Matrix.of ψ * top.L z x) →
      ∀ z x, Pab C (e - 2) 1 z x * Matrix.of (chainFormR Q (phiR Q) ψ e k) =
        Matrix.of (chainFormR Q (phiR Q) ψ e k) * (chainR Q e k top).L z x
  | 0, e, _, htop => by
    intro z x
    have := htop z x
    simp only [Nat.cast_zero, mul_zero, add_zero] at this
    exact this
  | k + 1, e, hW, htop => by
    intro z x
    have hW0 := hW 0 (Nat.succ_pos k)
    simp only [Nat.cast_zero, mul_zero, add_zero] at hW0
    have ih := chainR_slide ψ k (e + 2) (fun i hi => by
        have := hW (i + 1) (Nat.succ_lt_succ hi)
        rw [show e + 2 + 2 * (i : ℤ) = e + 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
        exact this)
      (fun z x => by
        rw [show e + 2 + 2 * (k : ℤ) - 2 = e + 2 * ((k + 1 : ℕ) : ℤ) - 2 by push_cast; ring]
        exact htop z x)
    rw [show e + 2 - 2 = e by ring] at ih
    have h1 : ∀ z x, Pab C (e - 2) e z x * Matrix.of (phiR Q) = Matrix.of (phiR Q) * (Q.Lsq e x z)ᵀ :=
      fun z x => by
      rw [of_phiR, Matrix.mul_smul, Matrix.smul_mul, Pab_mul_eWc Q e x z (hW0.2 x z)]
    exact slide_join hW0.1 (phiR Q) (chainFormR Q (phiR Q) ψ (e + 2) k) (fun z x => (Q.Lsq e x z)ᵀ) _ h1 ih z x

end SymPlGH.Paper.StepsWireSystem
