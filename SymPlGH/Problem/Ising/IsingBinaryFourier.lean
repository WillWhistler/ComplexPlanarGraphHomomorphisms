module

public import PlanarHom.CubeDirections
public import SymPlGH.Problem.Ising.IsingFanFourier
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Exact Fourier conjugation of Ising binaries

The normalized Walsh conjugation preserves ordinary matrix multiplication
and transpose. Its entrywise product formula is convolution in the two
Boolean index words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {K : Type*} [Field K] {d : ℕ}

/-- Matrices indexed by a cube. -/
abbrev CubeMatrix (d : ℕ) (K : Type*) := Matrix (Cube d) (Cube d) K

abbrev cubeSize (d : ℕ) : K := (2 : K)^d

/-- The symmetric character matrix of the cube. -/
def cubeWalsh (d : ℕ) : CubeMatrix d K := booleanCharacter

/-- The Boolean character is symmetric. -/
theorem booleanCharacter_symm (x y : Cube d) :
    booleanCharacter (K := K) x y = booleanCharacter y x := by
  unfold booleanCharacter
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> rfl

private theorem cubeWalsh_transpose : (cubeWalsh (K := K) d)ᵀ = cubeWalsh d :=
  Matrix.ext fun i j => booleanCharacter_symm j i

private theorem cubeWalsh_mul_self :
    cubeWalsh (K := K) d * cubeWalsh d = cubeSize (K := K) d • (1 : CubeMatrix d K) := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k, booleanCharacter (K := K) i k * booleanCharacter k j) = _
  rw [sum_booleanCharacter_comp]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split_ifs <;> simp

/-- Inverse change of basis on the rows and forward change of basis
on the columns, with the exact rational scalar. -/
def binaryFourier (A : CubeMatrix d K) : CubeMatrix d K :=
  (cubeSize (K := K) d)⁻¹ • (cubeWalsh d * A * cubeWalsh d)

/-- The binary Fourier transform commutes with transposition. -/
theorem binaryFourier_transpose (A : CubeMatrix d K) :
    binaryFourier Aᵀ = (binaryFourier A)ᵀ := by
  simp only [binaryFourier,Matrix.transpose_smul,Matrix.transpose_mul,
    cubeWalsh_transpose,Matrix.mul_assoc]

private theorem cubeSize_ne_zero [NeZero (2 : K)] : (cubeSize d : K) ≠ 0 :=
  pow_ne_zero _ (NeZero.ne (2 : K))

/-- The binary Fourier transform is multiplicative. -/
theorem binaryFourier_mul [NeZero (2 : K)] (A B : CubeMatrix d K) :
    binaryFourier (A * B) = binaryFourier A * binaryFourier B := by
  let H : CubeMatrix d K := cubeWalsh d
  let q : K := cubeSize d
  have qq : H * H = q • 1 := cubeWalsh_mul_self
  change q⁻¹ • (H * (A * B) * H) = (q⁻¹ • (H * A * H)) * (q⁻¹ • (H * B * H))
  rw [Matrix.smul_mul,Matrix.mul_smul]
  have split : (H * A * H) * (H * B * H) = (H * A) * (H * H) * B * H := by
    simp only [Matrix.mul_assoc]
  have product : (H * A * H) * (H * B * H) = q • (H * (A * B) * H) := by
    rw [split,qq,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc H A B]
  rw [product,← smul_assoc q⁻¹ q,smul_eq_mul,
    inv_mul_cancel₀ (cubeSize_ne_zero (K := K) (d := d)),one_smul]

/-- The binary Fourier transform fixes the identity. -/
theorem binaryFourier_one [NeZero (2 : K)] :
    binaryFourier (1 : CubeMatrix d K) = 1 := by
  rw [binaryFourier,Matrix.mul_one,cubeWalsh_mul_self,← smul_assoc,smul_eq_mul,
    inv_mul_cancel₀ (cubeSize_ne_zero (K := K) (d := d)),one_smul]

/-- The binary Fourier transform is an involution. -/
theorem binaryFourier_involution [NeZero (2 : K)] (A : CubeMatrix d K) :
    binaryFourier (binaryFourier A) = A := by
  let H : CubeMatrix d K := cubeWalsh d
  let q : K := cubeSize d
  have qq : H * H = q • 1 := cubeWalsh_mul_self
  change q⁻¹ • (H * (q⁻¹ • (H * A * H)) * H) = A
  rw [Matrix.mul_smul,Matrix.smul_mul]
  have split : H * (H * A * H) * H = (H * H) * A * (H * H) := by
    simp only [Matrix.mul_assoc]
  have both : H * (H * A * H) * H = q • (q • A) := by
    rw [split,qq,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
  have qLive : q ≠ 0 := cubeSize_ne_zero
  rw [both,← smul_assoc q⁻¹ q,smul_eq_mul,inv_mul_cancel₀ qLive,one_smul,
    ← smul_assoc q⁻¹ q,smul_eq_mul,inv_mul_cancel₀ qLive,one_smul]

/-- The binary Fourier transform preserves the trace. -/
theorem binaryFourier_trace [NeZero (2 : K)] (A : CubeMatrix d K) :
    (binaryFourier A).trace = A.trace := by
  rw [binaryFourier,Matrix.trace_smul,Matrix.trace_mul_cycle,cubeWalsh_mul_self,
    Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul]
  change (cubeSize (K := K) d)⁻¹ * (cubeSize d * A.trace) = A.trace
  rw [← mul_assoc,inv_mul_cancel₀ (cubeSize_ne_zero (K := K) (d := d)),one_mul]

/-- The binary Fourier transform of `A` has entry at `(a, b)` equal to `|cube|⁻¹ ∑_{x, y} χ(a, x)
    χ(b, y) A(x, y)`, with `χ` the Boolean character. -/
theorem binaryFourier_apply (A : CubeMatrix d K) (a b : Cube d) :
    binaryFourier A a b = (cubeSize d)⁻¹ *
      ∑ x : Cube d × Cube d, (booleanCharacter a x.1 * booleanCharacter b x.2) * A x.1 x.2 := by
  change (cubeSize (K := K) d)⁻¹ * (∑ j : Cube d,
    (∑ i : Cube d, booleanCharacter a i * A i j) * booleanCharacter j b) = _
  rw [Fintype.sum_prod_type]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [booleanCharacter_symm j b]
  ring

/-- The binary Fourier transform preserves the entrywise pairing. -/
theorem binaryFourier_pairing [NeZero (2 : K)] (A B : CubeMatrix d K) :
    (∑ i, ∑ j, binaryFourier A i j * binaryFourier B i j) = ∑ i, ∑ j, A i j * B i j := by
  have pair (C D : CubeMatrix d K) : (Cᵀ * D).trace = ∑ i, ∑ j, C i j * D i j := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [← pair,← pair,← binaryFourier_transpose,← binaryFourier_mul,binaryFourier_trace]

end SymPlGH.IsingProbes
