module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.LinearCombination

/-!
# Cycles of matchgates: the objects of Lemma 46.7

Notation for Lemma 46.7 and Corollary 46.8.

* A function of `n` bits is a function `Finset (Fin n) → ℂ` on the sets of the places of its ones,
  as in Section 27; the matchgate identities (27.mgi) are
  `SymPlGH.Bridge.CaiFuMatchgateIdentities`.
* `W = (ℂ²)^{⊗ l}` has the basis `|α⟩`, `α : Finset (Fin l)`; operators on `W` are matrices
  indexed by `Finset (Fin l)`.
* `annihilation n j` is the Jordan–Wigner operator `a_j = Z^{⊗ j} ⊗ a ⊗ 1^{⊗ (n-1-j)}` with
  `a|1⟩ = |0⟩`, `a|0⟩ = 0`, `Z = diag(1, -1)`: it sends `|S⟩` with `j ∈ S` to
  `(-1)^{#{i ∈ S, i < j}} |S \ {j}⟩` and kills `|S⟩` with `j ∉ S`; `creation n j` is its
  transpose.
* `majorana l (j, 0) = a_j + a_j†` and `majorana l (j, 1) = i (a_j - a_j†)`.
* `lambdaOp l = Σ_j (a_j ⊗ a_j† + a_j† ⊗ a_j)`, which is `½ Σ_k γ_k ⊗ γ_k`
  (`lambdaOp_eq_majorana`).
* `parityOp l = Z^{⊗ l}`; a matrix has a parity if `P A P = ± A`.
* `matchgateClass l` is the class `𝒢` of matrices with a parity whose `A ⊗ A` commutes with
  `Λ_l`.
* `gammaMatrix l Γ` is `A_Γ(α, β) = Γ(α_1, …, α_l, β_l, …, β_1)`: the first `l` bits are the row
  and the last `l` bits, read backwards, the column. `revOp l` is the reversal of the `l` bits.
* `ProductFormSpectrum l B`: the nonzero eigenvalues of `B`, with algebraic multiplicities, are the
  numbers `c ∏_{i ∈ S} t_i`, `S ⊆ {1, …, m}`, for some `m ≤ l` and nonzero `c, t_1, …, t_m`, or
  there are none; stated on the characteristic polynomial.
-/

@[expose] public section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset Polynomial
open scoped Kronecker symmDiff

/-! ## Operators on `W` -/

/-- The Jordan–Wigner sign `(-1)^{#{i ∈ S, i < j}}`. -/
def jwSign {n : ℕ} (S : Finset (Fin n)) (j : Fin n) : ℂ := (-1) ^ (S.filter (· < j)).card

/-- The Jordan–Wigner annihilation operator `a_j` on `n` modes:
`a_j |S⟩ = (-1)^{#{i ∈ S, i < j}} |S \ {j}⟩` for `j ∈ S`, and `0` otherwise. -/
def annihilation (n : ℕ) (j : Fin n) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  Matrix.of fun S T => if j ∈ T ∧ S = T.erase j then jwSign T j else 0

/-- The Jordan–Wigner creation operator `a_j†`, the transpose of `a_j`. -/
def creation (n : ℕ) (j : Fin n) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  (annihilation n j).transpose

/-- The index set of the `2l` Majorana operators: `(j, 0)` and `(j, 1)` for the mode `j`. -/
abbrev MajoranaIndex (l : ℕ) : Type := Fin l × Fin 2

/-- The Majorana operators `γ_{(j,0)} = a_j + a_j†`, `γ_{(j,1)} = i (a_j - a_j†)`. -/
def majorana (l : ℕ) (k : MajoranaIndex l) : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  if k.2 = 0 then annihilation l k.1 + creation l k.1
  else Complex.I • (annihilation l k.1 - creation l k.1)

/-- `γ(v) = Σ_k v_k γ_k`. -/
def majoranaOf (l : ℕ) (v : MajoranaIndex l → ℂ) : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  ∑ k, v k • majorana l k

/-- `Λ_l = Σ_j (a_j ⊗ a_j† + a_j† ⊗ a_j)`. -/
def lambdaOp (l : ℕ) :
    Matrix (Finset (Fin l) × Finset (Fin l)) (Finset (Fin l) × Finset (Fin l)) ℂ :=
  ∑ j, (annihilation l j ⊗ₖ creation l j + creation l j ⊗ₖ annihilation l j)

/-- The parity operator `P = Z^{⊗ l}`, diagonal with entries `(-1)^{|S|}`. -/
def parityOp (l : ℕ) : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  Matrix.diagonal fun S => (-1) ^ S.card

/-- A matrix has a parity: `P A P = A` (even) or `P A P = -A` (odd). -/
def HasParity {l : ℕ} (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) : Prop :=
  parityOp l * A * parityOp l = A ∨ parityOp l * A * parityOp l = -A

/-- The class `𝒢`: matrices with a parity such that `A ⊗ A` commutes with `Λ_l`. -/
def matchgateClass (l : ℕ) : Set (Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) :=
  {A | HasParity A ∧ lambdaOp l * (A ⊗ₖ A) = (A ⊗ₖ A) * lambdaOp l}

/-! ## Functions of `2l` bits as matrices -/

/-- The place of the bit `α_j` (row bit `j`) among the `2l` bits: `j`. -/
def rowPlace (l : ℕ) (j : Fin l) : Fin (2 * l) := ⟨j, by omega⟩

/-- The place of the bit `β_j` (column bit `j`) among the `2l` bits: `2l - 1 - j`, so that the
last `l` bits are `β_l, …, β_1`. -/
def colPlace (l : ℕ) (j : Fin l) : Fin (2 * l) := ⟨2 * l - 1 - j, by omega⟩

theorem rowPlace_injective (l : ℕ) : Function.Injective (rowPlace l) := by
  intro i j h
  simp only [rowPlace, Fin.mk.injEq] at h
  exact Fin.ext h

theorem colPlace_injective (l : ℕ) : Function.Injective (colPlace l) := by
  intro i j h
  simp only [colPlace, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

/-- The set of `2l` bits `(α_1, …, α_l, β_l, …, β_1)`. -/
def joinSet (l : ℕ) (α β : Finset (Fin l)) : Finset (Fin (2 * l)) :=
  α.map ⟨rowPlace l, rowPlace_injective l⟩ ∪ β.map ⟨colPlace l, colPlace_injective l⟩

/-- The matrix `A_Γ(α, β) = Γ(α_1, …, α_l, β_l, …, β_1)` of a function `Γ` of `2l` bits. -/
def gammaMatrix (l : ℕ) (Γ : Finset (Fin (2 * l)) → ℂ) :
    Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  Matrix.of fun α β => Γ (joinSet l α β)

/-- The reversal of a set of bits: `j ↦ l - 1 - j`. -/
def revSet (l : ℕ) (S : Finset (Fin l)) : Finset (Fin l) := S.map Fin.revPerm.toEmbedding

/-- The operator `Rev` reversing the `l` bits: `Rev |S⟩ = |rev S⟩`. -/
def revOp (l : ℕ) : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  Matrix.of fun S T => if S = revSet l T then 1 else 0

/-! ## The product form of a spectrum -/

/-- The nonzero eigenvalues of `B`, with algebraic multiplicities, are the numbers
`c ∏_{i ∈ S} t_i`, `S ⊆ {1, …, m}`, for some `m ≤ l` and nonzero `c, t_1, …, t_m`, or there
are none. -/
def ProductFormSpectrum {ι : Type} [Fintype ι] [DecidableEq ι] (l : ℕ) (B : Matrix ι ι ℂ) :
    Prop :=
  (∃ k : ℕ, B.charpoly = X ^ k) ∨
    ∃ m ≤ l, ∃ c : ℂ, c ≠ 0 ∧ ∃ t : Fin m → ℂ, (∀ i, t i ≠ 0) ∧
      ∃ k : ℕ, B.charpoly = X ^ k * ∏ S : Finset (Fin m), (X - C (c * ∏ i ∈ S, t i))

/-! ## Basic facts -/

theorem annihilation_apply (n : ℕ) (j : Fin n) (S T : Finset (Fin n)) :
    annihilation n j S T = if j ∈ T ∧ S = T.erase j then jwSign T j else 0 := rfl

theorem creation_apply (n : ℕ) (j : Fin n) (S T : Finset (Fin n)) :
    creation n j S T = if j ∈ S ∧ T = S.erase j then jwSign S j else 0 := rfl

theorem gammaMatrix_apply (l : ℕ) (Γ : Finset (Fin (2 * l)) → ℂ) (α β : Finset (Fin l)) :
    gammaMatrix l Γ α β = Γ (joinSet l α β) := rfl

theorem parityOp_mul_parityOp (l : ℕ) : parityOp l * parityOp l = 1 := by
  rw [parityOp, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext S
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- `γ_{(j,0)} ⊗ γ_{(j,0)} + γ_{(j,1)} ⊗ γ_{(j,1)} = 2 (a_j ⊗ a_j† + a_j† ⊗ a_j)`, so
`Λ_l = ½ Σ_k γ_k ⊗ γ_k`. -/
theorem lambdaOp_eq_majorana (l : ℕ) :
    lambdaOp l = (1 / 2 : ℂ) • ∑ k : MajoranaIndex l, majorana l k ⊗ₖ majorana l k := by
  rw [lambdaOp, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  simp only [majorana, Fin.isValue, ite_true, one_ne_zero, ite_false]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, kroneckerMap_apply, Matrix.sub_apply,
    smul_eq_mul]
  linear_combination (-1 / 2 : ℂ) * (annihilation l j x.1 y.1 - creation l j x.1 y.1) *
    (annihilation l j x.2 y.2 - creation l j x.2 y.2) * Complex.I_sq

end SymPlGH.Paper.MatchgateCycles
