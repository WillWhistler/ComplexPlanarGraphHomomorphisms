module

public import SymPlGH.Evaluation.Structural.CodeVec
public import SymPlGH.Evaluation.Structural.CodeAlphabet

/-!
# The matrix product of the pair is generated

See Section 17: `m_C = I ⊗ ω* ⊗ I` on `C ⊗ C`, `C = V V`,
`m_C(vec Z₁ ⊗ vec Z₂) = vec (Z₁ Z₂)`, a plane composite of the genuine cap and identities.
On the code, `m_C (U ⊗ U) = d^(-1/2) U Δ†` (`matProd_codeIso`), so the product of the code is
`μ_K = √d P_K m_C (P_K ⊗ P_K)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {n : ℕ}

/-- The matrix product of the pair, `m_C`. -/
def matProd : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  fun p q => if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ q.2.2 = p.2 then 1 else 0

/-- `m_C` as a composite of the genuine cap, identities and coherence maps. -/
theorem matProd_eq :
    (matProd : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.uniqueProd (Fin n) Unit)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (evM (Equiv.refl (Fin n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) := by
  rw [mul_ofEquiv]
  ext ⟨x, y⟩ ⟨⟨x₁, y₁⟩, x₂, y₂⟩
  simp only [submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, ofEquiv_apply, evM, Matrix.of_apply, Equiv.refl_apply,
    Equiv.uniqueProd_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq, matProd]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  by_cases h1 : x = x₁ <;> by_cases h2 : y₁ = x₂ <;> by_cases h3 : y₂ = y <;>
    simp [h1, h2, h3, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  all_goals simp_all [eq_comm]

variable (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- `m_C` is generated. -/
theorem matProd_mem : (matProd : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ) ∈
    (codeAlphabet D PK).homSpan (.tensor pair pair) pair := by
  rw [matProd_eq]
  have a1 := (codeAlphabet D PK).read_mem (.assoc strand strand pair)
  have a2 := (codeAlphabet D PK).tensor_mem ((codeAlphabet D PK).one_mem strand)
    ((codeAlphabet D PK).adjoint_mem ((codeAlphabet D PK).read_mem (.assoc strand strand strand)))
  have a3 := (codeAlphabet D PK).tensor_mem ((codeAlphabet D PK).one_mem strand)
    ((codeAlphabet D PK).tensor_mem ((codeDuals D PK).ev_mem ()) ((codeAlphabet D PK).one_mem strand))
  have a4 := (codeAlphabet D PK).tensor_mem ((codeAlphabet D PK).one_mem strand)
    ((codeAlphabet D PK).read_mem (.unitL strand))
  have := (codeAlphabet D PK).comp_mem ((codeAlphabet D PK).comp_mem
    ((codeAlphabet D PK).comp_mem a1 a2) a3) a4
  simp only [Alphabet.read', ofEquiv_adj] at this
  simp only [Matrix.mul_assoc]
  exact this

/-- A sum against the matrix product on the pair. -/
theorem matProd_sum {κ : Type} (M : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) κ ℂ)
    (x y : Fin n) (k : κ) :
    ∑ q, (matProd : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ) (x, y) q * M q k =
      ∑ z, M ((x, z), (z, y)) k := by
  simp only [Fintype.sum_prod_type, matProd, ite_mul, one_mul, zero_mul, ite_and]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z, Finset.sum_eq_single y]
    · simp
    · intro w _ hw; simp [hw]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  · intro w _ hw; simp [Ne.symm hw]
  · simp

variable (C : CodeAtoms (Fin n))

/-- On the code, `m_C (U ⊗ U) = d^(-1/2) U Δ†`. -/
theorem matProd_codeIso :
    (matProd : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ) *
        (codeIso C ⊗ₖ codeIso C) =
      ((Real.sqrt C.d : ℂ))⁻¹ • (codeIso C * (copyMatrix C.A)ᴴ) := by
  have hd := sqrt_d_ne_zero C
  have hsq := sqrt_d_sq C
  ext ⟨x, y⟩ ⟨a, b⟩
  rw [Matrix.mul_apply, matProd_sum]
  have lhs : ∑ z, (codeIso C ⊗ₖ codeIso C) ((x, z), (z, y)) (a, b) =
      (C.P a * C.P b) x y / ((Real.sqrt C.d : ℂ) * (Real.sqrt C.d : ℂ)) := by
    simp only [kroneckerMap_apply, codeIso, Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    field_simp
  rw [lhs, C.atom_mul, hsq]
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, copyMatrix, codeIso,
    smul_eq_mul, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst h; simp only [and_self, ite_true]; field_simp
      rw [pow_two, hsq, mul_div_assoc, div_self C.d_ne_zero, mul_one]
    · simp [h, Ne.symm h]
  · intro c _ hc; simp [Ne.symm hc]
  · simp

end SymPlGH.Evaluation.Structural
