module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.StructureStatements
public import SymPlGH.Algebra.Super.Basic
public import SymPlGH.Algebra.Super.Split
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Commutator

/-!
# Ordered products of projective bases of supercommuting factors

See Section 15.

Let `X_1, …, X_m` be graded subalgebras of `M_n`, pairwise supercommuting, whose ordered products
span `M_n` with `∏ dim X_i = n²`. On every factor take a family of homogeneous unitaries
`u_i : D_i → X_i`, linearly independent, multiplying by the group law up to scalars, either
spanning `X_i` or trivial. Then the ordered products `U_g = u_1(g_1) ⋯ u_m(g_m)` are a
projective group basis (`isProjectiveBasis_prod`): unitary, homogeneous, multiplying by the
group law up to scalars (reorder by supercommutation, `prod_mul_prod`), and trace orthogonal. For
the last point, `Tr U_k ≠ 0` forces `U_k` to commute with every `U_h`; if `U_k` is even it then
commutes with every factor, hence is scalar, so `k = 0` by independence (`trace_prod_eq_zero`);
odd matrices have trace zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix

variable {r : Type} [Fintype r] [DecidableEq r]

/-! ## Reordering products -/

/-- If each `xᵢ` commutes with `y` up to a nonzero scalar, so does their ordered product. -/
theorem prod_mul_comm : ∀ (m : ℕ) (x : Fin m → Matrix r r ℂ) (y : Matrix r r ℂ),
    (∀ i, ∃ s : ℂ, s ≠ 0 ∧ x i * y = s • (y * x i)) →
    ∃ c : ℂ, c ≠ 0 ∧ (List.ofFn x).prod * y = c • (y * (List.ofFn x).prod)
  | 0, x, y, _ => ⟨1, one_ne_zero, by simp⟩
  | m + 1, x, y, h => by
    obtain ⟨c, c0, hc⟩ := prod_mul_comm m (fun i => x i.succ) y (fun i => h i.succ)
    obtain ⟨s, s0, hs⟩ := h 0
    refine ⟨s * c, mul_ne_zero s0 c0, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc, hc, Matrix.mul_smul, ← Matrix.mul_assoc,
      hs, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm c s]

/-- Ordered products of factorwise commuting-up-to-scalar families multiply to the ordered product
    of the products, up to a nonzero scalar. -/
theorem prod_mul_prod : ∀ (m : ℕ) (x y : Fin m → Matrix r r ℂ),
    (∀ i j, j < i → ∃ s : ℂ, s ≠ 0 ∧ x i * y j = s • (y j * x i)) →
    ∃ c : ℂ, c ≠ 0 ∧
      (List.ofFn x).prod * (List.ofFn y).prod = c • (List.ofFn fun i => x i * y i).prod
  | 0, x, y, _ => ⟨1, one_ne_zero, by simp⟩
  | m + 1, x, y, h => by
    obtain ⟨c₁, c₁0, hc₁⟩ := prod_mul_comm m (fun i => x i.succ) (y 0)
      (fun i => h i.succ 0 (Fin.succ_pos i))
    obtain ⟨c₂, c₂0, hc₂⟩ := prod_mul_prod m (fun i => x i.succ) (fun i => y i.succ)
      (fun i j hji => h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hji))
    refine ⟨c₁ * c₂, mul_ne_zero c₁0 c₂0, ?_⟩
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons]
    calc x 0 * (List.ofFn fun i => x i.succ).prod * (y 0 * (List.ofFn fun i => y i.succ).prod)
        = x 0 * ((List.ofFn fun i => x i.succ).prod * y 0) * (List.ofFn fun i => y i.succ).prod := by
          simp only [Matrix.mul_assoc]
      _ = c₁ • (x 0 * y 0 * ((List.ofFn fun i => x i.succ).prod *
            (List.ofFn fun i => y i.succ).prod)) := by
          rw [hc₁, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc₂, Matrix.mul_smul, smul_smul]

/-- Ordered products of unitaries are unitary. -/
theorem prod_unitary : ∀ (m : ℕ) (x : Fin m → Matrix r r ℂ), (∀ i, (x i)ᴴ * x i = 1) →
    ((List.ofFn x).prod)ᴴ * (List.ofFn x).prod = 1
  | 0, x, _ => by simp
  | m + 1, x, h => by
    rw [List.ofFn_succ, List.prod_cons]
    exact ShiftClock.unitary_mul (h 0) (prod_unitary m _ fun i => h i.succ)

/-- Scalars factor out of ordered products. -/
theorem prod_smul : ∀ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Matrix r r ℂ),
    (List.ofFn fun i => c i • x i).prod = (∏ i, c i) • (List.ofFn x).prod
  | 0, c, x => by simp
  | m + 1, c, x => by
    rw [List.ofFn_succ, List.prod_cons, prod_smul m, List.ofFn_succ, List.prod_cons,
      Fin.prod_univ_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Ordered products of homogeneous matrices are homogeneous of the summed degree. -/
theorem prod_isHom {par : r → ZMod 2} : ∀ (m : ℕ) (x : Fin m → Matrix r r ℂ) (p : Fin m → ZMod 2),
    (∀ i, Algebra.Super.IsHom par (p i) (x i)) →
    Algebra.Super.IsHom par (∑ i, p i) (List.ofFn x).prod
  | 0, x, p, _ => by simpa using Algebra.Super.isHom_one
  | m + 1, x, p, h => by
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact (h 0).mul (prod_isHom m _ _ fun i => h i.succ)

/-- Ordered products of elements of a subalgebra lie in it. -/
theorem prod_mem (A : Subalgebra ℂ (Matrix r r ℂ)) : ∀ (m : ℕ) (x : Fin m → Matrix r r ℂ),
    (∀ i, x i ∈ A) → (List.ofFn x).prod ∈ A
  | 0, x, _ => by simp
  | m + 1, x, h => by
    rw [List.ofFn_succ, List.prod_cons]
    exact A.mul_mem (h 0) (prod_mem A m _ fun i => h i.succ)

/-- An ordered product of identities is the identity. -/
theorem prod_eq_one : ∀ (m : ℕ) (f : Fin m → Matrix r r ℂ), (∀ j, f j = 1) → (List.ofFn f).prod = 1
  | 0, _, _ => by simp
  | m + 1, f, h => by
    rw [List.ofFn_succ, List.prod_cons, h 0, prod_eq_one m _ fun j => h j.succ, Matrix.one_mul]

/-- An ordered product with only one non-identity factor is that factor. -/
theorem prod_eq_single : ∀ (m : ℕ) (f : Fin m → Matrix r r ℂ) (i : Fin m),
    (∀ j, j ≠ i → f j = 1) → (List.ofFn f).prod = f i
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, f, i, h => by
    rw [List.ofFn_succ, List.prod_cons]
    induction i using Fin.cases with
    | zero =>
      rw [prod_eq_one m _ fun j => h j.succ (Fin.succ_ne_zero j), Matrix.mul_one]
    | succ i' =>
      rw [h 0 (Fin.succ_ne_zero i').symm, Matrix.one_mul,
        prod_eq_single m (fun j => f j.succ) i' fun j hj =>
          h j.succ (fun e => hj (Fin.succ_injective _ e))]

/-- Commuting a matrix past a product of matrices that each commute with it. -/
theorem prod_commute : ∀ (m : ℕ) (f : Fin m → Matrix r r ℂ) (y : Matrix r r ℂ),
    (∀ j, f j * y = y * f j) → (List.ofFn f).prod * y = y * (List.ofFn f).prod
  | 0, _, y, _ => by simp
  | m + 1, f, y, h => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc, prod_commute m _ y fun j => h j.succ,
      ← Matrix.mul_assoc, h 0, Matrix.mul_assoc]

/-- A product of homogeneous elements of the graded commutant lies in it. -/
theorem prod_mem_gC {par : r → ZMod 2} {A : Algebra.Super.GradedStarSub par} :
    ∀ (m : ℕ) (f : Fin m → Matrix r r ℂ),
    (∀ j, f j ∈ Algebra.Super.gradedCommutant par A.carrier) →
    (List.ofFn f).prod ∈ Algebra.Super.gradedCommutant par A.carrier
  | 0, _, _ => by simpa using Algebra.Super.gC_one
  | m + 1, f, h => by
    rw [List.ofFn_succ, List.prod_cons]
    exact Algebra.Super.gC_mul (h 0) (prod_mem_gC m _ fun j => h j.succ)

/-- Moving a homogeneous `x` through a product of homogeneous factors supercommuting with it. -/
theorem prod_supercomm {q : ZMod 2} {x : Matrix r r ℂ} :
    ∀ (m : ℕ) (f : Fin m → Matrix r r ℂ) (d : Fin m → ZMod 2),
    (∀ j, f j * x = Algebra.Super.sgn (d j * q) • (x * f j)) →
    (List.ofFn f).prod * x = Algebra.Super.sgn ((∑ j, d j) * q) • (x * (List.ofFn f).prod)
  | 0, _, _, _ => by simp [Algebra.Super.sgn_zero]
  | m + 1, f, d, h => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc, prod_supercomm m _ _ fun j => h j.succ,
      Matrix.mul_smul, ← Matrix.mul_assoc, h 0, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
      Fin.sum_univ_succ, add_mul, Algebra.Super.sgn_add]
    congr 1
    ring

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
