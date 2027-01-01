module

public import SymPlGH.Evaluation.Odd.Fine.GradedMatrix

/-!
# The Gram identity of the grades of a corner of a graded host (Lemmas 15.16 and 15.17)

Lemma 15.17 (the restriction `μ_(g,h)` of `μ` to `C_g ⊗ C_h` is a coisometry onto `C_(g + h)`
with Gram `1` on `C_(g + h)`: the two factor products are coisometric (Lemma 15.16) and the middle interchange `τ`
is unitary and keeps the positions), Lemma 15.17 (one common unit component), and
Lemma 15.16 (the fine host is the sum of the class-pair corners).

A host with coordinates `H`, a product `m : H ⊗ H → H` and grades `Π_g` is read on a corner through an isometric chart
`χ : ι × ι → H` of the matrix units of `C = Matrix ι ι`. The corner grades are `Γ_g = χᴴ Π_g χ`, and the corner
product is `χᴴ m (χ ⊗ χ)`.

* `matUnitMul ι`: the product of `Matrix ι ι` in the coordinates `ι × ι`; `matUnitMul_mulVec_kvec2`: it carries
  `x ⊗ y` to `x y`.
* `corner_coisometry`: if the host products are coisometric up to a scalar, `m (Π_g ⊗ Π_h) mᴴ = c Π_(g+h)`, and the
  corner product has no part from outside the corner, `χᴴ m = χᴴ m (χχᴴ ⊗ χχᴴ)`, then the corner products are
  coisometric with the same scalar: `m_C (Γ_g ⊗ Γ_h) m_Cᴴ = c Γ_(g+h)`.
* `gramUnits_of_coisometry`: for graded laws `Q` read by the `Γ_g`, the coisometry of `m_C` on the grades `-b` and
  `b`, applied to the unit, is the Gram identity `∑_(i,j) (Q_b E_ij)ᴴ (Q_b E_ij) = c` of `GradedProjections`.
* `GradedLaws.ofFlat`: the graded laws of a family of Hilbert–Schmidt projections `Γ_g` resolving the identity.
* `cornerProjections`: the resulting `GradedProjections`; its matching-cut algebra has a Parseval frame of every
  grade with `∑ bᴴ b = |ι| / |G|` (`corner_gram`) and the scalars as the central elements of its vacuum
  (`corner_factor`): the grades span all matrices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Odd.Selection
open scoped BigOperators Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates of a matrix. -/
def cflat (x : Matrix ι ι ℂ) : ι × ι → ℂ := fun p => x p.1 p.2

/-- The matrix with given coordinates. -/
def cunflat (v : ι × ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => v (i, j)

/-- Unflattening a flattened matrix returns it. -/
@[simp] theorem cunflat_cflat (x : Matrix ι ι ℂ) : cunflat (cflat x) = x := by
  ext i j; rfl

/-- Flattening an unflattened vector returns it. -/
@[simp] theorem cflat_cunflat (v : ι × ι → ℂ) : cflat (cunflat v) = v := by
  funext p; rfl

/-- Flattening a matrix is injective. -/
theorem cflat_injective : Function.Injective (cflat (ι := ι)) := by
  intro x y h
  rw [← cunflat_cflat x, h, cunflat_cflat]

variable (ι) in
/-- **The product of `Matrix ι ι`** in the coordinates `ι × ι`: `x ⊗ y ↦ x y`. -/
def matUnitMul : Matrix (ι × ι) ((ι × ι) × (ι × ι)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ q.2.2 = p.2 then 1 else 0

/-- A pure tensor of `C ⊗ C` in coordinates. -/
def kvec2 (x y : Matrix ι ι ℂ) : (ι × ι) × (ι × ι) → ℂ := fun q => x q.1.1 q.1.2 * y q.2.1 q.2.2

/-- The matrix-unit multiplication sends the pair `(x, y)` to the flattened product. -/
theorem matUnitMul_mulVec_kvec2 (x y : Matrix ι ι ℂ) : matUnitMul ι *ᵥ kvec2 x y = cflat (x * y) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [mulVec, dotProduct, matUnitMul, kvec2, cflat, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- `M ⊗ₖ N` acts on the pair `(x, y)` factorwise. -/
theorem kronecker_mulVec_kvec2 (M N : Matrix (ι × ι) (ι × ι) ℂ) (x y : Matrix ι ι ℂ) :
    (M ⊗ₖ N) *ᵥ kvec2 x y = kvec2 (cunflat (M *ᵥ cflat x)) (cunflat (N *ᵥ cflat y)) := by
  funext q
  simp only [mulVec, dotProduct, kroneckerMap_apply, kvec2, cunflat, cflat, Matrix.of_apply]
  rw [Fintype.sum_prod_type' (fun a b => M q.1 a * N q.2 b * (x a.1 a.2 * y b.1 b.2)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The unit read through the adjoint of the product: `∑_(i,j) E_ij ⊗ E_ji`. -/
theorem matUnitMul_adjoint_one :
    (matUnitMul ι)ᴴ *ᵥ cflat (1 : Matrix ι ι ℂ) = ∑ i, ∑ j, kvec2 (single i j (1 : ℂ)) (single j i 1) := by
  funext q
  obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := q
  simp only [mulVec, dotProduct, conjTranspose_apply, matUnitMul, Matrix.of_apply, cflat, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.sum_apply, kvec2, single_apply]
  by_cases hbc : b = c <;> by_cases hae : a = e <;>
    simp [hbc, hae, ite_and, eq_comm, Finset.sum_ite_eq, Finset.sum_ite_eq', apply_ite (starRingEnd ℂ)]

/-! ### The coisometry of the corner product -/

section Coisometry

variable {H G : Type} [Fintype H] [DecidableEq H] [AddCommGroup G]

/-- **The corner products are coisometric** (Lemma 15.17): the host products are coisometric up to `c`, and the
corner part of a product of host vectors is that of the product of their corner parts. -/
theorem corner_coisometry (χ : Matrix H (ι × ι) ℂ) (m : Matrix H (H × H) ℂ) (Pg : G → Matrix H H ℂ) (c : ℂ)
    (compat : χᴴ * m = χᴴ * m * ((χ * χᴴ) ⊗ₖ (χ * χᴴ)))
    (coiso : ∀ g h, m * (Pg g ⊗ₖ Pg h) * mᴴ = c • Pg (g + h)) (g h : G) :
    (χᴴ * m * (χ ⊗ₖ χ)) * ((χᴴ * Pg g * χ) ⊗ₖ (χᴴ * Pg h * χ)) * (χᴴ * m * (χ ⊗ₖ χ))ᴴ =
      c • (χᴴ * Pg (g + h) * χ) := by
  set Z := χ * χᴴ with hZ
  have hZh : Zᴴ = Z := by rw [hZ, conjTranspose_mul, conjTranspose_conjTranspose]
  have compat' : (Z ⊗ₖ Z) * mᴴ * χ = mᴴ * χ := by
    have e := congrArg conjTranspose compat
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, hZh] at e
    rw [Matrix.mul_assoc, e.symm]
  have mid : (χ ⊗ₖ χ) * ((χᴴ * Pg g * χ) ⊗ₖ (χᴴ * Pg h * χ)) * (χ ⊗ₖ χ)ᴴ =
      (Z ⊗ₖ Z) * (Pg g ⊗ₖ Pg h) * (Z ⊗ₖ Z) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul]
    simp only [hZ, Matrix.mul_assoc]
  calc (χᴴ * m * (χ ⊗ₖ χ)) * ((χᴴ * Pg g * χ) ⊗ₖ (χᴴ * Pg h * χ)) * (χᴴ * m * (χ ⊗ₖ χ))ᴴ
      = χᴴ * m * ((χ ⊗ₖ χ) * ((χᴴ * Pg g * χ) ⊗ₖ (χᴴ * Pg h * χ)) * (χ ⊗ₖ χ)ᴴ) * mᴴ * χ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (χᴴ * m * (Z ⊗ₖ Z)) * (Pg g ⊗ₖ Pg h) * ((Z ⊗ₖ Z) * mᴴ * χ) := by
        rw [mid]; simp only [Matrix.mul_assoc]
    _ = χᴴ * (m * (Pg g ⊗ₖ Pg h) * mᴴ) * χ := by
        rw [← compat, compat']; simp only [Matrix.mul_assoc]
    _ = c • (χᴴ * Pg (g + h) * χ) := by
        rw [coiso, Matrix.mul_smul, Matrix.smul_mul]

end Coisometry

/-! ### The graded laws of a family of projections and the Gram identity -/

section Laws

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The operator on matrices of a matrix on the coordinates. -/
def flatOp (Γ : Matrix (ι × ι) (ι × ι) ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun x := cunflat (Γ *ᵥ cflat x)
  map_add' x y := by
    have e : cflat (x + y) = cflat x + cflat y := rfl
    ext i j
    simp only [cunflat, e, Matrix.mulVec_add, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  map_smul' t x := by
    have e : cflat (t • x) = t • cflat x := rfl
    ext i j
    simp only [cunflat, e, Matrix.mulVec_smul, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
      RingHom.id_apply]

/-- The flattening of `flatOp Γ x` is `Γ` applied to the flattening of `x`. -/
theorem cflat_flatOp (Γ : Matrix (ι × ι) (ι × ι) ℂ) (x : Matrix ι ι ℂ) :
    cflat (flatOp Γ x) = Γ *ᵥ cflat x := cflat_cunflat _

/-- The trace inner product of matrices is the inner product of their flattenings. -/
theorem trace_conjTranspose_mul_eq (x y : Matrix ι ι ℂ) :
    (xᴴ * y).trace = star (cflat x) ⬝ᵥ cflat y := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, dotProduct, cflat, Pi.star_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- **The graded laws of Hilbert–Schmidt projections** `Γ_g` on the coordinates, mutually orthogonal and resolving
the identity, whose operators multiply grades `a`, `b` into grade `a + b` and keep the unit in grade `0`. -/
def GradedLaws.ofFlat (Γ : G → Matrix (ι × ι) (ι × ι) ℂ) (herm : ∀ g, (Γ g)ᴴ = Γ g)
    (comp : ∀ g h, Γ g * Γ h = if g = h then Γ g else 0) (sum : ∑ g, Γ g = 1)
    (mul : ∀ a b x y, flatOp (Γ (a + b)) (flatOp (Γ a) x * flatOp (Γ b) y) = flatOp (Γ a) x * flatOp (Γ b) y)
    (one : flatOp (Γ 0) 1 = 1) : GradedLaws ι G where
  Q g := flatOp (Γ g)
  comp g h x := by
    apply cflat_injective
    rw [cflat_flatOp, cflat_flatOp, Matrix.mulVec_mulVec, comp]
    split_ifs
    · rw [cflat_flatOp]
    · rw [Matrix.zero_mulVec]; rfl
  sum x := by
    apply cflat_injective
    have e : cflat (∑ g, flatOp (Γ g) x) = ∑ g, cflat (flatOp (Γ g) x) := by
      funext p; simp [cflat, Matrix.sum_apply]
    rw [e]
    simp only [cflat_flatOp]
    rw [← Matrix.sum_mulVec, sum, Matrix.one_mulVec]
  selfAdjoint g x y := by
    rw [trace_conjTranspose_mul_eq, trace_conjTranspose_mul_eq, cflat_flatOp, cflat_flatOp,
      Matrix.star_mulVec, herm, Matrix.dotProduct_mulVec]
  mul := mul
  one := one

/-- **The Gram identity from the coisometry of the corner product** (Lemma 15.17): if `m_C (Γ_(-b) ⊗ Γ_b) m_Cᴴ` is
`c Γ_0` for the operators `Γ_g` of graded laws, then `∑_(i,j) (Q_b E_ij)ᴴ (Q_b E_ij) = c`. -/
theorem gramUnits_of_coisometry (P : GradedLaws ι G) (Γ : G → Matrix (ι × ι) (ι × ι) ℂ)
    (hQ : ∀ g x, P.Q g x = flatOp (Γ g) x) (c : ℂ)
    (coiso : ∀ b, matUnitMul ι * (Γ (-b) ⊗ₖ Γ b) * (matUnitMul ι)ᴴ = c • Γ 0) (b : G) :
    ∑ i, ∑ j, (P.Q b (single i j 1))ᴴ * P.Q b (single i j 1) = c • (1 : Matrix ι ι ℂ) := by
  have h1 : Γ 0 *ᵥ cflat (1 : Matrix ι ι ℂ) = cflat 1 := by
    rw [← cflat_flatOp, ← hQ, P.one]
  have lhs : (matUnitMul ι * (Γ (-b) ⊗ₖ Γ b) * (matUnitMul ι)ᴴ) *ᵥ cflat (1 : Matrix ι ι ℂ) =
      cflat (c • (1 : Matrix ι ι ℂ)) := by
    rw [coiso, Matrix.smul_mulVec, h1]
    rfl
  have rhs : (matUnitMul ι * (Γ (-b) ⊗ₖ Γ b) * (matUnitMul ι)ᴴ) *ᵥ cflat (1 : Matrix ι ι ℂ) =
      cflat (∑ i, ∑ j, P.Q (-b) (single i j 1) * P.Q b (single j i 1)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matUnitMul_adjoint_one]
    simp only [Matrix.mulVec_sum, kronecker_mulVec_kvec2, matUnitMul_mulVec_kvec2]
    funext p
    simp only [Finset.sum_apply, cflat, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hQ, hQ]
    rfl
  have e := cflat_injective (lhs.symm.trans rhs)
  have conj : ∀ i j, P.Q (-b) (single i j (1 : ℂ)) = (P.Q b (single j i 1))ᴴ := by
    intro i j
    rw [← P.Q_conjTranspose, conjTranspose_single_one]
  simp only [conj] at e
  exact (e.trans Finset.sum_comm).symm

end Laws

/-! ### The matching-cut algebra of a corner -/

section Corner

variable {H G : Type} [Fintype H] [DecidableEq H] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **The grades of a corner of a graded host** (Lemma 15.17): graded laws read by the corner grades `χᴴ Π_g χ` of a
host whose products are coisometric up to `c`, the corner product being `χᴴ m (χ ⊗ χ)` with no part from outside
the corner. -/
def cornerProjections (P : GradedLaws ι G) (χ : Matrix H (ι × ι) ℂ) (m : Matrix H (H × H) ℂ)
    (Pg : G → Matrix H H ℂ) (c : ℂ) (hQ : ∀ g x, P.Q g x = flatOp (χᴴ * Pg g * χ) x)
    (read : χᴴ * m * (χ ⊗ₖ χ) = matUnitMul ι)
    (compat : χᴴ * m = χᴴ * m * ((χ * χᴴ) ⊗ₖ (χ * χᴴ)))
    (coiso : ∀ g h, m * (Pg g ⊗ₖ Pg h) * mᴴ = c • Pg (g + h)) : GradedProjections ι G where
  toGradedLaws := P
  gramConst := c
  gramUnits := gramUnits_of_coisometry P (fun g => χᴴ * Pg g * χ) hQ c fun b => by
    have h := corner_coisometry χ m Pg c compat coiso (-b) b
    rwa [read, neg_add_cancel] at h

variable (P : GradedLaws ι G) (χ : Matrix H (ι × ι) ℂ) (m : Matrix H (H × H) ℂ) (Pg : G → Matrix H H ℂ) (c : ℂ)
  (hQ : ∀ g x, P.Q g x = flatOp (χᴴ * Pg g * χ) x) (read : χᴴ * m * (χ ⊗ₖ χ) = matUnitMul ι)
  (compat : χᴴ * m = χᴴ * m * ((χ * χᴴ) ⊗ₖ (χ * χᴴ)))
  (coiso : ∀ g h, m * (Pg g ⊗ₖ Pg h) * mᴴ = c • Pg (g + h))

/-- **The vacuum of the corner has the scalars as its central elements** (Lemma 15.17): the grades span all matrices,
so an element commuting with all of them is a scalar. -/
theorem corner_factor (P : GradedLaws ι G) (z : Matrix ι ι ℂ) (hz : z ∈ LinearMap.range (P.Q 0))
    (comm : ∀ x ∈ ⨆ g, LinearMap.range (P.Q g), z * x = x * z) : ∃ t : ℂ, z = t • (1 : Matrix ι ι ℂ) :=
  MatchingCutAlgebra.factor_of_full _ (fun x => by
      rw [← P.sum x]
      exact Submodule.sum_mem _ fun g _ =>
        (le_iSup (fun g => LinearMap.range (P.Q g)) g) (LinearMap.mem_range_self _ _))
    z ((le_iSup (fun g => LinearMap.range (P.Q g)) 0) hz) comm

end Corner

end SymPlGH.Evaluation.Odd.Fine
