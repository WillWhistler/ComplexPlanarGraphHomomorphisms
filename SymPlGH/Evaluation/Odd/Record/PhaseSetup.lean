module

public import SymPlGH.Evaluation.Odd.Record.RootCoefficient

/-!
# The two densities of a shaped record and their product

Lemma 15.24 (statement: `P := u u^*`, `Q := v v^*`, `c := u^* v`,
`M := u v^*`, and `P Q = c M`, the product on the right being the left action of the central element
`c` of `e R`), Lemma 13.19 (the reference is a special dagger Frobenius algebra).

* `adj_mul`/`adj_comul`: `m^{**} = m`.
* `adj_leftMul`: `L_x^* = L_{x^*}` with `x^* = L_x^*(1)` (`RecordDatum.star`): the adjoint of a left
  multiplication is right-linear by the adjoint of the Frobenius law, hence a left multiplication.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The adjoint is an involution. -/
theorem adj_adj (laws : R.Laws) {m n : Type} (M : Matrix m n L.K) : R.adj (R.adj M) = M := by
  ext i j
  simp [adj, R.conj_conj laws]

/-- The adjoint of a Kronecker product. -/
theorem adj_kronecker {m n p q : Type} (A : Matrix m n L.K) (B : Matrix p q L.K) :
    R.adj (A ⊗ₖ B) = R.adj A ⊗ₖ R.adj B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [adj, Matrix.kroneckerMap_apply]

/-- The adjoint of the identity. -/
theorem adj_one {m : Type} [DecidableEq m] : R.adj (1 : Matrix m m L.K) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [adj]
  · simp [adj, h]

/-- **The adjoint of a left multiplication is right-linear**: `L_x^* m = m (L_x^* ⊗ I)`. -/
theorem adj_leftMul_mul (laws : R.Laws) (x : R.Reg → L.K) :
    R.adj (leftMulR (R.regAlgebra laws) x) * R.mul =
      R.mul * (R.adj (leftMulR (R.regAlgebra laws) x) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) := by
  have h := congrArg R.adj (R.comul_leftMul laws x)
  rw [R.adj_mul, R.adj_mul, leftE, R.adj_kronecker, R.adj_one] at h
  have hc : R.adj R.comul = R.mul := R.adj_adj laws R.mul
  rw [hc] at h
  exact h

/-- **`L_x^* = L_{x^*}`**: the adjoint of a left multiplication is the left multiplication by
`x^* = L_x^*(1)`. -/
theorem adj_leftMul (laws : R.Laws) (x : R.Reg → L.K) :
    R.adj (leftMulR (R.regAlgebra laws) x) = leftMulR (R.regAlgebra laws) (R.star x) := by
  set T := R.adj (leftMulR (R.regAlgebra laws) x)
  have hT := R.adj_leftMul_mul laws x
  ext i b
  -- `T b = T (1 · b) = (T 1) · b`
  have h1 : ∀ a c, ∑ t, T i t * R.mul t (a, c) = ∑ a', R.mul i (a', c) * T a' a := by
    intro a c
    have h := congrFun (congrFun hT i) (a, c)
    rw [Matrix.mul_apply, mul_kron_one_apply'] at h
    exact h
  have hstar : ∀ a', R.star x a' = ∑ u, T a' u * R.unit u := by
    intro a'
    simp only [star, T, adj, Matrix.map_apply, Matrix.transpose_apply]
    rfl
  calc T i b = ∑ u, R.unit u * ∑ t, T i t * R.mul t (u, b) := by
        rw [sum_mul_sum_swap']
        calc T i b = ∑ t, T i t * ∑ u, R.unit u * R.mul t (u, b) := by
              simp only [laws.unit_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
                Finset.mem_univ, ite_true]
          _ = _ := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u, R.unit u * ∑ a', R.mul i (a', b) * T a' u := by simp only [h1]
    _ = ∑ a', R.mul i (a', b) * R.star x a' := by
        rw [sum_mul_sum_swap']
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [hstar a', Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = leftMulR (R.regAlgebra laws) (R.star x) i b := rfl

/-- **The adjoint of a central element's left multiplication is a right multiplication**:
for central `γ`, `γ^*` is central. -/
theorem star_central (laws : R.Laws) {γ : R.Reg → L.K} (hγ : R.IsCentral γ) : R.IsCentral (R.star γ) := by
  -- `L_{γ^*} = (R_γ)^*` commutes with every left multiplication
  have hR : R.adj (rightMulR (R.regAlgebra laws) γ) * R.mul =
      R.mul * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.adj (rightMulR (R.regAlgebra laws) γ)) := by
    have h := congrArg R.adj (R.comul_rightMul laws γ)
    rw [R.adj_mul, R.adj_mul, R.adj_kronecker, R.adj_one] at h
    have hc : R.adj R.comul = R.mul := R.adj_adj laws R.mul
    rw [hc] at h
    exact h
  have hLR : leftMulR (R.regAlgebra laws) (R.star γ) = R.adj (rightMulR (R.regAlgebra laws) γ) := by
    rw [← R.adj_leftMul laws]
    exact congrArg R.adj hγ
  set T := R.adj (rightMulR (R.regAlgebra laws) γ)
  have hunitL : ∀ y : R.Reg → L.K, leftMulR (R.regAlgebra laws) y *ᵥ R.unit = y := by
    intro y; funext i
    simp only [Matrix.mulVec, dotProduct, leftMulR, regAlgebra, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ a, ∑ b, R.mul i (a, b) * y a * R.unit b
          = ∑ a, (∑ b, R.unit b * R.mul i (a, b)) * y a := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = y i := by
            simp only [laws.mul_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ite_true]
  have hTu : T *ᵥ R.unit = R.star γ := by rw [← hLR, hunitL]
  unfold IsCentral
  ext i a
  have key : T i a = ∑ c', R.mul i (a, c') * R.star γ c' := by
    have h : ∀ c, ∑ t, T i t * R.mul t (a, c) = ∑ c', R.mul i (a, c') * T c' c := by
      intro c
      have h := congrFun (congrFun hR i) (a, c)
      rw [Matrix.mul_apply, mul_one_kron_apply] at h
      exact h
    have hsum : ∑ c, R.unit c * ∑ t, T i t * R.mul t (a, c) =
        ∑ c, R.unit c * ∑ c', R.mul i (a, c') * T c' c :=
      Finset.sum_congr rfl fun c _ => by rw [h c]
    rw [sum_mul_sum_swap', sum_mul_sum_swap'] at hsum
    calc T i a = ∑ t, T i t * ∑ c, R.unit c * R.mul t (a, c) := by
          simp only [laws.mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
      _ = ∑ t, ∑ c, R.unit c * (T i t * R.mul t (a, c)) := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ c', ∑ c, R.unit c * (R.mul i (a, c') * T c' c) := hsum
      _ = ∑ c', R.mul i (a, c') * R.star γ c' := by
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [← hTu]
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  have hl : R.leftMul (R.star γ) i a = T i a := by
    rw [← R.leftMulR_eq laws, hLR]
  rw [hl, key]
  rfl

section Shaped

variable (laws : R.Laws) {w : List (Fin R.letters)} (t : Expr R.signature [] w)
  (c : Expr R.signature w []) (ℓt : Expr.Labels R.Perms R.readerCount t)
  (ℓc : Expr.Labels R.Perms R.readerCount c)

/-- The unit value `u = U_0` of the tree state. -/
abbrev treeVec : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K :=
  atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
    R.signatureMat R.resolution R.readerCount R.wordReader t ℓt)

/-- The unit value `v^* = C_0` of the cap system. -/
abbrev capCovec : Matrix (R.Reg × Unit) (R.Reg × WordIdx R.letterDim w) L.K :=
  atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
    R.signatureMat R.resolution R.readerCount R.wordReader c ℓc)

/-- **(Section 15), `P Q = c M`**: for `g' g = 1`, `(u u^*)(v v^*) = r(γ^*) (u v^*)`, the right action of
the central element `γ^* = (v^* u)^*` on the composite `u v^*`. -/
theorem densities_mul (hg : R.topLabel c ℓc * R.topLabel t ℓt = 1) :
    R.treeVec laws t ℓt * R.adj (R.treeVec laws t ℓt) *
        (R.adj (R.capCovec laws c ℓc) * R.capCovec laws c ℓc) =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w)
          (R.star (R.shapedCoeff laws t c ℓt ℓc)) *
        (R.treeVec laws t ℓt * R.capCovec laws c ℓc) := by
  set γ := R.shapedCoeff laws t c ℓt ℓc
  have hcent : R.IsCentral γ := by
    have hL := R.leftMul_eq_of_twisted laws _ _ (R.shapedCoeff_twisted laws t c ℓt ℓc)
    rw [hg, laws.slotAction_one, Matrix.mul_one] at hL
    exact hL
  have hstar := R.star_central laws hcent
  -- `(C_0 U_0)^* = r_∅(γ^*)`
  have hX : R.adj (R.capCovec laws c ℓc * R.treeVec laws t ℓt) =
      passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (R.star γ) := by
    ext ⟨i, u⟩ ⟨b, u'⟩
    rw [R.passRightAct_trivial laws]
    have h1 : R.adj (R.capCovec laws c ℓc * R.treeVec laws t ℓt) (i, u) (b, u') =
        R.adj (leftMulR (R.regAlgebra laws) γ) i b := by
      cases u; cases u'
      simp only [adj, Matrix.map_apply, Matrix.transpose_apply]
      congr 1
      exact R.shapedX_apply laws t c ℓt ℓc b i
    rw [h1, R.adj_leftMul laws]
    exact congrFun (congrFun hstar i) b
  calc R.treeVec laws t ℓt * R.adj (R.treeVec laws t ℓt) *
          (R.adj (R.capCovec laws c ℓc) * R.capCovec laws c ℓc)
        = R.treeVec laws t ℓt * R.adj (R.capCovec laws c ℓc * R.treeVec laws t ℓt) *
            R.capCovec laws c ℓc := by
          rw [R.adj_mul]; simp only [Matrix.mul_assoc]
    _ = passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) (R.star γ) *
          (R.treeVec laws t ℓt * R.capCovec laws c ℓc) := by
          have hU : R.treeVec laws t ℓt *
              passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (R.star γ) =
              passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) (R.star γ) *
                R.treeVec laws t ℓt := (R.term_rightLin laws t ℓt) (R.star γ)
          rw [hX, hU]
          simp only [Matrix.mul_assoc]

end Shaped

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
