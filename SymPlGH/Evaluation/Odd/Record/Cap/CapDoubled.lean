module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefix
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue
public import SymPlGH.Evaluation.Odd.Record.RowsRoot
public import SymPlGH.Evaluation.Odd.Record.RootColumn
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent

@[expose] public section

attribute [local simp] Function.swap

/-!
# The squared norms of the cap order at the root as records of doubled diagrams

See Section 15. The value
at the unit of a closed expression is left multiplication by `γ = X(1)` (`termX_closed_eq_leftMul`); at top label
`1` it is central (`isCentral_closedVec`). With the scalar assertion of Lemma 15.17 at the root (`RootScalar`:
`γ h = ζ(γ) h` for the value `γ` of every closed expression) its record is `ζ(γ)` (`recordOf_eq_reading`), and
`Tr(L_γ L_h) = ζ(γ) Tr(L_h)` (`trace_closed_mul_rootMat`).

Hence, for the prefix `P` of the record expression before a cap (its spine on `χ`) and its adjoint expression
(`TermAdjoints`, `adjExpr`), the doubled diagram `D = P ; P†` at top label `1` gives

    Tr M_z = Tr(L_h) · Σ_w record(D)(1, ℓ_P, ℓ_P† w)                         (`trace_capMH_eq_doubled`),

the sum over the inner labels of the adjoint coupons, when `h` is self-adjoint (`R.star R.root = R.root`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **The central expectation fixes the centre** (`m m^*(1) = 1`). -/
theorem centralExpect_of_isCentral (z : R.Reg → L.K) (hz : R.IsCentral z) : R.centralExpect z = z := by
  have cz : ∀ t a, ∑ c, R.mul t (a, c) * z c = ∑ c, R.mul t (c, a) * z c := fun t a =>
    (congrFun₂ hz t a).symm
  have sp : ∀ t, ∑ a, ∑ b, R.copair (a, b) * R.mul t (a, b) = R.unit t := by
    intro t
    have h := congrFun (congrArg (· *ᵥ R.unit) laws.special) t
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    rw [← h]
    simp only [copair, Matrix.mulVec, dotProduct, Finset.sum_mul, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun q => (q.2.2, q.1, q.2.1), fun q => (q.2.1, q.2.2, q.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  funext k
  simp only [centralExpect, cz]
  change ∑ a, ∑ b, R.copair (a, b) * ∑ t, R.mul k (t, b) * ∑ c, R.mul t (c, a) * z c = z k
  calc ∑ a, ∑ b, R.copair (a, b) * ∑ t, R.mul k (t, b) * ∑ c, R.mul t (c, a) * z c
      = ∑ c, z c * ∑ t, R.mul k (c, t) * ∑ a, ∑ b, R.copair (a, b) * R.mul t (a, b) := by
        have h := laws.mul_assoc k
        calc ∑ a, ∑ b, R.copair (a, b) * ∑ t, R.mul k (t, b) * ∑ c, R.mul t (c, a) * z c
            = ∑ a, ∑ b, ∑ c, R.copair (a, b) * z c * ∑ t, R.mul k (t, b) * R.mul t (c, a) := by
              simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
              exact Fintype.sum_equiv ⟨fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1),
                fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
                (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
          _ = ∑ a, ∑ b, ∑ c, R.copair (a, b) * z c * ∑ t, R.mul k (c, t) * R.mul t (a, b) := by
              simp only [h]
          _ = _ := by
              simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
              exact Fintype.sum_equiv ⟨fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1),
                fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
                (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = z k := by
        simp only [sp]
        have mu : ∀ c, ∑ t, R.mul k (c, t) * R.unit t = if k = c then 1 else 0 := fun c => by
          rw [← laws.mul_unit k c]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        simp only [mu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable (R) in
/-- The value at the unit of a closed expression, as an element of `R`. -/
def closedVec (E : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount E) : R.Reg → L.K :=
  fun s => (R.termX laws E ℓ *ᵥ R.unitVec) (s, ())

/-- **The value at the unit of a closed expression is left multiplication by its value at `1`.** -/
theorem termX_closed_eq_leftMul (E : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount E)
    (i b : R.Reg) : R.termX laws E ℓ (i, ()) (b, ()) = R.leftMul (R.closedVec laws E ℓ) i b := by
  refine (R.closed_eq_leftMul laws (R.term_rightLin laws E ℓ) i b).trans ?_
  simp only [leftMul, closedVec, unitVec, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_unique]
  refine Finset.sum_congr rfl fun t _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  exact mul_comm (R.unit u) _

/-- **At top label `1` the value of a closed expression is central.** -/
theorem isCentral_closedVec (E : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount E)
    (htop : R.topLabel E ℓ = 1) : R.IsCentral (R.closedVec laws E ℓ) := by
  apply R.isCentral_of_ev
  intro y
  have hX := R.twisted_termX laws E ℓ (R.ev y)
  rw [htop, laws.slotAction_one, Matrix.one_mulVec] at hX
  have hM : R.termX laws E ℓ = Matrix.of fun p q => R.leftMul (R.closedVec laws E ℓ) p.1 q.1 := by
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    exact termX_closed_eq_leftMul laws E ℓ i b
  rw [hM] at hX
  have key : R.leftMul (R.prod (R.closedVec laws E ℓ) (R.ev y)) =
      R.leftMul (R.prod (R.ev y) (R.closedVec laws E ℓ)) := by
    rw [← leftMul_mul_leftMul laws, ← leftMul_mul_leftMul laws]
    ext i b
    have h := congrFun (congrFun hX (i, ())) (b, ())
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one] at h
    simp only [Matrix.mul_apply, Matrix.of_apply] at h ⊢
    exact h
  have h2 := congrArg (· *ᵥ R.unit) key
  simp only [leftMul_mulVec_unit laws] at h2
  exact h2.symm

/-- The term matrix of a closed expression is the left multiplication by its closed vector, read on
    the regular coordinates. -/
theorem termX_closed_eq (E : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount E) :
    R.termX laws E ℓ = Matrix.of fun p q => R.leftMul (R.closedVec laws E ℓ) p.1 q.1 := by
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  exact termX_closed_eq_leftMul laws E ℓ i b

/-- The squared norm is invariant under transport along an equality of words. -/
theorem normSqL_heq {w w' : List (Fin R.letters)} (hw : w = w') {v : R.Reg × WordIdx R.letterDim w → L.K}
    {v' : R.Reg × WordIdx R.letterDim w' → L.K} (h : HEq v v') : R.normSqL v = R.normSqL v' := by
  subst hw; cases h; rfl

/-- Matrix-vector products are invariant under transport along an equality of words. -/
theorem mulVec_heq {w w' : List (Fin R.letters)} {Y : Type} [Fintype Y] (hw : w = w')
    {A : Matrix (R.Reg × WordIdx R.letterDim w) Y L.K} {B : Matrix (R.Reg × WordIdx R.letterDim w') Y L.K}
    (h : HEq A B) (x : Y → L.K) : HEq (A *ᵥ x) (B *ᵥ x) := by
  subst hw; cases h; rfl

include laws in
/-- The root matrix is self-adjoint when the root is. -/
theorem adj_rootMat (hself : R.star R.root = R.root) : R.adj R.rootMat = R.rootMat := by
  have h := adj_leftMul' laws R.root
  rw [hself] at h
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  have := congrFun (congrFun h i) b
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply] at this ⊢
  exact this

include laws in
/-- The root matrix is idempotent. -/
theorem rootMat_mul_rootMat : R.rootMat * R.rootMat = R.rootMat := by
  have h : R.leftMul R.root * R.leftMul R.root = R.leftMul R.root := by
    rw [leftMul_mul_leftMul laws, laws.root_idem]
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  have := congrFun (congrFun h i) b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, rootMat, Matrix.of_apply] at this ⊢
  exact this

include laws in
/-- `Tr((X L_h)† (X L_h)) = Tr(X† X L_h)` for a self-adjoint projection `L_h`. -/
theorem trace_gram_rootMat (hself : R.star R.root = R.root) {V : Type} [Fintype V]
    (X : Matrix V (R.Reg × WordIdx R.letterDim []) L.K) :
    (R.adj (X * R.rootMat) * (X * R.rootMat)).trace = (R.adj X * X * R.rootMat).trace := by
  rw [R.adj_mul, adj_rootMat laws hself, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, rootMat_mul_rootMat laws, ← Matrix.mul_assoc]

variable {laws} (A : R.TermAdjoints laws)

/-- **The adjoint times the value is the value of the doubled diagram**, summed over the inner labels:
`X† X = Σ_w termX (P ; P†) (1, ℓ, ℓ† w)`. -/
theorem adj_mul_termX {w : List (Fin R.letters)} (P : Expr R.signature [] w) (hP : A.Good P)
    (ℓ : Expr.Labels R.Perms R.readerCount P) :
    R.adj (R.termX laws P ℓ) * R.termX laws P ℓ =
      ∑ x : adjInner A P hP, R.termX laws (Expr.comp P (adjExpr A P hP)) ((1 : R.Perms), ℓ, adjLabels A P hP ℓ x) := by
  rw [← termX_adjExpr A P hP ℓ, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [R.atUnit_term_comp laws, topLabel_adjExpr, inv_mul_cancel]
  simp

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
