module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The comparison of the coordinates of a current with the inverse coordinates of another

Section 14 (the inverse current `M^v = M^*`, the bank closed under
`M ↦ M^v`, and the genuine mate of the passages of `M` is the passage of `M^v`).

The orthonormal matrix coordinates `X_c` of a current, conjugated and transposed, are orthonormal coordinates `τX_c`
of the inverse current. When the coordinates `Y_a` of a second current with as many coordinates span a space
containing the `τX_c`, the comparison `U = Y^* τX` is unitary and `conj Y_a(u, v) = Σ_c U_(a c) X_c(v, u)`. Then the
own blocks `s conj(Y_a(w, z)) Y_b(w, z)` are the mates of the own blocks of the `X_c` changed by `U`, every restricted
cable `Z ↦ Σ_l B_l Z B'_l` on the `Y_a` is the mate of the restricted cable on the `X_c` changed by `U` (the trace
pairing is cyclic), and on charts `X = J_M B_M^*`, `Y = J_N B_N^*` the comparison is `B_N J_N^* τJ_M B_M^T` and carries
the conjugate of the root column of `B_M` to the root column of `B_N` when the root columns of `J_N` and `τJ_M` agree.

* `swapConj`, `swapConj_isometry`: the conjugate transposed coordinates.
* `dualComparison`, `dualComparison_iso`, `dualComparison_coiso`, `star_coord_eq_dualComparison`.
* `ownBlock_dualComparison`, `cableBlock_dualComparison`: the passages changed by the comparison.
* `swapConj_mul_conjTranspose`, `dualComparison_charts`, `dualComparison_range_of_charts`,
  `dualComparison_root_of_charts`: the comparison on charts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped BigOperators Matrix

variable {I S A : Type}

/-- **The conjugate transposed coordinates** (Section 14): `(τ X)((u, v), a) = conj X((v, u), a)`. -/
def swapConj {Z : Type} (Xm : Matrix (I × I) Z ℂ) : Matrix (I × I) Z ℂ :=
  Matrix.of fun p a => star (Xm p.swap a)

/-- The conjugate transposed coordinates of orthonormal coordinates are orthonormal. -/
theorem swapConj_isometry [Fintype I] {Z : Type} [Fintype Z] [DecidableEq Z] (Xm : Matrix (I × I) Z ℂ)
    (iso : Xmᴴ * Xm = 1) : (swapConj Xm)ᴴ * swapConj Xm = 1 := by
  ext a b
  have h := congrFun (congrFun iso a) b
  rw [Matrix.mul_apply] at h ⊢
  have e : ∑ p : I × I, (swapConj Xm)ᴴ a p * swapConj Xm p b = star (∑ p : I × I, Xmᴴ a p * Xm p b) := by
    rw [star_sum]
    exact Fintype.sum_equiv (Equiv.prodComm I I) _ _ fun p => by
      simp only [swapConj, Matrix.conjTranspose_apply, Matrix.of_apply, star_star, star_mul',
        Equiv.prodComm_apply]
  rw [e, h, Matrix.one_apply]
  split_ifs <;> simp

/-- **The comparison of the coordinates `Y` with the inverse coordinates of `X`** (Section 14): `U = Y^* τX`. -/
def dualComparison [Fintype I] (Ym Xm : Matrix (I × I) S ℂ) : Matrix S S ℂ := Ymᴴ * swapConj Xm

/-- When the coordinates `Y` span a space containing the inverse coordinates of `X`, the comparison is an
isometry. -/
theorem dualComparison_iso [Fintype I] [Fintype S] [DecidableEq S] (Ym Xm : Matrix (I × I) S ℂ)
    (isoX : Xmᴴ * Xm = 1) (range : Ym * Ymᴴ * swapConj Xm = swapConj Xm) :
    (dualComparison Ym Xm)ᴴ * dualComparison Ym Xm = 1 := by
  unfold dualComparison
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (swapConj Xm)ᴴ * Ym * (Ymᴴ * swapConj Xm) = (swapConj Xm)ᴴ * (Ym * Ymᴴ * swapConj Xm) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [range, swapConj_isometry Xm isoX]

/-- The comparison is square, hence unitary. -/
theorem dualComparison_coiso [Fintype I] [Fintype S] [DecidableEq S] (Ym Xm : Matrix (I × I) S ℂ)
    (isoX : Xmᴴ * Xm = 1) (range : Ym * Ymᴴ * swapConj Xm = swapConj Xm) :
    dualComparison Ym Xm * (dualComparison Ym Xm)ᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl S)).mp (dualComparison_iso Ym Xm isoX range)

/-- The unitary comparison recovers the coordinates `Y` from the inverse coordinates of `X`. -/
theorem swapConj_mul_dualComparison [Fintype I] [Fintype S] [DecidableEq S] (Ym Xm : Matrix (I × I) S ℂ)
    (isoX : Xmᴴ * Xm = 1) (range : Ym * Ymᴴ * swapConj Xm = swapConj Xm) :
    swapConj Xm * (dualComparison Ym Xm)ᴴ = Ym := by
  have h : swapConj Xm = Ym * dualComparison Ym Xm := by
    rw [dualComparison, ← Matrix.mul_assoc, range]
  calc swapConj Xm * (dualComparison Ym Xm)ᴴ = Ym * (dualComparison Ym Xm * (dualComparison Ym Xm)ᴴ) := by
        conv_lhs => rw [h]
        rw [Matrix.mul_assoc]
    _ = Ym := by rw [dualComparison_coiso Ym Xm isoX range, Matrix.mul_one]

/-- **The coordinates of the second current through the comparison** (Section 14):
`conj Y_a(u, v) = Σ_c U_(a c) X_c(v, u)`. -/
theorem star_coord_eq_dualComparison [Fintype I] [Fintype S] [DecidableEq S] (Ym Xm : Matrix (I × I) S ℂ)
    (isoX : Xmᴴ * Xm = 1) (range : Ym * Ymᴴ * swapConj Xm = swapConj Xm) (a : S) (u v : I) :
    star (Ym (u, v) a) = ∑ c, dualComparison Ym Xm a c * Xm (v, u) c := by
  have h := congrFun (congrFun (swapConj_mul_dualComparison Ym Xm isoX range) (u, v)) a
  rw [← h, Matrix.mul_apply, star_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [swapConj, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul', star_star, Prod.swap_prod_mk]
  ring

/-- **The own blocks of the inverse current** (Section 14): if `conj Y_a(u, v) = Σ_c U_(a c) X_c(v, u)`, the
own block `s conj(Y_a(w, z)) Y_b(w, z)` is the change by `U` of the mate block `s conj(X_d(z, w)) X_c(z, w)`. -/
theorem ownBlock_dualComparison [Fintype S] (U : Matrix S S ℂ) (Ym Xm : Matrix (I × I) S ℂ)
    (rel : ∀ a u v, star (Ym (u, v) a) = ∑ c, U a c * Xm (v, u) c) (s : ℂ) (a b : S) (w z : I) :
    s * star (Ym (w, z) a) * Ym (w, z) b =
      ∑ c, ∑ d, U a c * (s * star (Xm (z, w) d) * Xm (z, w) c) * star (U b d) := by
  have hb : Ym (w, z) b = ∑ d, star (U b d) * star (Xm (z, w) d) := by
    rw [← star_star (Ym (w, z) b), rel b w z, star_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [star_mul']
  rw [rel a w z, hb, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- **The restricted cable on the inverse current** (Section 14): if `conj Y_a(u, v) = Σ_c U_(a c) X_c(v, u)`,
the block of the cable `Z ↦ Σ_l B_l Z B'_l` restricted to the `Y_a` is the change by `U` of the block of the cable
`Z ↦ Σ_l B'_l Z B_l` restricted to the `X_c`, transposed: the mate. -/
theorem cableBlock_dualComparison [Fintype I] [Fintype S] (U : Matrix S S ℂ) (Ym Xm : Matrix (I × I) S ℂ)
    (rel : ∀ a u v, star (Ym (u, v) a) = ∑ c, U a c * Xm (v, u) c) (Bi Bj : I → I → I → ℂ) (a b : S) :
    ∑ u, ∑ v, star (Ym (u, v) a) * ∑ l, ∑ u', ∑ v', Bi l u u' * Ym (u', v') b * Bj l v' v =
      ∑ c, ∑ d, U a c *
        (∑ u, ∑ v, star (Xm (u, v) d) * ∑ l, ∑ u', ∑ v', Bj l u u' * Xm (u', v') c * Bi l v' v) *
          star (U b d) := by
  have hb : ∀ u' v', Ym (u', v') b = ∑ d, star (U b d) * star (Xm (v', u') d) := by
    intro u' v'
    rw [← star_star (Ym (u', v') b), rel b u' v', star_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [star_mul']
  -- the two sides as sums over `(u, v, l, u', v')`
  have left : (∑ u, ∑ v, star (Ym (u, v) a) * ∑ l, ∑ u', ∑ v', Bi l u u' * Ym (u', v') b * Bj l v' v) =
      ∑ t : I × I × I × I × I, star (Ym (t.1, t.2.1) a) *
        (Bi t.2.2.1 t.1 t.2.2.2.1 * Ym (t.2.2.2.1, t.2.2.2.2) b * Bj t.2.2.1 t.2.2.2.2 t.2.1) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
  have right : ∀ c d, (∑ u, ∑ v, star (Xm (u, v) d) * ∑ l, ∑ u', ∑ v', Bj l u u' * Xm (u', v') c * Bi l v' v) =
      ∑ t : I × I × I × I × I, star (Xm (t.1, t.2.1) d) *
        (Bj t.2.2.1 t.1 t.2.2.2.1 * Xm (t.2.2.2.1, t.2.2.2.2) c * Bi t.2.2.1 t.2.2.2.2 t.2.1) := by
    intro c d
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
  -- each term of the left side through the comparison
  have term : ∀ t : I × I × I × I × I, star (Ym (t.1, t.2.1) a) *
      (Bi t.2.2.1 t.1 t.2.2.2.1 * Ym (t.2.2.2.1, t.2.2.2.2) b * Bj t.2.2.1 t.2.2.2.2 t.2.1) =
      ∑ c, ∑ d, U a c * star (U b d) * (Xm (t.2.1, t.1) c * Bi t.2.2.1 t.1 t.2.2.2.1 *
        star (Xm (t.2.2.2.2, t.2.2.2.1) d) * Bj t.2.2.1 t.2.2.2.2 t.2.1) := by
    intro t
    rw [rel a, hb, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  -- the reversal `(u, v, l, u', v') ↦ (v', u', l, v, u)` matches the two inner sums
  have reverse : ∀ c d, (∑ t : I × I × I × I × I, Xm (t.2.1, t.1) c * Bi t.2.2.1 t.1 t.2.2.2.1 *
      star (Xm (t.2.2.2.2, t.2.2.2.1) d) * Bj t.2.2.1 t.2.2.2.2 t.2.1) =
      ∑ t : I × I × I × I × I, star (Xm (t.1, t.2.1) d) *
        (Bj t.2.2.1 t.1 t.2.2.2.1 * Xm (t.2.2.2.1, t.2.2.2.2) c * Bi t.2.2.1 t.2.2.2.2 t.2.1) := by
    intro c d
    refine Fintype.sum_equiv
      { toFun := fun t => (t.2.2.2.2, t.2.2.2.1, t.2.2.1, t.2.1, t.1)
        invFun := fun t => (t.2.2.2.2, t.2.2.2.1, t.2.2.1, t.2.1, t.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk]
    ring
  rw [left, Finset.sum_congr rfl fun t _ => term t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum, reverse c d, ← right c d]
  ring

/-- The conjugate transposed coordinates of the coordinates `J B^*` of a chart `J`. -/
theorem swapConj_mul_conjTranspose [Fintype A] (J : Matrix (I × I) A ℂ) (B : Matrix S A ℂ) :
    swapConj (J * Bᴴ) = swapConj J * Bᵀ := by
  ext p a
  simp only [swapConj, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    star_sum, star_mul', star_star]

/-- **The comparison on charts** (Section 14): for `X = J_M B_M^*` and `Y = J_N B_N^*`, `U = B_N J_N^* τJ_M B_M^T`. -/
theorem dualComparison_charts [Fintype I] [Fintype A] (JM JN : Matrix (I × I) A ℂ) (BM BN : Matrix S A ℂ) :
    dualComparison (JN * BNᴴ) (JM * BMᴴ) = BN * JNᴴ * swapConj JM * BMᵀ := by
  rw [dualComparison, swapConj_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- The range condition on charts: if the chart `J_N` contains the inverse chart of `J_M` and `B_N` is an isometry,
the coordinates `J_N B_N^*` contain the inverse coordinates of `J_M B_M^*`. -/
theorem dualComparison_range_of_charts [Fintype I] [Fintype S] [Fintype A] [DecidableEq A]
    (JM JN : Matrix (I × I) A ℂ) (BM BN : Matrix S A ℂ)
    (isoBN : BNᴴ * BN = 1) (range : JN * JNᴴ * swapConj JM = swapConj JM) :
    JN * BNᴴ * (JN * BNᴴ)ᴴ * swapConj (JM * BMᴴ) = swapConj (JM * BMᴴ) := by
  rw [swapConj_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc JN * BNᴴ * (BN * JNᴴ) * (swapConj JM * BMᵀ) = JN * (BNᴴ * BN) * JNᴴ * swapConj JM * BMᵀ := by
        simp only [Matrix.mul_assoc]
    _ = swapConj JM * BMᵀ := by rw [isoBN, Matrix.mul_one, range]

/-- **The comparison carries the conjugate vacuum to the vacuum** (Section 14): when the root columns of `J_N` and of
the inverse chart of `J_M` agree, `Σ_b U_(a b) conj B_M(b, root) = B_N(a, root)`. -/
theorem dualComparison_root_of_charts [Fintype I] [Fintype S] [Fintype A] [DecidableEq A]
    (JM JN : Matrix (I × I) A ℂ) (BM BN : Matrix S A ℂ) (root : A)
    (isoJN : JNᴴ * JN = 1) (isoBM : BMᴴ * BM = 1) (column : ∀ p, JN p root = swapConj JM p root) (a : S) :
    ∑ b, dualComparison (JN * BNᴴ) (JM * BMᴴ) a b * star (BM b root) = BN a root := by
  have orth : ∀ α, ∑ b, BM b α * star (BM b root) = if root = α then 1 else 0 := by
    intro α
    have h := congrFun (congrFun isoBM root) α
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.conjTranspose_apply]; ring
  have colEq : ∀ β, (JNᴴ * swapConj JM) β root = (1 : Matrix A A ℂ) β root := by
    intro β
    rw [← isoJN, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [column p]
  have hroot : (BN * JNᴴ * swapConj JM) a root = BN a root := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [colEq, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [dualComparison_charts]
  have step : ∀ b, (BN * JNᴴ * swapConj JM * BMᵀ) a b * star (BM b root) =
      ∑ α, (BN * JNᴴ * swapConj JM) a α * (BM b α * star (BM b root)) := by
    intro b
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by rw [Matrix.transpose_apply]; ring
  rw [Finset.sum_congr rfl fun b _ => step b, Finset.sum_comm]
  simp only [← Finset.mul_sum, orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact hroot

end SymPlGH.CopyPartition
