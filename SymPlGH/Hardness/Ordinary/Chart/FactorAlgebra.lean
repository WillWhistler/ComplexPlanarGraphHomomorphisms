module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Monomial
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
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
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
# The factor form of a symmetric Hadamard matrix on a saturated grid

Lemmas 32.3 and 35.4, the matrix
identities behind the factor form of Theorem 34.5.

The colours are written `(i, p, x, a) ∈ O × S × M × A`: `i` the outer label
(the class of `D(E)`), `(i, p)` the class of `F`, `(i, x)` the class of
`D(F)`, `(i, p, x)` the class of `E`, `a` the hidden label. The three
inputs, for a symmetric matrix `H` with unimodular entries and orthogonal
rows, are the ratio conditions of the saturated relations, written without
division:

* (E) two rows of one `E`-class have a ratio constant on each outer class
  (`E ≤ D(D(E))`);
* (G) two rows of one `D(F)`-class have a ratio constant on each `F`-class
  (`D(F) ≤ D(F)`, read on rows);
* (F) two rows of one `F`-class have a ratio constant on each
  `D(F)`-class (`F ≤ D(D(F))`).

Then (`factor_form`)
`H((i,p,x,a),(k,r,y,b)) = γ_ik(p,x) V_ik(p,r) G_ik(x,y) γ_ki(r,y) U_{ipx}(a,k) U_{kry}(b,i)`
with unimodular `γ`, `U_{ipx}(a₀, k) = 1`, `V_ki = V_ikᵀ`, `G_ki = G_ikᵀ`, and
orthogonal rows of `U_{ipx}`, `V_ik` and `G_ik` (`u_rows`, `V_rows`,
`G_rows`), so these are complex Hadamard matrices when square.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart.FactorAlgebra

open scoped BigOperators
open Classical

variable {O S M A : Type} [Fintype O] [Fintype S] [Fintype M] [Fintype A]
  [DecidableEq O] [DecidableEq S] [DecidableEq M] [DecidableEq A]

/-- The hypotheses: a symmetric matrix with unimodular entries and
orthogonal rows on the grid, with the three ratio conditions. -/
structure GridHadamard (H : (O × S × M × A) → (O × S × M × A) → ℂ) : Prop where
  unit : ∀ u v, star (H u v) * H u v = 1
  symm : ∀ u v, H u v = H v u
  orth : ∀ u u', ∑ v, H u v * star (H u' v) =
    if u = u' then (Fintype.card O * Fintype.card S * Fintype.card M * Fintype.card A : ℂ) else 0
  ratioE : ∀ i p x a a' k r y b r' y' b',
    H (i, p, x, a) (k, r, y, b) * H (i, p, x, a') (k, r', y', b') =
      H (i, p, x, a) (k, r', y', b') * H (i, p, x, a') (k, r, y, b)
  ratioG : ∀ i p p' x a a' k r y b y' b',
    H (i, p, x, a) (k, r, y, b) * H (i, p', x, a') (k, r, y', b') =
      H (i, p, x, a) (k, r, y', b') * H (i, p', x, a') (k, r, y, b)
  ratioF : ∀ i p x x' a a' k r y b r' b',
    H (i, p, x, a) (k, r, y, b) * H (i, p, x', a') (k, r', y, b') =
      H (i, p, x, a) (k, r', y, b') * H (i, p, x', a') (k, r, y, b)

/-- From `a b = c d` with `|b| = 1`: `a = c d \bar b`. -/
theorem eq_of_mul_eq {a b c d : ℂ} (hb : star b * b = 1) (h : a * b = c * d) :
    a = c * d * star b := by
  calc a = a * (b * star b) := by rw [mul_comm b, hb, mul_one]
    _ = c * d * star b := by rw [← mul_assoc, h]

variable {H : (O × S × M × A) → (O × S × M × A) → ℂ} (hH : GridHadamard H)
  (p₀ : S) (x₀ : M) (a₀ : A)

/-- The middle matrix `C_ik((p, x), (r, y)) = H((i,p,x,a₀),(k,r,y,a₀))`. -/
def C (H : (O × S × M × A) → (O × S × M × A) → ℂ) (a₀ : A) (i k : O) (p : S) (x : M) (r : S) (y : M) : ℂ := H (i, p, x, a₀) (k, r, y, a₀)

/-- The hidden matrix `U_{ipx}(a, k)`, normalized at `a₀`. -/
def U (H : (O × S × M × A) → (O × S × M × A) → ℂ) (p₀ : S) (x₀ : M) (a₀ : A) (i : O) (p : S) (x : M) (k : O) (a : A) : ℂ :=
  H (i, p, x, a) (k, p₀, x₀, a₀) * star (H (i, p, x, a₀) (k, p₀, x₀, a₀))

include hH

/-- The factor `U` has entry one at the base row. -/
theorem u_base (i p x k) : U H p₀ x₀ a₀ i p x k a₀ = 1 := by
  simp only [U]; rw [mul_comm]; exact hH.unit _ _

/-- Every entry of the factor `U` has unit modulus. -/
theorem U_unit (i p x k a) : star (U H p₀ x₀ a₀ i p x k a) * U H p₀ x₀ a₀ i p x k a = 1 := by
  simp only [U, star_mul, star_star]
  have h1 := hH.unit (i, p, x, a) (k, p₀, x₀, a₀)
  have h2 := hH.unit (i, p, x, a₀) (k, p₀, x₀, a₀)
  linear_combination (star (H (i, p, x, a) (k, p₀, x₀, a₀)) * H (i, p, x, a) (k, p₀, x₀, a₀)) * h2 + h1

/-- **(for Lemma 35.3)**, one row: `H((i,p,x,a), w) = U_{ipx}(a, k) H((i,p,x,a₀), w)`
for `w` of outer label `k`. -/
theorem row_hidden (i p x a k r y b) :
    H (i, p, x, a) (k, r, y, b) = U H p₀ x₀ a₀ i p x k a * H (i, p, x, a₀) (k, r, y, b) := by
  have e := hH.ratioE i p x a a₀ k r y b p₀ x₀ a₀
  have hb := hH.unit (i, p, x, a₀) (k, p₀, x₀, a₀)
  -- `H(a, w) H(a₀, w₀) = H(a, w₀) H(a₀, w)`
  have := eq_of_mul_eq hb e
  rw [this]; simp only [U]; ring

/-- **(for Lemma 35.3)**: `H((i,p,x,a),(k,r,y,b)) = U_{ipx}(a,k) U_{kry}(b,i) C_ik((p,x),(r,y))`. -/
theorem hidden_form (i p x a k r y b) :
    H (i, p, x, a) (k, r, y, b) =
      U H p₀ x₀ a₀ i p x k a * U H p₀ x₀ a₀ k r y i b * C H a₀ i k p x r y := by
  rw [row_hidden hH p₀ x₀ a₀ i p x a k r y b, hH.symm (i, p, x, a₀) (k, r, y, b),
    row_hidden hH p₀ x₀ a₀ k r y b i p x a₀, hH.symm (k, r, y, a₀) (i, p, x, a₀)]
  simp only [C]; ring

/-- Every entry of the middle matrices has unit modulus. -/
theorem C_unit (i k p x r y) : star (C H a₀ i k p x r y) * C H a₀ i k p x r y = 1 :=
  hH.unit _ _

/-- The middle matrices satisfy `C_ki(r, y; p, x) = C_ik(p, x; r, y)`. -/
theorem C_symm (i k p x r y) : C H a₀ k i r y p x = C H a₀ i k p x r y :=
  hH.symm _ _

/-! ### The factorization of the middle matrix Lemma 35.4 -/

/-- `G_ik(x, y) = C_ik((p₀,x),(p₀,y))`. -/
def Gm (H : (O × S × M × A) → (O × S × M × A) → ℂ) (p₀ : S) (a₀ : A) (i k : O) (x y : M) : ℂ := C H a₀ i k p₀ x p₀ y

/-- `γ_ik(p, x) = C_ik((p,x),(p₀,x₀)) \bar C_ik((p₀,x),(p₀,x₀))`. -/
def γ (H : (O × S × M × A) → (O × S × M × A) → ℂ) (p₀ : S) (x₀ : M) (a₀ : A) (i k : O) (p : S) (x : M) : ℂ :=
  C H a₀ i k p x p₀ x₀ * star (C H a₀ i k p₀ x p₀ x₀)

/-- `V_ik(p, r)`, the residual matrix. -/
def V (H : (O × S × M × A) → (O × S × M × A) → ℂ) (p₀ : S) (x₀ : M) (a₀ : A) (i k : O) (p r : S) : ℂ :=
  C H a₀ i k p x₀ r x₀ * star (C H a₀ i k p x₀ p₀ x₀) *
    star (C H a₀ i k p₀ x₀ r x₀) * C H a₀ i k p₀ x₀ p₀ x₀

/-- The middle matrices have rank-one ratios in the residual coordinate. -/
theorem c_ratioG (i k p p' x r y y') :
    C H a₀ i k p x r y * C H a₀ i k p' x r y' =
      C H a₀ i k p x r y' * C H a₀ i k p' x r y :=
  hH.ratioG i p p' x a₀ a₀ k r y a₀ y' a₀

/-- The middle matrices have rank-one ratios in the cube coordinate. -/
theorem c_ratioF (i k p x x' r r' y) :
    C H a₀ i k p x r y * C H a₀ i k p x' r' y =
      C H a₀ i k p x r' y * C H a₀ i k p x' r y :=
  hH.ratioF i p x x' a₀ a₀ k r y a₀ r' a₀

/-- **(Lemma 35.4)**: `C_ik((p,x),(r,y)) = γ_ik(p,x) V_ik(p,r) G_ik(x,y) γ_ki(r,y)`. -/
theorem C_factor (i k p x r y) :
    C H a₀ i k p x r y =
      γ H p₀ x₀ a₀ i k p x * V H p₀ x₀ a₀ i k p r * Gm H p₀ a₀ i k x y *
        γ H p₀ x₀ a₀ k i r y := by
  have u : ∀ p x r y, star (C H a₀ i k p x r y) * C H a₀ i k p x r y = 1 := fun p x r y => C_unit hH a₀ i k p x r y
  -- `R1`: rows `(p,x), (p₀,x)`, columns `(r,y), (r,x₀)`
  have R1 := eq_of_mul_eq (u p₀ x r x₀) (c_ratioG hH a₀ i k p p₀ x r y x₀)
  -- `R2`: rows `(p,x), (p,x₀)`, columns `(r,x₀), (p₀,x₀)`
  have R2 := eq_of_mul_eq (u p x₀ p₀ x₀) (c_ratioF hH a₀ i k p x x₀ r p₀ x₀)
  -- `R3`: rows `(p₀,x), (p₀,x₀)`, columns `(r,y), (p₀,y)`
  have R3 := eq_of_mul_eq (u p₀ x₀ p₀ y) (c_ratioF hH a₀ i k p₀ x x₀ r p₀ y)
  -- `R4`: rows `(p₀,x), (p₀,x₀)`, columns `(r,x₀), (p₀,x₀)`
  have R4 := eq_of_mul_eq (u p₀ x₀ p₀ x₀) (c_ratioF hH a₀ i k p₀ x x₀ r p₀ x₀)
  have hs : ∀ r y, C H a₀ k i r y p₀ x₀ = C H a₀ i k p₀ x₀ r y := fun r y => C_symm hH a₀ i k p₀ x₀ r y
  have hs' : ∀ y, C H a₀ k i p₀ y p₀ x₀ = C H a₀ i k p₀ x₀ p₀ y := fun y => C_symm hH a₀ i k p₀ x₀ p₀ y
  simp only [γ, V, Gm, hs]
  rw [R1, R2, R3]
  -- `\bar c(p₀x, r x₀)` by `R4`
  have R4' : star (C H a₀ i k p₀ x r x₀) = star (C H a₀ i k p₀ x p₀ x₀) * star (C H a₀ i k p₀ x₀ r x₀) * C H a₀ i k p₀ x₀ p₀ x₀ := by
    rw [R4]; simp only [star_mul, star_star]; ring
  rw [R4']
  ring

/-! ### Orthogonality -/

omit [DecidableEq O] [DecidableEq S] [DecidableEq M] [DecidableEq A] hH in
/-- The cardinality of a fourfold product is the product of the cardinalities. -/
theorem card_eq :
    (Fintype.card (O × S × M × A) : ℂ) =
      Fintype.card O * Fintype.card S * Fintype.card M * Fintype.card A := by
  simp only [Fintype.card_prod]; push_cast; ring

/-- Rows of the hidden matrices are orthogonal:
`Σ_k U_{ipx}(a,k) \bar U_{ipx}(a',k) = |O| [a = a']`. -/
theorem u_rows (hS : 0 < Fintype.card S) (hM : 0 < Fintype.card M) (hA : 0 < Fintype.card A)
    (i p x a a') :
    ∑ k, U H p₀ x₀ a₀ i p x k a * star (U H p₀ x₀ a₀ i p x k a') =
      if a = a' then (Fintype.card O : ℂ) else 0 := by
  have h := hH.orth (i, p, x, a) (i, p, x, a')
  rw [Fintype.sum_prod_type] at h
  have hinner : ∀ k, ∑ w : S × M × A, H (i, p, x, a) (k, w) * star (H (i, p, x, a') (k, w)) =
      (Fintype.card S * Fintype.card M * Fintype.card A : ℂ) *
        (U H p₀ x₀ a₀ i p x k a * star (U H p₀ x₀ a₀ i p x k a')) := by
    intro k
    have : ∀ w : S × M × A, H (i, p, x, a) (k, w) * star (H (i, p, x, a') (k, w)) =
        U H p₀ x₀ a₀ i p x k a * star (U H p₀ x₀ a₀ i p x k a') := by
      rintro ⟨r, y, b⟩
      rw [row_hidden hH p₀ x₀ a₀ i p x a k r y b, row_hidden hH p₀ x₀ a₀ i p x a' k r y b,
        star_mul]
      have := hH.unit (i, p, x, a₀) (k, r, y, b)
      linear_combination (U H p₀ x₀ a₀ i p x k a * star (U H p₀ x₀ a₀ i p x k a')) * this
    rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod]; push_cast; ring
  simp only [hinner, ← Finset.mul_sum] at h
  have hne : (Fintype.card S * Fintype.card M * Fintype.card A : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card S * Fintype.card M * Fintype.card A := by positivity
    exact_mod_cast this.ne'
  by_cases haa : a = a'
  · subst haa
    simp only [↓reduceIte] at h ⊢
    apply mul_left_cancel₀ hne
    rw [h]; ring
  · have hne' : (i, p, x, a) ≠ (i, p, x, a') := fun e => haa (by simp at e; exact e)
    rw [ite_eq_right_iff.mpr (fun e => absurd e hne')] at h
    rw [ite_eq_right_iff.mpr (fun e => absurd e haa)]
    exact (mul_eq_zero.mp h).resolve_left hne


/-! ### Unimodularity of the factors -/

omit [Fintype O] [Fintype S] [Fintype M] [Fintype A] [DecidableEq O] [DecidableEq S]
  [DecidableEq M] [DecidableEq A] hH in
/-- A product of two unimodular complex numbers is unimodular. -/
theorem unit_mul {z w : ℂ} (hz : star z * z = 1) (hw : star w * w = 1) : star (z * w) * (z * w) = 1 := by
  rw [star_mul]; linear_combination (star w * w) * hz + hw

omit [Fintype O] [Fintype S] [Fintype M] [Fintype A] [DecidableEq O] [DecidableEq S]
  [DecidableEq M] [DecidableEq A] hH in
/-- The conjugate of a unimodular complex number is unimodular. -/
theorem unit_star {z : ℂ} (hz : star z * z = 1) : star (star z) * star z = 1 := by
  rw [star_star, mul_comm]; exact hz

/-- Every phase `γ` has unit modulus. -/
theorem γ_unit (i k p x) : star (γ H p₀ x₀ a₀ i k p x) * γ H p₀ x₀ a₀ i k p x = 1 :=
  unit_mul (C_unit hH a₀ _ _ _ _ _ _) (unit_star (C_unit hH a₀ _ _ _ _ _ _))

/-- Every entry of the factor `V` has unit modulus. -/
theorem V_unit (i k p r) : star (V H p₀ x₀ a₀ i k p r) * V H p₀ x₀ a₀ i k p r = 1 :=
  unit_mul (unit_mul (unit_mul (C_unit hH a₀ _ _ _ _ _ _) (unit_star (C_unit hH a₀ _ _ _ _ _ _)))
    (unit_star (C_unit hH a₀ _ _ _ _ _ _))) (C_unit hH a₀ _ _ _ _ _ _)

/-- Every entry of the factor `Gm` has unit modulus. -/
theorem gm_unit (i k x y) : star (Gm H p₀ a₀ i k x y) * Gm H p₀ a₀ i k x y = 1 :=
  C_unit hH a₀ _ _ _ _ _ _

/-- The factor `Gm` satisfies `Gm_ki(y, x) = Gm_ik(x, y)`. -/
theorem gm_symm (i k x y) : Gm H p₀ a₀ k i y x = Gm H p₀ a₀ i k x y :=
  C_symm hH a₀ _ _ _ _ _ _

/-- The factor `V` satisfies `V_ki(r, p) = V_ik(p, r)`. -/
theorem V_symm (i k p r) : V H p₀ x₀ a₀ k i r p = V H p₀ x₀ a₀ i k p r := by
  simp only [V, C_symm hH a₀]; ring

/-! ### Orthogonality of the middle and factor matrices -/

/-- The hidden matrices as square matrices have orthogonal columns too. -/
theorem u_cols (hS : 0 < Fintype.card S) (hM : 0 < Fintype.card M) (hA : 0 < Fintype.card A)
    (e : A ≃ O) (i p x k k') :
    ∑ a, star (U H p₀ x₀ a₀ i p x k a) * U H p₀ x₀ a₀ i p x k' a =
      if k = k' then (Fintype.card O : ℂ) else 0 := by
  have hO : (Fintype.card O : ℂ) ≠ 0 := by
    have : Nonempty A := Fintype.card_pos_iff.mp hA
    have : 0 < Fintype.card O := Fintype.card_pos_iff.mpr ⟨e (Classical.arbitrary A)⟩
    exact_mod_cast this.ne'
  let W : Matrix A O ℂ := Matrix.of fun a k => U H p₀ x₀ a₀ i p x k a
  have hrow : W * ((Fintype.card O : ℂ)⁻¹ • W.conjTranspose) = 1 := by
    ext a a'
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
    simp only [W, Matrix.of_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    rw [u_rows hH p₀ x₀ a₀ hS hM hA i p x a a']
    split_ifs <;> simp [hO]
  have hcol := (Matrix.mul_eq_one_comm_of_equiv e).mp hrow
  have := congrFun (congrFun hcol k) k'
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply] at this
  simp only [W, Matrix.of_apply, Matrix.conjTranspose_apply, smul_eq_mul] at this
  rw [← mul_right_inj' (inv_ne_zero hO), this]
  split_ifs <;> simp [hO]

include p₀ x₀ in
/-- Rows of the middle matrices are orthogonal (Lemma 32.3):
`Σ_{r,y} C_ik((p,x),(r,y)) \bar C_ik((p',x'),(r,y)) = |S||M| [(p,x) = (p',x')]`. -/
theorem C_rows (hS : 0 < Fintype.card S) (hM : 0 < Fintype.card M) (hA : 0 < Fintype.card A)
    (e : A ≃ O) (i k p x p' x') :
    ∑ r, ∑ y, C H a₀ i k p x r y * star (C H a₀ i k p' x' r y) =
      if (p, x) = (p', x') then (Fintype.card S * Fintype.card M : ℂ) else 0 := by
  by_cases hpx : (p, x) = (p', x')
  · simp only [Prod.mk.injEq] at hpx
    obtain ⟨rfl, rfl⟩ := hpx
    simp only [↓reduceIte]
    have : ∀ r y, C H a₀ i k p x r y * star (C H a₀ i k p x r y) = 1 := fun r y => by
      rw [mul_comm]; exact C_unit hH a₀ _ _ _ _ _ _
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [ite_eq_right_iff.mpr (fun h => absurd h hpx)]
  -- `g_k`
  set g : O → ℂ := fun k => ∑ r, ∑ y, C H a₀ i k p x r y * star (C H a₀ i k p' x' r y) with hg
  change g k = 0
  have hzero : ∀ a a', ∑ k, U H p₀ x₀ a₀ i p x k a * star (U H p₀ x₀ a₀ i p' x' k a') * g k = 0 := by
    intro a a'
    have h := hH.orth (i, p, x, a) (i, p', x', a')
    have hne : (i, p, x, a) ≠ (i, p', x', a') := fun h' => hpx (by simp at h' ⊢; exact ⟨h'.1, h'.2.1⟩)
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' hne)] at h
    rw [Fintype.sum_prod_type] at h
    have hinner : ∀ k, ∑ w : S × M × A, H (i, p, x, a) (k, w) * star (H (i, p', x', a') (k, w)) =
        (Fintype.card A : ℂ) * (U H p₀ x₀ a₀ i p x k a * star (U H p₀ x₀ a₀ i p' x' k a') * g k) := by
      intro k
      simp only [Fintype.sum_prod_type]
      simp only [hidden_form hH p₀ x₀ a₀, star_mul]
      have hb : ∀ r y b, U H p₀ x₀ a₀ k r y i b * star (U H p₀ x₀ a₀ k r y i b) = 1 := by
        intro r y b; rw [mul_comm]; exact U_unit hH p₀ x₀ a₀ _ _ _ _ _
      have : ∀ r y b, U H p₀ x₀ a₀ i p x k a * U H p₀ x₀ a₀ k r y i b * C H a₀ i k p x r y *
          (star (C H a₀ i k p' x' r y) * (star (U H p₀ x₀ a₀ k r y i b) *
            star (U H p₀ x₀ a₀ i p' x' k a'))) =
          U H p₀ x₀ a₀ i p x k a * star (U H p₀ x₀ a₀ i p' x' k a') *
            (C H a₀ i k p x r y * star (C H a₀ i k p' x' r y)) := by
        intro r y b
        linear_combination (U H p₀ x₀ a₀ i p x k a * star (U H p₀ x₀ a₀ i p' x' k a') *
            (C H a₀ i k p x r y * star (C H a₀ i k p' x' r y))) * hb r y b
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [g, Finset.mul_sum]
    simp only [hinner, ← Finset.mul_sum] at h
    have hA' : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    exact (mul_eq_zero.mp h).resolve_left hA'
  -- invert the two hidden matrices
  clear_value g
  have hO : (Fintype.card O : ℂ) ≠ 0 := by
    have : Nonempty A := Fintype.card_pos_iff.mp hA
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨e (Classical.arbitrary A)⟩).ne'
  have key : (Fintype.card O : ℂ) * (Fintype.card O : ℂ) * g k = 0 := by
    calc (Fintype.card O : ℂ) * (Fintype.card O : ℂ) * g k
        = ∑ k', (if k = k' then (Fintype.card O : ℂ) else 0) *
            (if k' = k then (Fintype.card O : ℂ) else 0) * g k' := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
      _ = ∑ k', (∑ a, star (U H p₀ x₀ a₀ i p x k a) * U H p₀ x₀ a₀ i p x k' a) *
            (∑ a', star (U H p₀ x₀ a₀ i p' x' k' a') * U H p₀ x₀ a₀ i p' x' k a') * g k' := by
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [u_cols hH p₀ x₀ a₀ hS hM hA e, u_cols hH p₀ x₀ a₀ hS hM hA e]
      _ = ∑ k', ∑ a, ∑ a', star (U H p₀ x₀ a₀ i p x k a) * U H p₀ x₀ a₀ i p' x' k a' *
            (U H p₀ x₀ a₀ i p x k' a * star (U H p₀ x₀ a₀ i p' x' k' a') * g k') := by
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a' _ => ?_
          ring
      _ = ∑ a, ∑ k', ∑ a', star (U H p₀ x₀ a₀ i p x k a) * U H p₀ x₀ a₀ i p' x' k a' *
            (U H p₀ x₀ a₀ i p x k' a * star (U H p₀ x₀ a₀ i p' x' k' a') * g k') := Finset.sum_comm
      _ = ∑ a, ∑ a', ∑ k', star (U H p₀ x₀ a₀ i p x k a) * U H p₀ x₀ a₀ i p' x' k a' *
            (U H p₀ x₀ a₀ i p x k' a * star (U H p₀ x₀ a₀ i p' x' k' a') * g k') :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ a', star (U H p₀ x₀ a₀ i p x k a) * U H p₀ x₀ a₀ i p' x' k a' *
            ∑ k', U H p₀ x₀ a₀ i p x k' a * star (U H p₀ x₀ a₀ i p' x' k' a') * g k' := by
          simp only [Finset.mul_sum]
      _ = 0 := by simp only [hzero, mul_zero, Finset.sum_const_zero]
  exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero hO hO)

include x₀ in
/-- **(Lemma 35.4)**: the active factors have orthogonal rows,
`Σ_y G_ik(x,y) \bar G_ik(x',y) = |M| [x = x']`. -/
theorem Gm_rows (hS : 0 < Fintype.card S) (hM : 0 < Fintype.card M) (hA : 0 < Fintype.card A)
    (e : A ≃ O) (i k x x') :
    ∑ y, Gm H p₀ a₀ i k x y * star (Gm H p₀ a₀ i k x' y) =
      if x = x' then (Fintype.card M : ℂ) else 0 := by
  by_cases hx : x = x'
  · subst hx
    have : ∀ y, Gm H p₀ a₀ i k x y * star (Gm H p₀ a₀ i k x y) = 1 := fun y => by
      rw [mul_comm]; exact gm_unit hH p₀ a₀ _ _ _ _
    rw [Finset.sum_congr rfl fun y _ => this y]; simp
  rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
  have h := C_rows hH p₀ x₀ a₀ hS hM hA e i k p₀ x p₀ x'
  rw [ite_eq_right_iff.mpr (fun h => absurd (by simpa using h) hx)] at h
  have hterm : ∀ r y, C H a₀ i k p₀ x r y * star (C H a₀ i k p₀ x' r y) =
      γ H p₀ x₀ a₀ i k p₀ x * star (γ H p₀ x₀ a₀ i k p₀ x') *
        (Gm H p₀ a₀ i k x y * star (Gm H p₀ a₀ i k x' y)) := by
    intro r y
    rw [C_factor hH p₀ x₀ a₀ i k p₀ x r y, C_factor hH p₀ x₀ a₀ i k p₀ x' r y]
    simp only [star_mul]
    have h1 := V_unit hH p₀ x₀ a₀ i k p₀ r
    have h2 := γ_unit hH p₀ x₀ a₀ k i r y
    linear_combination (γ H p₀ x₀ a₀ i k p₀ x * star (γ H p₀ x₀ a₀ i k p₀ x') *
        (Gm H p₀ a₀ i k x y * star (Gm H p₀ a₀ i k x' y))) *
      (star (V H p₀ x₀ a₀ i k p₀ r) * V H p₀ x₀ a₀ i k p₀ r * h2 + h1)
  simp only [hterm, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hc : γ H p₀ x₀ a₀ i k p₀ x * star (γ H p₀ x₀ a₀ i k p₀ x') ≠ 0 := by
    apply mul_ne_zero
    · intro h0; have := γ_unit hH p₀ x₀ a₀ i k p₀ x; rw [h0] at this; simp at this
    · intro h0; have := γ_unit hH p₀ x₀ a₀ i k p₀ x'; rw [star_eq_zero] at h0; rw [h0] at this; simp at this
  have hS' : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have h2 : (Fintype.card S : ℂ) * (γ H p₀ x₀ a₀ i k p₀ x * star (γ H p₀ x₀ a₀ i k p₀ x')) *
      ∑ y, Gm H p₀ a₀ i k x y * star (Gm H p₀ a₀ i k x' y) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hS' hc)

/-- **(Lemma 35.4)**: the residual factors have orthogonal rows,
`Σ_r V_ik(p,r) \bar V_ik(p',r) = |S| [p = p']`. -/
theorem V_rows (hS : 0 < Fintype.card S) (hM : 0 < Fintype.card M) (hA : 0 < Fintype.card A)
    (e : A ≃ O) (i k p p') :
    ∑ r, V H p₀ x₀ a₀ i k p r * star (V H p₀ x₀ a₀ i k p' r) =
      if p = p' then (Fintype.card S : ℂ) else 0 := by
  by_cases hp : p = p'
  · subst hp
    have : ∀ r, V H p₀ x₀ a₀ i k p r * star (V H p₀ x₀ a₀ i k p r) = 1 := fun r => by
      rw [mul_comm]; exact V_unit hH p₀ x₀ a₀ _ _ _ _
    rw [Finset.sum_congr rfl fun y _ => this y]; simp
  rw [ite_eq_right_iff.mpr (fun h => absurd h hp)]
  have h := C_rows hH p₀ x₀ a₀ hS hM hA e i k p x₀ p' x₀
  rw [ite_eq_right_iff.mpr (fun h => absurd (by simpa using h) hp)] at h
  have hterm : ∀ r y, C H a₀ i k p x₀ r y * star (C H a₀ i k p' x₀ r y) =
      γ H p₀ x₀ a₀ i k p x₀ * star (γ H p₀ x₀ a₀ i k p' x₀) *
        (V H p₀ x₀ a₀ i k p r * star (V H p₀ x₀ a₀ i k p' r)) := by
    intro r y
    rw [C_factor hH p₀ x₀ a₀ i k p x₀ r y, C_factor hH p₀ x₀ a₀ i k p' x₀ r y]
    simp only [star_mul]
    have h1 := gm_unit hH p₀ a₀ i k x₀ y
    have h2 := γ_unit hH p₀ x₀ a₀ k i r y
    linear_combination (γ H p₀ x₀ a₀ i k p x₀ * star (γ H p₀ x₀ a₀ i k p' x₀) *
        (V H p₀ x₀ a₀ i k p r * star (V H p₀ x₀ a₀ i k p' r))) *
      (star (Gm H p₀ a₀ i k x₀ y) * Gm H p₀ a₀ i k x₀ y * h2 + h1)
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h
  have hc : γ H p₀ x₀ a₀ i k p x₀ * star (γ H p₀ x₀ a₀ i k p' x₀) ≠ 0 := by
    apply mul_ne_zero
    · intro h0; have := γ_unit hH p₀ x₀ a₀ i k p x₀; rw [h0] at this; simp at this
    · intro h0; have := γ_unit hH p₀ x₀ a₀ i k p' x₀; rw [star_eq_zero] at h0; rw [h0] at this; simp at this
  have hM' : (Fintype.card M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h2 : (Fintype.card M : ℂ) * (γ H p₀ x₀ a₀ i k p x₀ * star (γ H p₀ x₀ a₀ i k p' x₀)) *
      ∑ r, V H p₀ x₀ a₀ i k p r * star (V H p₀ x₀ a₀ i k p' r) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hM' hc)

/-- **The factor form** of Theorem 34.5. -/
theorem factor_form (i p x a k r y b) :
    H (i, p, x, a) (k, r, y, b) =
      γ H p₀ x₀ a₀ i k p x * V H p₀ x₀ a₀ i k p r * Gm H p₀ a₀ i k x y * γ H p₀ x₀ a₀ k i r y *
        U H p₀ x₀ a₀ i p x k a * U H p₀ x₀ a₀ k r y i b := by
  rw [hidden_form hH p₀ x₀ a₀, C_factor hH p₀ x₀ a₀]; ring

end SymPlGH.Hardness.Ordinary.Chart.FactorAlgebra
