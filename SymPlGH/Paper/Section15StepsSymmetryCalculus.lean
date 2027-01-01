module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.44(iii): objects with the numbering adjoined, and the balanced tensor of their maps

With a numbering adjoined an object `X` becomes `𝒩 ⊗ X`, a bimodule over the algebra `𝒩` of the numberings: `𝒩` acts
from the left by multiplication on the first factor, and from the right through the passage of the numbering wire
through `X`. Here `𝒩` has the coordinates `G`, the product `m` (`δ_x δ_n = ∑_j m j (x, n) δ_j`) and the unit `one`.

A map `g : 𝒩 ⊗ U' → 𝒩 ⊗ V'` that commutes with the left action is `∑_n R_n ⊗ coeff_n g`, `R_n` the right
multiplication by `δ_n` (`nDecomp`). For a right action `R_A` of `𝒩` on `𝒩 ⊗ A`, the map `g` carried past `A`,
`nCarry R_A g = ∑_n R_A(δ_n) ⊗ coeff_n g` on `𝒩 ⊗ A ⊗ U'`, is the map `1_A ⊗_𝒩 g` of the balanced product
`(𝒩 ⊗ A) ⊗_𝒩 (𝒩 ⊗ U') = 𝒩 ⊗ A ⊗ U'`; it is multiplicative (`nCarry_mul`), unital (`carry_one`), compatible with the
adjoint (`carry_adj`), commutes with every map that commutes with the right actions (`carry_comm`), and the carried
right actions are again right actions (`carry_isRAct`).

* `NAlg`: the laws of `𝒩`: associativity, the two unit laws, and the adjoints of the multiplications.
* `LeftLin`, `IsRAct`, `nCoeff`, `nCarry`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps.NumberedCalculus

open Matrix
open scoped Matrix Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

/-- Left multiplication by `δ_x` on `𝒩`. -/
def Lb (m : Matrix G (G × G) ℂ) (x : G) : Matrix G G ℂ := Matrix.of fun k' k => m k' (x, k)

/-- Right multiplication by `δ_n` on `𝒩`. -/
def Rb (m : Matrix G (G × G) ℂ) (n : G) : Matrix G G ℂ := Matrix.of fun x' x => m x' (x, n)

/-- **The laws of the algebra `𝒩` of the numberings**: associativity, the two unit laws, and the adjoints of the
left and right multiplications by basis elements are combinations of such multiplications (the star). -/
structure NAlg (m : Matrix G (G × G) ℂ) (one : G → ℂ) where
  assoc : ∀ x' x n k, ∑ z, m x' (z, k) * m z (x, n) = ∑ j, m x' (x, j) * m j (n, k)
  runit : ∀ y' a, ∑ y, m y' (a, y) * one y = if y' = a then 1 else 0
  lunit : ∀ j i, ∑ y, m j (y, i) * one y = if j = i then 1 else 0
  sR : G → G → ℂ
  sL : G → G → ℂ
  adjR : ∀ n, (Rb m n)ᴴ = ∑ j, sR n j • Rb m j
  adjL : ∀ x, (Lb m x)ᴴ = ∑ j, sL x j • Lb m j

variable {m : Matrix G (G × G) ℂ} {one : G → ℂ}

section Helpers

variable {I J K L' : Type} [Fintype J] [Fintype L']

theorem nSum_kron {ι : Type} (s : Finset ι) (f : ι → Matrix I J ℂ) (B : Matrix K L' ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext a b; simp [Matrix.sum_apply, Finset.sum_mul]

theorem nKron_sum {ι : Type} (s : Finset ι) (A : Matrix I J ℂ) (f : ι → Matrix K L' ℂ) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, A ⊗ₖ f i := by
  ext a b; simp [Matrix.sum_apply, Finset.mul_sum]

theorem nSum3_rev {α : Type} [Fintype α] {M : Type} [AddCommMonoid M] (f : α → α → α → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
  exact Finset.sum_comm

end Helpers

section Core

variable {A A' B B' B'' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype B''] [DecidableEq B'']

variable (one) in
/-- **The coefficient of `R_n`** in a map of `𝒩 ⊗ B` to `𝒩 ⊗ B'` that commutes with the left action. -/
def nCoeff (n : G) (h : Matrix (G × B') (G × B) ℂ) : Matrix B' B ℂ :=
  Matrix.of fun v u => ∑ y, h (n, v) (y, u) * one y

variable (m) in
/-- **A map commuting with the left action of `𝒩`.** -/
def LeftLin (h : Matrix (G × B') (G × B) ℂ) : Prop :=
  ∀ x, h * (Lb m x ⊗ₖ (1 : Matrix B B ℂ)) = (Lb m x ⊗ₖ (1 : Matrix B' B' ℂ)) * h

/-- **A right action of `𝒩` on `𝒩 ⊗ A`** by the images of the basis elements: multiplicative in the opposite order,
commuting with the left action, unital, and compatible with the star. -/
structure IsRAct (N : NAlg m one) (Rf : G → Matrix (G × A) (G × A) ℂ) : Prop where
  mul : ∀ k n, Rf k * Rf n = ∑ j, m j (n, k) • Rf j
  left : ∀ x n, Rf n * (Lb m x ⊗ₖ (1 : Matrix A A ℂ)) = (Lb m x ⊗ₖ (1 : Matrix A A ℂ)) * Rf n
  unit : ∑ n, one n • Rf n = 1
  adj : ∀ n, (Rf n)ᴴ = ∑ j, N.sR n j • Rf j

theorem coeff_add (n : G) (h h' : Matrix (G × B') (G × B) ℂ) :
    nCoeff one n (h + h') = nCoeff one n h + nCoeff one n h' := by
  ext v u; simp [nCoeff, add_mul, Finset.sum_add_distrib]

theorem coeff_smul (n : G) (c : ℂ) (h : Matrix (G × B') (G × B) ℂ) :
    nCoeff one n (c • h) = c • nCoeff one n h := by
  ext v u; simp [nCoeff, Finset.mul_sum, mul_assoc]

theorem coeff_sum {ι : Type} (s : Finset ι) (n : G) (h : ι → Matrix (G × B') (G × B) ℂ) :
    nCoeff one n (∑ i ∈ s, h i) = ∑ i ∈ s, nCoeff one n (h i) := by
  ext v u; simp only [nCoeff, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

theorem coeff_zero (n : G) : nCoeff one n (0 : Matrix (G × B') (G × B) ℂ) = 0 := by
  ext v u; simp [nCoeff]

/-- The coefficient of `R_j` in `R_i ⊗ h` is `h` for `j = i` and zero otherwise (the left unit law). -/
theorem coeff_Rb_kron (N : NAlg m one) (j i : G) (h : Matrix B' B ℂ) :
    nCoeff one j (Rb m i ⊗ₖ h) = if j = i then h else 0 := by
  ext v u
  simp only [nCoeff, Matrix.of_apply, Matrix.kroneckerMap_apply, Rb]
  have e : ∑ y, m j (y, i) * h v u * one y = (∑ y, m j (y, i) * one y) * h v u := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, N.lunit]
  split_ifs <;> simp

/-- **A map commuting with the left action is `∑_n R_n ⊗ coeff_n h`** (the right unit law). -/
theorem nDecomp (N : NAlg m one) {h : Matrix (G × B') (G × B) ℂ} (hl : LeftLin m h) :
    h = ∑ n, Rb m n ⊗ₖ nCoeff one n h := by
  ext ⟨k, v⟩ ⟨x, u⟩
  have e := congrArg (fun M : Matrix (G × B') (G × B) ℂ => ∑ y, M (k, v) (y, u) * one y) (hl x)
  have a1 : ∀ y, (h * (Lb m x ⊗ₖ (1 : Matrix B B ℂ))) (k, v) (y, u) = ∑ y', h (k, v) (y', u) * m y' (x, y) := by
    intro y
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Lb,
      Matrix.of_apply, mul_ite, mul_one, mul_zero]
    exact Finset.sum_congr rfl fun y' _ => by rw [Finset.sum_ite_eq']; simp
  have a2 : ∀ y, ((Lb m x ⊗ₖ (1 : Matrix B' B' ℂ)) * h) (k, v) (y, u) = ∑ k', m k (x, k') * h (k', v) (y, u) := by
    intro y
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Lb,
      Matrix.of_apply, ite_mul, mul_one, one_mul, zero_mul, mul_ite, mul_zero]
    exact Finset.sum_congr rfl fun k' _ => by rw [Finset.sum_ite_eq]; simp
  simp only [a1, a2] at e
  have l1 : ∑ y, (∑ y', h (k, v) (y', u) * m y' (x, y)) * one y = h (k, v) (x, u) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, N.runit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have r1 : ∑ y, (∑ k', m k (x, k') * h (k', v) (y, u)) * one y =
      ∑ n, (Rb m n ⊗ₖ nCoeff one n h) (k, v) (x, u) := by
    simp only [Matrix.kroneckerMap_apply, Rb, nCoeff, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← l1, e, r1, Matrix.sum_apply]

/-- `R_k R_n = ∑_j m j (n, k) R_j` (associativity). -/
theorem Rb_mul (N : NAlg m one) (k n : G) : Rb m k * Rb m n = ∑ j, m j (n, k) • Rb m j := by
  ext x' x
  simp only [Matrix.mul_apply, Rb, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [N.assoc x' x n k]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `L_x R_n = R_n L_x` (associativity). -/
theorem Lb_Rb (N : NAlg m one) (x n : G) : Lb m x * Rb m n = Rb m n * Lb m x := by
  ext k' k
  simp only [Matrix.mul_apply, Rb, Lb, Matrix.of_apply]
  rw [← N.assoc k' x k n]

/-- The sum of a family of `R_n ⊗ c_n` commutes with the left action. -/
theorem leftLin_sum_Rb (N : NAlg m one) (c : G → Matrix B' B ℂ) : LeftLin m (∑ n, Rb m n ⊗ₖ c n) := by
  intro x
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Lb_Rb N, Matrix.mul_one, Matrix.one_mul]

/-- The coefficients of `∑_n R_n ⊗ c_n` are the `c_n`. -/
theorem coeff_sum_Rb (N : NAlg m one) (c : G → Matrix B' B ℂ) (j : G) :
    nCoeff one j (∑ n, Rb m n ⊗ₖ c n) = c j := by
  rw [coeff_sum, Finset.sum_eq_single j]
  · rw [coeff_Rb_kron N, if_pos rfl]
  · intro b _ hb; rw [coeff_Rb_kron N, if_neg (Ne.symm hb)]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem leftLin_mul {g : Matrix (G × B') (G × B) ℂ} {g' : Matrix (G × B'') (G × B') ℂ} (hg : LeftLin m g)
    (hg' : LeftLin m g') : LeftLin m (g' * g) := by
  intro x; rw [Matrix.mul_assoc, hg, ← Matrix.mul_assoc, hg', Matrix.mul_assoc]

/-- **The coefficients of a product.** -/
theorem coeff_mul (N : NAlg m one) {g : Matrix (G × B') (G × B) ℂ} {g' : Matrix (G × B'') (G × B') ℂ}
    (hg : LeftLin m g) (hg' : LeftLin m g') (j : G) :
    nCoeff one j (g' * g) = ∑ k, ∑ n, m j (n, k) • (nCoeff one k g' * nCoeff one n g) := by
  have e : g' * g = ∑ j, Rb m j ⊗ₖ ∑ k, ∑ n, m j (n, k) • (nCoeff one k g' * nCoeff one n g) := by
    conv_lhs => rw [nDecomp N hg', nDecomp N hg]
    simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Rb_mul N, nSum_kron,
      Matrix.smul_kronecker, nKron_sum, Matrix.kronecker_smul]
    exact nSum3_rev (fun a b c => m c (a, b) • (Rb m c ⊗ₖ (nCoeff one b g' * nCoeff one a g)))
  rw [e, coeff_sum_Rb N]

end Core

section Carry

variable {A A' B B' B'' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype B''] [DecidableEq B'']

/-- The coordinates `(𝒩 ⊗ A) ⊗ B` read as `𝒩 ⊗ (A ⊗ B)`. -/
def asc {C C' : Type} (M : Matrix ((G × A) × C') ((G × A') × C) ℂ) : Matrix (G × (A × C')) (G × (A' × C)) ℂ :=
  M.submatrix (Equiv.prodAssoc G A C').symm (Equiv.prodAssoc G A' C).symm

theorem asc_mul {A'' C C' C'' : Type} [Fintype A''] [DecidableEq A''] [Fintype C] [Fintype C'] [Fintype C'']
    (M : Matrix ((G × A) × C') ((G × A') × C) ℂ) (M' : Matrix ((G × A'') × C'') ((G × A) × C') ℂ) :
    asc M' * asc M = asc (M' * M) := by
  simp only [asc, Matrix.submatrix_mul_equiv]

theorem asc_add {C C' : Type} (M M' : Matrix ((G × A) × C') ((G × A') × C) ℂ) : asc (M + M') = asc M + asc M' := rfl

theorem asc_smul {C C' : Type} (c : ℂ) (M : Matrix ((G × A) × C') ((G × A') × C) ℂ) : asc (c • M) = c • asc M := rfl

theorem asc_sum {C C' ι : Type} (s : Finset ι) (M : ι → Matrix ((G × A) × C') ((G × A') × C) ℂ) :
    asc (∑ i ∈ s, M i) = ∑ i ∈ s, asc (M i) := by
  ext a b; simp [asc, Matrix.sum_apply]

theorem asc_adj {C C' : Type} (M : Matrix ((G × A) × C') ((G × A') × C) ℂ) : (asc M)ᴴ = asc Mᴴ := by
  simp only [asc, Matrix.conjTranspose_submatrix]

theorem asc_one {C : Type} [DecidableEq C] : asc (1 : Matrix ((G × A) × C) ((G × A) × C) ℂ) = 1 := by
  simp only [asc, Matrix.submatrix_one_equiv]

theorem asc_kron_one {C : Type} [DecidableEq C] (M : Matrix G G ℂ) :
    asc ((M ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix C C ℂ)) = M ⊗ₖ (1 : Matrix (A × C) (A × C) ℂ) := by
  ext ⟨g, a, c⟩ ⟨g', a', c'⟩
  simp only [asc, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff,
    Equiv.prodAssoc_symm_apply]
  by_cases h1 : a = a' <;> by_cases h2 : c = c' <;> simp [h1, h2]

variable (one) in
/-- **The map `g` carried past `A`** by the right action `Rf`: `1_A ⊗_𝒩 g = ∑_n Rf(δ_n) ⊗ coeff_n g`, on
`𝒩 ⊗ (A ⊗ U')`. -/
def nCarry (Rf : G → Matrix (G × A) (G × A) ℂ) (h : Matrix (G × B') (G × B) ℂ) :
    Matrix (G × (A × B')) (G × (A × B)) ℂ :=
  asc (∑ n, Rf n ⊗ₖ nCoeff one n h)

theorem carry_add (Rf : G → Matrix (G × A) (G × A) ℂ) (h h' : Matrix (G × B') (G × B) ℂ) :
    nCarry one Rf (h + h') = nCarry one Rf h + nCarry one Rf h' := by
  simp only [nCarry, coeff_add, Matrix.kronecker_add, Finset.sum_add_distrib, asc_add]

theorem carry_smul (Rf : G → Matrix (G × A) (G × A) ℂ) (c : ℂ) (h : Matrix (G × B') (G × B) ℂ) :
    nCarry one Rf (c • h) = c • nCarry one Rf h := by
  simp only [nCarry, coeff_smul, Matrix.kronecker_smul, ← Finset.smul_sum, asc_smul]

theorem carry_sum (Rf : G → Matrix (G × A) (G × A) ℂ) {ι : Type} (s : Finset ι)
    (h : ι → Matrix (G × B') (G × B) ℂ) : nCarry one Rf (∑ i ∈ s, h i) = ∑ i ∈ s, nCarry one Rf (h i) := by
  simp only [nCarry, coeff_sum, nKron_sum, ← asc_sum]; rw [Finset.sum_comm]

/-- **Carrying is multiplicative** on maps that commute with the left action. -/
theorem nCarry_mul (N : NAlg m one) {Rf : G → Matrix (G × A) (G × A) ℂ} (hR : IsRAct N Rf)
    {g : Matrix (G × B') (G × B) ℂ} {g' : Matrix (G × B'') (G × B') ℂ} (hg : LeftLin m g) (hg' : LeftLin m g') :
    nCarry one Rf g' * nCarry one Rf g = nCarry one Rf (g' * g) := by
  simp only [nCarry, asc_mul]
  congr 1
  simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, hR.mul, nSum_kron,
    coeff_mul N hg hg', nKron_sum, Matrix.smul_kronecker, Matrix.kronecker_smul]
  exact nSum3_rev (fun a b c => m c (a, b) • (Rf c ⊗ₖ (nCoeff one b g' * nCoeff one a g)))

/-- **A map commuting with the right actions commutes with every carried map.** -/
theorem carry_comm {Rf : G → Matrix (G × A) (G × A) ℂ} {Rf' : G → Matrix (G × A') (G × A') ℂ}
    (f : Matrix (G × A') (G × A) ℂ) (hf : ∀ n, f * Rf n = Rf' n * f) (g : Matrix (G × B') (G × B) ℂ) :
    asc (f ⊗ₖ (1 : Matrix B' B' ℂ)) * nCarry one Rf g = nCarry one Rf' g * asc (f ⊗ₖ (1 : Matrix B B ℂ)) := by
  simp only [nCarry, asc_mul]
  congr 1
  simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hf]

theorem coeff_one (n : G) : nCoeff one n (1 : Matrix (G × B) (G × B) ℂ) = one n • (1 : Matrix B B ℂ) := by
  ext v u
  by_cases h : v = u
  · subst h; simp [nCoeff, Matrix.one_apply, Prod.ext_iff]
  · simp [nCoeff, Matrix.one_apply, Prod.ext_iff, h]

/-- **Carrying is unital.** -/
theorem carry_one (N : NAlg m one) {Rf : G → Matrix (G × A) (G × A) ℂ} (hR : IsRAct N Rf) :
    nCarry one Rf (1 : Matrix (G × B) (G × B) ℂ) = 1 := by
  simp only [nCarry, coeff_one, Matrix.kronecker_smul, ← Matrix.smul_kronecker, ← nSum_kron, hR.unit,
    Matrix.one_kronecker_one, asc_one]

/-- A carried map commutes with the left action. -/
theorem carry_left (N : NAlg m one) {Rf : G → Matrix (G × A) (G × A) ℂ} (hR : IsRAct N Rf)
    (g : Matrix (G × B') (G × B) ℂ) : LeftLin m (nCarry one Rf g) := by
  intro x
  rw [← asc_kron_one, ← asc_kron_one, nCarry, asc_mul, asc_mul]
  congr 1
  simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hR.left]

/-- The adjoint of a map commuting with the left action commutes with the left action. -/
theorem leftLin_adj (N : NAlg m one) {h : Matrix (G × B') (G × B) ℂ} (hl : LeftLin m h) : LeftLin m hᴴ := by
  intro x
  have e : ∀ y, hᴴ * ((Lb m y)ᴴ ⊗ₖ (1 : Matrix B' B' ℂ)) = ((Lb m y)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) * hᴴ := by
    intro y
    have := congrArg Matrix.conjTranspose (hl y)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using this.symm
  have hx : Lb m x = ∑ j, star (N.sL x j) • (Lb m j)ᴴ := by
    have := congrArg Matrix.conjTranspose (N.adjL x)
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum] at this
    rw [this]; simp only [Matrix.conjTranspose_smul]
  rw [hx]
  simp only [nSum_kron, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, e]

/-- The coefficients of the adjoint. -/
theorem coeff_adj (N : NAlg m one) {h : Matrix (G × B') (G × B) ℂ} (hl : LeftLin m h) (j : G) :
    nCoeff one j hᴴ = ∑ n, N.sR n j • (nCoeff one n h)ᴴ := by
  have e : hᴴ = ∑ j, Rb m j ⊗ₖ ∑ n, N.sR n j • (nCoeff one n h)ᴴ := by
    conv_lhs => rw [nDecomp N hl]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, N.adjR, nSum_kron,
      Matrix.smul_kronecker, nKron_sum, Matrix.kronecker_smul]
    rw [Finset.sum_comm]
  rw [e, coeff_sum_Rb N]

/-- **Carrying is compatible with the adjoint.** -/
theorem carry_adj (N : NAlg m one) {Rf : G → Matrix (G × A) (G × A) ℂ} (hR : IsRAct N Rf)
    {h : Matrix (G × B') (G × B) ℂ} (hl : LeftLin m h) : (nCarry one Rf h)ᴴ = nCarry one Rf hᴴ := by
  simp only [nCarry, asc_adj]
  congr 1
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, hR.adj, nSum_kron,
    Matrix.smul_kronecker, coeff_adj N hl, nKron_sum, Matrix.kronecker_smul]
  rw [Finset.sum_comm]

/-- **The carried right actions are right actions.** -/
theorem carry_isRAct (N : NAlg m one) {Rf : G → Matrix (G × A) (G × A) ℂ} (hR : IsRAct N Rf)
    {R2 : G → Matrix (G × B) (G × B) ℂ} (hR2 : IsRAct N R2) : IsRAct N (fun n => nCarry one Rf (R2 n)) where
  mul k n := by
    rw [nCarry_mul N hR (fun x => hR2.left x n) (fun x => hR2.left x k), hR2.mul, carry_sum]
    simp only [carry_smul]
  left x n := carry_left N hR (R2 n) x
  unit := by
    simp only [← carry_smul, ← carry_sum, hR2.unit, carry_one N hR]
  adj n := by
    rw [carry_adj N hR (fun x => hR2.left x n), hR2.adj, carry_sum]
    simp only [carry_smul]

end Carry

end SymPlGH.Paper.Section15Steps.NumberedCalculus
