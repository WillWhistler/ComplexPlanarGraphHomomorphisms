module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Mul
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

/-!
# The reference tree: completion of coupons and its two rules

Lemma 13.19 (the passage `c_Y : R ⊗ Y → Y ⊗ R`, the opened strand
`F(Y) = R ⊗ Y` with left multiplication and right action `r_Y = (m ⊗ I)(I ⊗ c_Y^{-1})`) and Lemma 13.25
(the completion `f̂ = r_V (I ⊗ f ⊗ I) χ_Y : E F(Y) → F(V)` of an arbitrary coupon,
`f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`, and the two rules of the reference tree: for `h f` split by `δ`,
the second branch is fed to `f̂` and the first to `ĥ` on its output; for `f ⊗ f'` on `YZ` split
by `δ`, the second branch is moved past `F(Y)` by `χ_Y`, and the two completions are applied in
parallel).

The regular summand `R` is an arbitrary algebra with coordinates `Λ`, given by its product
`m` and unit `η` (`RegAlgebra`); no basis of `R` is assumed copyable. A map `E F(Y) → F(V)`
(`E = R ⊗ R`) is a matrix with rows `(i, v)` and columns `((a, b), y)`.

* `RefPassage`: a passage with its inverse.
* `conjugate f = c_V^{-1} (f ⊗ I) c_Y : R ⊗ Y → R ⊗ V`; it is multiplicative
  (`conjugate_mul`) and the conjugate of a tensor product through the successive passage
  (`RefPassage.cable`) is the conjugate of the first factor after the second factor carried past
  the first letter (`conjugate_kronecker`).
* `completion f = (m ⊗ I)(I ⊗ conjugate f)`: in the identification `E F(Y) = R ⊗ R ⊗ Y`, the
  completion `f̂` of Lemma 13.25 (`r_V(I ⊗ f ⊗ I)χ_Y` with the left factor multiplied in).
* `atUnit X = X (η ⊗ ·)`: a map on `E F(Y)` read at the unit in the first factor
  (`atUnit_completion`: `f̂(1 ⊗ ·) = conjugate f`).
* `compNode`, `tensorNode`: the composition rule (split by `δ`, the second branch to the first
  map) and the tensor rule (the second branch carried past `F(Y)` by the passage), on maps
  `E F(·) → F(·)`.
* `completion_mul`: `(h f)^ = compNode ĥ f̂`; `completion_tensor`: `(f ⊗ f')^ = tensorNode f̂ f̂'`
  (the two rules of Lemma 13.25).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker BigOperators

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The regular summand `R`: product and unit, with the left unit law. -/
structure RegAlgebra (Λ : Type) [Fintype Λ] [DecidableEq Λ] (𝕜 : Type) [CommRing 𝕜] where
  mul : Matrix Λ (Λ × Λ) 𝕜
  unit : Λ → 𝕜
  unit_mul : ∀ i b, ∑ a, unit a * mul i (a, b) = if i = b then 1 else 0

/-- `(∑ A_i) ⊗ B = ∑ (A_i ⊗ B)`. -/
theorem sum_kronecker' {ι m n p r : Type} (s : Finset ι) (A : ι → Matrix m n 𝕜)
    (B : Matrix p r 𝕜) : (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- `A ⊗ (∑ B_i) = ∑ (A ⊗ B_i)`. -/
theorem kronecker_sum' {ι m n p r : Type} (s : Finset ι) (A : Matrix m n 𝕜)
    (B : ι → Matrix p r 𝕜) : A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- A passage `c_Y : R ⊗ Y → Y ⊗ R` with its inverse Lemma 13.19. -/
structure RefPassage (Λ Y : Type) [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    (𝕜 : Type) [CommRing 𝕜] where
  c : Matrix (Y × Λ) (Λ × Y) 𝕜
  cinv : Matrix (Λ × Y) (Y × Λ) 𝕜
  c_cinv : c * cinv = 1
  cinv_c : cinv * c = 1

variable {Y V W Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- `c_V^{-1} (f ⊗ I) c_Y`. -/
def conjugate (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜) (f : Matrix V Y 𝕜) :
    Matrix (Λ × V) (Λ × Y) 𝕜 :=
  PV.cinv * (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * PY.c

/-- Conjugation by passages is multiplicative. -/
theorem conjugate_mul (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜) (PW : RefPassage Λ W 𝕜)
    (h : Matrix W V 𝕜) (f : Matrix V Y 𝕜) :
    conjugate PY PW (h * f) = conjugate PV PW h * conjugate PY PV f := by
  simp only [conjugate]
  have : (h * f) ⊗ₖ (1 : Matrix Λ Λ 𝕜) = (h ⊗ₖ 1) * PV.c * PV.cinv * (f ⊗ₖ 1) := by
    rw [Matrix.mul_assoc (h ⊗ₖ 1) PV.c, PV.c_cinv, Matrix.mul_one, ← mul_kronecker_mul,
      Matrix.mul_one]
  rw [this]
  simp only [Matrix.mul_assoc]

/-- Conjugation of the identity by a passage is the identity. -/
theorem conjugate_one (PY : RefPassage Λ Y 𝕜) : conjugate PY PY 1 = 1 := by
  simp only [conjugate, one_kronecker_one, Matrix.mul_one, PY.cinv_c]

/-- `f̂ = (m ⊗ I)(I ⊗ conjugate f)` on `R ⊗ R ⊗ Y`. -/
def completion (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (f : Matrix V Y 𝕜) : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜 :=
  Matrix.of fun p q => ∑ t, A.mul p.1 (q.1.1, t) * conjugate PY PV f (t, p.2) (q.1.2, q.2)

/-- A map on `E F(Y)` read at the unit in the first factor. -/
def atUnit (A : RegAlgebra Λ 𝕜) (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) : Matrix (Λ × V) (Λ × Y) 𝕜 :=
  Matrix.of fun p q => ∑ u, A.unit u * X p ((u, q.1), q.2)

/-- The left factor multiplied in: `(m ⊗ I)(I ⊗ X)`. -/
def leftExtend (A : RegAlgebra Λ 𝕜) (X : Matrix (Λ × V) (Λ × Y) 𝕜) : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜 :=
  Matrix.of fun p q => ∑ t, A.mul p.1 (q.1.1, t) * X (t, p.2) (q.1.2, q.2)

/-- The completion of `f` is the left extension of the conjugate of `f` by the passages. -/
theorem completion_eq_leftExtend (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (PV : RefPassage Λ V 𝕜) (f : Matrix V Y 𝕜) :
    completion A PY PV f = leftExtend A (conjugate PY PV f) := rfl

omit [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] in
/-- **`f̂(1 ⊗ ·) = conjugate f`** (Lemma 13.25: `f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`, through the passages). -/
theorem atUnit_leftExtend (A : RegAlgebra Λ 𝕜) (X : Matrix (Λ × V) (Λ × Y) 𝕜) :
    atUnit A (leftExtend A X) = X := by
  ext p q
  simp only [atUnit, leftExtend, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ t, ∑ u, A.unit u * (A.mul p.1 (u, t) * X (t, p.2) (q.1, q.2)) =
      (if p.1 = t then 1 else 0) * X (t, p.2) (q.1, q.2) := by
    intro t
    rw [← A.unit_mul p.1 t, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The composition rule** (Lemma 13.25): split by `δ`, feed the second branch to the first map
`X` and the first branch to `Z` on its output: `(δ(a ⊗ b) = a ⊗ 1 ⊗ b)`. -/
def compNode (A : RegAlgebra Λ 𝕜) (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜)
    (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) : Matrix (Λ × W) ((Λ × Λ) × Y) 𝕜 :=
  Matrix.of fun p q => ∑ t, ∑ v, Z p ((q.1.1, t), v) * ∑ u, A.unit u * X (t, v) ((u, q.1.2), q.2)

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- The composite node of the left extension of `Z` with `X` is the left extension of `Z` times the
    value of `X` at the unit. -/
theorem compNode_leftExtend (A : RegAlgebra Λ 𝕜) (Z : Matrix (Λ × W) (Λ × V) 𝕜)
    (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    compNode A (leftExtend A Z) X = leftExtend A (Z * atUnit A X) := by
  ext p q
  simp only [compNode, leftExtend, atUnit, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, Fintype.sum_prod_type]
  conv_lhs => enter [2, t, 2, v]; rw [Finset.sum_comm]
  conv_lhs => enter [2, t]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **The composition rule of the reference tree**: `(h f)^ = compNode ĥ f̂`. -/
theorem completion_mul (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (PW : RefPassage Λ W 𝕜) (h : Matrix W V 𝕜) (f : Matrix V Y 𝕜) :
    completion A PY PW (h * f) = compNode A (completion A PV PW h) (completion A PY PV f) := by
  rw [completion_eq_leftExtend, completion_eq_leftExtend, completion_eq_leftExtend,
    compNode_leftExtend, atUnit_leftExtend, conjugate_mul]

/-- **The passage through a word of two letters**: successive passages,
`c_{YY'} = (I ⊗ c_{Y'})(c_Y ⊗ I)` Lemma 13.19. -/
def RefPassage.cable (P : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜) : RefPassage Λ (Y × Y') 𝕜 where
  c := ((1 : Matrix Y Y 𝕜) ⊗ₖ P'.c).submatrix (Equiv.prodAssoc Y Y' Λ) id *
    (P.c ⊗ₖ (1 : Matrix Y' Y' 𝕜)).submatrix (Equiv.prodAssoc Y Λ Y').symm (Equiv.prodAssoc Λ Y Y').symm
  cinv := (P.cinv ⊗ₖ (1 : Matrix Y' Y' 𝕜)).submatrix (Equiv.prodAssoc Λ Y Y').symm
      (Equiv.prodAssoc Y Λ Y').symm *
    ((1 : Matrix Y Y 𝕜) ⊗ₖ P'.cinv).submatrix id (Equiv.prodAssoc Y Y' Λ)
  c_cinv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((P.c ⊗ₖ (1 : Matrix Y' Y' 𝕜)).submatrix _ _),
      Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, P.c_cinv, Matrix.mul_one, one_kronecker_one,
      Matrix.submatrix_one_equiv, Matrix.one_mul]
    have e : ((1 : Matrix Y Y 𝕜) ⊗ₖ P'.c).submatrix (Equiv.prodAssoc Y Y' Λ) id *
        ((1 : Matrix Y Y 𝕜) ⊗ₖ P'.cinv).submatrix id (Equiv.prodAssoc Y Y' Λ) =
        (((1 : Matrix Y Y 𝕜) ⊗ₖ P'.c) * ((1 : Matrix Y Y 𝕜) ⊗ₖ P'.cinv)).submatrix
          (Equiv.prodAssoc Y Y' Λ) (Equiv.prodAssoc Y Y' Λ) := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _)]
      rfl
    rw [e, ← mul_kronecker_mul, P'.c_cinv, Matrix.mul_one, one_kronecker_one,
      Matrix.submatrix_one_equiv]
  cinv_c := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (((1 : Matrix Y Y 𝕜) ⊗ₖ P'.cinv).submatrix _ _)]
    have e : ((1 : Matrix Y Y 𝕜) ⊗ₖ P'.cinv).submatrix id (Equiv.prodAssoc Y Y' Λ) *
        ((1 : Matrix Y Y 𝕜) ⊗ₖ P'.c).submatrix (Equiv.prodAssoc Y Y' Λ) id =
        ((1 : Matrix Y Y 𝕜) ⊗ₖ P'.cinv) * ((1 : Matrix Y Y 𝕜) ⊗ₖ P'.c) := by
      rw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Y Y' Λ)]
      rfl
    rw [e, ← mul_kronecker_mul, P'.cinv_c, Matrix.mul_one, one_kronecker_one, Matrix.one_mul,
      Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, P.cinv_c, Matrix.mul_one, one_kronecker_one,
      Matrix.submatrix_one_equiv]

/-- Entrywise formula for the cable of two passages. -/
theorem RefPassage.cable_c_apply (P : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜) (y : Y) (y' : Y')
    (v u : Λ) (z : Y) (z' : Y') :
    (P.cable P').c ((y, y'), v) (u, (z, z')) = ∑ t, P.c (y, t) (u, z) * P'.c (y', v) (t, z') := by
  simp only [RefPassage.cable, Matrix.mul_apply, Matrix.submatrix_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single y]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Entrywise formula for the inverse cable of two passages. -/
theorem RefPassage.cable_cinv_apply (P : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜) (u : Λ) (z : Y)
    (z' : Y') (y : Y) (y' : Y') (v : Λ) :
    (P.cable P').cinv (u, (z, z')) ((y, y'), v) = ∑ t, P.cinv (u, z) (y, t) * P'.cinv (t, z') (y', v) := by
  simp only [RefPassage.cable, Matrix.mul_apply, Matrix.submatrix_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single y]
  · simp [Finset.sum_ite_eq]
  · intro b _ hb; simp [hb]
  · simp

/-- The second branch carried past `F(Y)`: for maps `Z : E F(Y) → F(V)` and
`X : E F(Y') → F(V')`, `Ψ = ((Z(1 ⊗ ·) c_Y^{-1}) ⊗ I)(I ⊗ X(1 ⊗ ·))(c_Y ⊗ I)` on `R ⊗ Y ⊗ Y'`. -/
def tensorConj (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    Matrix (Λ × (V × V')) (Λ × (Y × Y')) 𝕜 :=
  Matrix.of fun p q => ∑ y₁, ∑ s, ∑ s₂, (atUnit A Z * PY.cinv) (p.1, p.2.1) (y₁, s₂) *
    atUnit A X (s₂, p.2.2) (s, q.2.2) * PY.c (y₁, s) (q.1, q.2.1)

/-- **The tensor rule** (Lemma 13.25): split by `δ`, carry the second branch past `F(Y)` by the
passage, apply the two maps, and multiply the left factor in. -/
def tensorNode (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    Matrix (Λ × (V × V')) ((Λ × Λ) × (Y × Y')) 𝕜 :=
  leftExtend A (tensorConj A PY Z X)

/-- The conjugate of `f` followed by the inverse passage of `Y` is the inverse passage of `V`
    followed by `f ⊗ 1`. -/
theorem conjugate_mul_cinv (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜) (f : Matrix V Y 𝕜) :
    conjugate PY PV f * PY.cinv = PV.cinv * (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) := by
  simp only [conjugate, Matrix.mul_assoc, PY.c_cinv, Matrix.mul_one]

/-- **The tensor rule of the reference tree**: `(f ⊗ f')^ = tensorNode f̂ f̂'`, with the passages
of the words cabled. -/
theorem completion_tensor (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (PY' : RefPassage Λ Y' 𝕜) (PV' : RefPassage Λ V' 𝕜) (f : Matrix V Y 𝕜) (f' : Matrix V' Y' 𝕜) :
    completion A (PY.cable PY') (PV.cable PV') (f ⊗ₖ f') =
      tensorNode A PY (completion A PY PV f) (completion A PY' PV' f') := by
  rw [completion_eq_leftExtend, tensorNode]
  congr 1
  ext ⟨u, v, v'⟩ ⟨w, y, y'⟩
  simp only [tensorConj, completion_eq_leftExtend, atUnit_leftExtend, conjugate_mul_cinv]
  simp only [conjugate, Matrix.mul_apply, Matrix.of_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, RefPassage.cable_c_apply, RefPassage.cable_cinv_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  conv_lhs => enter [2, z', 2, t, 2, x, 2, x']; rw [Finset.sum_comm]
  conv_lhs => enter [2, z', 2, t, 2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, z', 2, t]; rw [Finset.sum_comm]
  conv_lhs => enter [2, z']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => enter [2, z', 2, t, 2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, z', 2, t]; rw [Finset.sum_comm]
  conv_lhs => enter [2, z']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z' _ =>
    Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The passage through the unit carrier: the identity. -/
def RefPassage.trivial (Λ : Type) [Fintype Λ] [DecidableEq Λ] (𝕜 : Type) [CommRing 𝕜] :
    RefPassage Λ Unit 𝕜 where
  c := Matrix.of fun p q => if p.2 = q.1 then 1 else 0
  cinv := Matrix.of fun p q => if p.1 = q.2 then 1 else 0
  c_cinv := by
    ext ⟨_, v⟩ ⟨_, w⟩
    by_cases h : v = w <;> simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, h]
  cinv_c := by
    ext ⟨u, _⟩ ⟨w, _⟩
    by_cases h : u = w <;> simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, h]

/-- **The closed expression** (Lemma 13.25): on the unit carrier a scalar `z` is completed to
`z m`. -/
theorem completion_trivial (A : RegAlgebra Λ 𝕜) (z : Matrix Unit Unit 𝕜) (i : Λ) (a b : Λ) :
    completion A (RefPassage.trivial Λ 𝕜) (RefPassage.trivial Λ 𝕜) z (i, ()) ((a, b), ()) =
      z () () * A.mul i (a, b) := by
  simp [completion, conjugate, RefPassage.trivial, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_comm]

end SymPlGH.Evaluation.Odd.Record
