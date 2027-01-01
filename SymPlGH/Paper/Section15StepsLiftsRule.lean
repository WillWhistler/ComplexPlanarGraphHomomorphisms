module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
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
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Section 15.11, Lemma 15.41 (Step 8): the projection rule

An object `X` passes a wire `𝒯` by a unitary `c_X : X ⊗ 𝒯 → 𝒯 ⊗ X`, a matrix indexed by
`(𝒯 × X) × (X × 𝒯)`, and the dual wire `𝒯̄` (indexed by the same type) by a map `c̄_X`. The pair
**passes the cup** of `𝒯` if the passage `R_X = (1 ⊗ c̄_X)(c_X ⊗ 1)` through `𝒯 ⊗ 𝒯̄` carries the cup
`∑ᵢ tᵢ ⊗ t̄ᵢ` across. By Lemma 15.31 an object of grade zero passes a realisable vector `v` of a wire
that the fine classes pass up to a unitary, `R(x ⊗ v) = v ⊗ U x` for `x` in the range of the
projection `P` of the part of grade zero; this is `PassesVectorOn P R v (U P)`.

* `objectPassPair c₂ c̄₁`: the passage `(1 ⊗ c̄₁)(c₂ ⊗ 1)` of `X` through `𝒯₂ ⊗ 𝒯̄₁`.
* `wire_cup`, `bentVec f`: the cup of `𝒯`, and a map `f : 𝒯₁ → 𝒯₂` bent by the cup of `𝒯₁`,
  `t_f = ∑ᵢ f tᵢ ⊗ t̄ᵢ`.
* `passesVectorOn_of_neutral`: (141) gives the relation on the columns of `P`.
* `map_rule` (151): `c_X⁽²⁾ (1 ⊗ f) (P ⊗ 1) = (f ⊗ 1) c_X⁽¹⁾ (U_f P ⊗ 1)` when
  `R_X(x ⊗ t_f) = t_f ⊗ U_f x` on the range of `P`.
* `map_rule_unit`: `U_f = 1` on the range of `P` as soon as `f` carries a transparent vector to a
  nonzero transparent vector.
* `projection_rule` (150): for an idempotent `E ≠ 0`, `U = 1` on the range of `P` and
  `c_X (1 ⊗ E) = (E ⊗ 1) c_X` there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

variable {X T T₁ T₂ : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]

/-- **The passage of an object through `𝒯₂ ⊗ 𝒯̄₁`** made of its passage `c₂` through `𝒯₂` and its
passage `c̄₁` through `𝒯̄₁`: `R = (1 ⊗ c̄₁)(c₂ ⊗ 1)`. -/
def objectPassPair (c₂ : Matrix (T₂ × X) (X × T₂) ℂ) (cb : Matrix (T₁ × X) (X × T₁) ℂ) :
    Matrix ((T₂ × T₁) × X) (X × (T₂ × T₁)) ℂ :=
  Matrix.of fun p q => ∑ x₁, c₂ (p.1.1, x₁) (q.1, q.2.1) * cb (p.1.2, p.2) (x₁, q.2.2)

/-- **An object passes a vector `v` of a wire up to a map `U` of the object**: `R(x ⊗ v) = v ⊗ U x`
for all `x`. With `U = 1` the vector is transparent for the object. -/
def PassesVector {W : Type} [Fintype W] (R : Matrix (W × X) (X × W) ℂ) (v : W → ℂ)
    (U : Matrix X X ℂ) : Prop :=
  ∀ w x' x, ∑ s, R (w, x') (x, s) * v s = v w * U x' x

/-- The cup `∑ᵢ tᵢ ⊗ t̄ᵢ` of a wire. -/
def wire_cup : T × T → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- **A map bent by the cup**: `t_f = ∑ᵢ f tᵢ ⊗ t̄ᵢ` in `𝒯₂ ⊗ 𝒯̄₁`. -/
def bentVec (f : Matrix T₂ T₁ ℂ) : T₂ × T₁ → ℂ := fun p => f p.1 p.2

/-- **An object passes a vector `v` up to `V` on the range of `P`**: `R(x ⊗ v) = v ⊗ V x` for `x`
in the range of the projection `P` (read on the columns of `P`). -/
def PassesVectorOn {W : Type} [Fintype W] (P : Matrix X X ℂ) (R : Matrix (W × X) (X × W) ℂ)
    (v : W → ℂ) (V : Matrix X X ℂ) : Prop :=
  ∀ w x' x, ∑ x₀, (∑ s, R (w, x') (x₀, s) * v s) * P x₀ x = v w * V x' x

/-- (141) on the range of an idempotent `P` gives the relation on the columns of `P`. -/
theorem passesVectorOn_of_neutral {W : Type} [Fintype W] [DecidableEq W] {P : Matrix X X ℂ}
    (hP : P * P = P) {R : Matrix (W × X) (X × W) ℂ} {v : W → ℂ} {U : Matrix X X ℂ}
    (h : ∀ x : X → ℂ, P *ᵥ x = x → R *ᵥ (fun r => x r.1 * v r.2) = fun p => v p.1 * (U *ᵥ x) p.2) :
    PassesVectorOn P R v (U * P) := by
  intro w x' x
  have hx : P *ᵥ (fun y => P y x) = fun y => P y x := by
    funext y
    have := congrFun (congrFun hP y) x
    rw [Matrix.mul_apply] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have e := congrFun (h _ hx) (w, x')
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at e
  rw [Matrix.mul_apply]
  rw [← e]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- A fourfold sum in the reverse order. -/
theorem fourSum_reverse {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : A → B → C → D → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ c, ∑ b, ∑ a, F a b c d := by
  have h3 : ∀ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ c, ∑ b, F a b c d := by
    intro a
    conv_lhs => enter [2, b]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
  simp only [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The map rule (151)** on the range of `P`: if the pair `(c₁, c̄₁)` passes the cup of
`𝒯₁` and the object passes the bent vector `t_f` up to `V` on the range of `P`, then
`c₂ (1 ⊗ f) (P ⊗ 1) = (f ⊗ 1) c₁ (V ⊗ 1)`. -/
theorem map_rule (c₁ : Matrix (T₁ × X) (X × T₁) ℂ) (cb : Matrix (T₁ × X) (X × T₁) ℂ)
    (c₂ : Matrix (T₂ × X) (X × T₂) ℂ) (hcup : PassesVector (objectPassPair c₁ cb) wire_cup 1)
    (f : Matrix T₂ T₁ ℂ) (P : Matrix X X ℂ) {V : Matrix X X ℂ}
    (hf : PassesVectorOn P (objectPassPair c₂ cb) (bentVec f) V) :
    c₂ * ((1 : Matrix X X ℂ) ⊗ₖ f) * (P ⊗ₖ (1 : Matrix T₁ T₁ ℂ)) =
      (f ⊗ₖ (1 : Matrix X X ℂ)) * c₁ * (V ⊗ₖ (1 : Matrix T₁ T₁ ℂ)) := by
  let C₁ : Matrix (T₁ × X) (X × T₁) ℂ := Matrix.of fun p q => c₁ (p.1, q.1) (p.2, q.2)
  let C₂ : Matrix (T₂ × X) (X × T₂) ℂ := Matrix.of fun p q => c₂ (p.1, q.1) (p.2, q.2)
  let B : Matrix (X × T₁) (T₁ × X) ℂ := Matrix.of fun p q => cb (q.1, q.2) (p.1, p.2)
  let Mf : Matrix (X × T₂) (X × T₁) ℂ := (1 : Matrix X X ℂ) ⊗ₖ f
  let Pr : Matrix (T₂ × X) (T₂ × X) ℂ := Matrix.of fun p q => if p.1 = q.1 then P q.2 p.2 else 0
  let N : Matrix (T₂ × X) (T₁ × X) ℂ := Matrix.of fun p q => f p.1 q.1 * V q.2 p.2
  have hCB : C₁ * B = 1 := by
    ext ⟨t₁, x₀⟩ ⟨t₂, x₂⟩
    have h := hcup (t₁, t₂) x₂ x₀
    simp only [objectPassPair, wire_cup, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul] at h
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, C₁, B, Matrix.of_apply]
    rw [Finset.sum_comm, h]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases a : t₁ = t₂ <;> by_cases b : x₀ = x₂ <;> simp [a, b, eq_comm]
  have hBC : B * C₁ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm T₁ X)).mp hCB
  have hN : Pr * C₂ * Mf * B = N := by
    ext ⟨t₁, x⟩ ⟨t₂, x₂⟩
    have h := hf (t₁, t₂) x₂ x
    simp only [objectPassPair, bentVec, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul] at h
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, C₂, B, Mf, N, Pr, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul,
      zero_mul, Finset.sum_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← h, fourSum_reverse]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have key : Pr * C₂ * Mf = N * C₁ := by
    calc Pr * C₂ * Mf = Pr * C₂ * Mf * (B * C₁) := by rw [hBC, Matrix.mul_one]
      _ = N * C₁ := by rw [← Matrix.mul_assoc, hN]
  ext ⟨t, x⟩ ⟨x₀, t'⟩
  have e := congrFun (congrFun key (t, x₀)) (x, t')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, C₁, C₂, Mf, N, Pr, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm] at e
  conv at e => rhs; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_).trans
    (e.trans (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_)) <;> ring

/-! ### Vectors beside the object, as matrices -/

/-- `x ↦ Y x ⊗ v`, for the columns `x` of `Y`, as a matrix from `X` into `X ⊗ 𝒯`. -/
def colIn (v : T → ℂ) (Y : Matrix X X ℂ) : Matrix (X × T) X ℂ := Matrix.of fun p x => Y p.1 x * v p.2

/-- `x ↦ v ⊗ Y x`, as a matrix from `X` into `𝒯 ⊗ X`. -/
def colOut (v : T → ℂ) (Y : Matrix X X ℂ) : Matrix (T × X) X ℂ := Matrix.of fun p x => v p.1 * Y p.2 x

theorem passesVectorOn_iff (P V : Matrix X X ℂ) (c : Matrix (T × X) (X × T) ℂ) (v : T → ℂ) :
    PassesVectorOn P c v V ↔ c * colIn v P = colOut v V := by
  constructor
  · intro h
    ext ⟨w, x'⟩ x
    show (c * colIn v P) (w, x') x = v w * V x' x
    rw [← h w x' x]
    simp only [Matrix.mul_apply, colIn, colOut, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by ring
  · intro h w x' x
    have e := congrFun (congrFun h (w, x')) x
    rw [← show (colOut v V) (w, x') x = v w * V x' x from rfl, ← e]
    simp only [Matrix.mul_apply, colIn, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by ring

theorem kron_colIn (v : T → ℂ) (Y Z : Matrix X X ℂ) :
    (Y ⊗ₖ (1 : Matrix T T ℂ)) * colIn v Z = colIn v (Y * Z) := by
  ext ⟨y, s⟩ x
  simp only [Matrix.mul_apply, colIn, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem kron_colIn_right (v : T₁ → ℂ) (f : Matrix T₂ T₁ ℂ) (Z : Matrix X X ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ f) * colIn v Z = colIn (f *ᵥ v) Z := by
  ext ⟨y, s⟩ x
  simp only [Matrix.mul_apply, colIn, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem colIn_mul (v : T → ℂ) (Z W : Matrix X X ℂ) : colIn v Z * W = colIn v (Z * W) := by
  ext ⟨y, s⟩ x
  simp only [Matrix.mul_apply, colIn, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem kron_colOut (v : T₁ → ℂ) (f : Matrix T₂ T₁ ℂ) (Y : Matrix X X ℂ) :
    (f ⊗ₖ (1 : Matrix X X ℂ)) * colOut v Y = colOut (f *ᵥ v) Y := by
  ext ⟨t, x'⟩ x
  simp only [Matrix.mul_apply, colOut, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem colOut_mul (v : T → ℂ) (Y W : Matrix X X ℂ) : colOut v Y * W = colOut v (Y * W) := by
  ext ⟨t, x'⟩ x
  simp only [Matrix.mul_apply, colOut, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem colOut_cancel {v : T → ℂ} (hv : v ≠ 0) {Y Y' : Matrix X X ℂ} (h : colOut v Y = colOut v Y') :
    Y = Y' := by
  obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hv (funext hh)
  ext x' x
  exact mul_left_cancel₀ ht (congrFun (congrFun h (t, x')) x)

/-- **The map `U_f` is the identity on the range of `P`** as soon as `f` carries one vector that is
transparent for `X` to a nonzero vector that is transparent for `X` (here `V = U_f P`). -/
theorem map_rule_unit (c₁ : Matrix (T₁ × X) (X × T₁) ℂ) (c₂ : Matrix (T₂ × X) (X × T₂) ℂ)
    (f : Matrix T₂ T₁ ℂ) {P V : Matrix X X ℂ} (hP : P * P = P) (hPV : P * V = V) (hVP : V * P = V)
    (h : c₂ * ((1 : Matrix X X ℂ) ⊗ₖ f) * (P ⊗ₖ (1 : Matrix T₁ T₁ ℂ)) =
      (f ⊗ₖ (1 : Matrix X X ℂ)) * c₁ * (V ⊗ₖ (1 : Matrix T₁ T₁ ℂ)))
    {v : T₁ → ℂ} (hv : PassesVectorOn P c₁ v P) (hfv : PassesVectorOn P c₂ (f *ᵥ v) P)
    (hne : f *ᵥ v ≠ 0) : V = P := by
  rw [passesVectorOn_iff] at hv hfv
  have e := congrArg (fun M => M * colIn v P) h
  have hc' : colIn v (V * P) = colIn v P * V := by rw [colIn_mul, hVP, hPV]
  simp only [Matrix.mul_assoc] at e
  rw [kron_colIn, kron_colIn, hP, hc', kron_colIn_right, hfv, ← Matrix.mul_assoc c₁, hv, colOut_mul,
    kron_colOut, hPV] at e
  exact (colOut_cancel hne e).symm

/-- **The projection rule (150)** on the range of the projection `P` of the part of grade zero: if
`c_X` is unitary, the pair `(c_X, c̄_X)` passes the cup of `𝒯`, and `X` passes the bent vector `t_E`
of a nonzero idempotent `E` up to a map `U` that commutes with `P`, then `U = 1` on the range of `P`
and `c_X (1 ⊗ E) = (E ⊗ 1) c_X` there. -/
theorem projection_rule (c : Matrix (T × X) (X × T) ℂ) (cb : Matrix (T × X) (X × T) ℂ)
    (hc : cᴴ * c = 1) (hcup : PassesVector (objectPassPair c cb) wire_cup 1) {E : Matrix T T ℂ}
    (hE : E * E = E) (hE0 : E ≠ 0) {P U : Matrix X X ℂ} (hP : P * P = P) (hUP : U * P = P * U)
    (hU : PassesVectorOn P (objectPassPair c cb) (bentVec E) (U * P)) :
    U * P = P ∧ c * ((1 : Matrix X X ℂ) ⊗ₖ E) * (P ⊗ₖ (1 : Matrix T T ℂ)) =
      (E ⊗ₖ (1 : Matrix X X ℂ)) * c * (P ⊗ₖ (1 : Matrix T T ℂ)) := by
  have h := map_rule c cb c hcup E P hU
  set V := U * P with hVdef
  have hPV : P * V = V := by rw [hVdef, ← Matrix.mul_assoc, ← hUP, Matrix.mul_assoc, hP]
  set I1 := (1 : Matrix T T ℂ)
  set Ek := (1 : Matrix X X ℂ) ⊗ₖ E
  set eE := E ⊗ₖ (1 : Matrix X X ℂ)
  have kc : ∀ Y : Matrix X X ℂ, Ek * (Y ⊗ₖ I1) = (Y ⊗ₖ I1) * Ek := fun Y => by
    simp only [Ek, I1, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have kk : ∀ Y Z : Matrix X X ℂ, (Y ⊗ₖ I1) * (Z ⊗ₖ I1) = (Y * Z) ⊗ₖ I1 := fun Y Z => by
    simp only [I1, ← mul_kronecker_mul, Matrix.one_mul]
  have hEE : Ek * Ek = Ek := by
    simp only [Ek, ← mul_kronecker_mul, Matrix.one_mul, hE]
  have eEE : eE * eE = eE := by
    simp only [eE, ← mul_kronecker_mul, Matrix.one_mul, hE]
  have h' : c * (Ek * (P ⊗ₖ I1)) = eE * (c * (V ⊗ₖ I1)) := by
    simpa only [Matrix.mul_assoc] using h
  have h1 : c * (Ek * (P ⊗ₖ I1)) = eE * (c * ((V * V) ⊗ₖ I1)) := by
    calc c * (Ek * (P ⊗ₖ I1)) = c * (Ek * (Ek * (P ⊗ₖ I1))) := by
          rw [← Matrix.mul_assoc Ek Ek, hEE]
      _ = c * (Ek * (P ⊗ₖ I1)) * Ek := by simp only [Matrix.mul_assoc]; rw [kc P]
      _ = eE * (c * (V ⊗ₖ I1)) * Ek := by rw [h']
      _ = eE * (c * (Ek * ((P ⊗ₖ I1) * (V ⊗ₖ I1)))) := by
          rw [kk, hPV, kc V]; simp only [Matrix.mul_assoc]
      _ = eE * (c * (Ek * (P ⊗ₖ I1)) * (V ⊗ₖ I1)) := by simp only [Matrix.mul_assoc]
      _ = eE * (c * ((V * V) ⊗ₖ I1)) := by
          rw [h']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc eE eE, eEE, kk]
  have h2 : c * (Ek * (V ⊗ₖ I1)) = eE * (c * ((V * V) ⊗ₖ I1)) := by
    calc c * (Ek * (V ⊗ₖ I1)) = c * (Ek * (P ⊗ₖ I1)) * (V ⊗ₖ I1) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, kk, hPV]
      _ = eE * (c * ((V * V) ⊗ₖ I1)) := by
          rw [h']; simp only [Matrix.mul_assoc, kk]
  have h3 : c * ((P - V) ⊗ₖ E) = 0 := by
    have : (P - V) ⊗ₖ E = Ek * (P ⊗ₖ I1) - Ek * (V ⊗ₖ I1) := by
      simp only [Ek, I1, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp [sub_mul]
    rw [this, Matrix.mul_sub, h1, h2, sub_self]
  have h4 : (P - V) ⊗ₖ E = 0 := by
    have := congrArg (fun M => cᴴ * M) h3
    simpa [← Matrix.mul_assoc, hc] using this
  have hVP : V = P := by
    obtain ⟨s, s', hs⟩ : ∃ s s', E s s' ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hE0 (Matrix.ext hh)
    ext x y
    have := congrFun (congrFun h4 (x, s)) (y, s')
    simp only [Matrix.kroneckerMap_apply, Matrix.zero_apply] at this
    have := (mul_eq_zero.mp this).resolve_right hs
    rw [Matrix.sub_apply, sub_eq_zero] at this
    exact this.symm
  refine ⟨hVP, ?_⟩
  rw [h, hVP]

end SymPlGH.Paper.Section15Steps
