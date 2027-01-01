module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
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
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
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
# The column of a coupon read in a basis of points of the regular range

A finite-dimensional algebra whose product is pointwise in an orthonormal basis `b_τ` (the images of the regular tuples
of a frame with a monomial crossing), with a slot action and a twist that move the basis up to phases. For a map `X`
from the regular range to the regular range beside a space `V` (the conjugate of a coupon with no input), its
component on the line of a list `g` read through a twist `B` (`cTwPart`, the complex form of the twisted resolution
read at the unit) has a nonzero column at the left multiplication by the basis vector `b_q` exactly when the
component of `X b_q` on `b_(g·t·q)` is nonzero (`cTwPart_column_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Column

open Matrix
open scoped Kronecker BigOperators

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The tensor product of two vectors on the regular range. -/
def kv (x y : Λ → ℂ) : Λ × Λ → ℂ := fun ab => x ab.1 * y ab.2

/-- The coefficient of a vector on a basis vector. -/
def coef (b : ι → Λ → ℂ) (τ : ι) (v : Λ → ℂ) : ℂ := star (b τ) ⬝ᵥ v

/-- **An orthonormal basis of the regular range in which the product is pointwise.** -/
structure PointBasis (mul : Matrix Λ (Λ × Λ) ℂ) (unit : Λ → ℂ) (b : ι → Λ → ℂ) : Prop where
  orth : ∀ σ τ, star (b σ) ⬝ᵥ b τ = if σ = τ then 1 else 0
  span : ∀ v : Λ → ℂ, v = ∑ τ, coef b τ v • b τ
  mul : ∀ σ τ, mul *ᵥ kv (b σ) (b τ) = if σ = τ then b σ else 0
  unit : unit = ∑ τ, b τ

section Ops

variable (mul : Matrix Λ (Λ × Λ) ℂ) (unit : Λ → ℂ)

/-- `π = m (I ⊗ α)`. -/
def cPi (α : Matrix Λ Λ ℂ) : Matrix Λ (Λ × Λ) ℂ := Matrix.of fun i ab => ∑ t, mul i (ab.1, t) * α t ab.2

/-- The resolution `Π = π^* π`. -/
def cRes (α : Matrix Λ Λ ℂ) : Matrix (Λ × Λ) (Λ × Λ) ℂ := (cPi mul α)ᴴ * cPi mul α

/-- The resolution read through a twist `B`: `(1 ⊗ B)^* Π (1 ⊗ B)`. -/
def cConjRes (α B : Matrix Λ Λ ℂ) : Matrix (Λ × Λ) (Λ × Λ) ℂ :=
  ((1 : Matrix Λ Λ ℂ) ⊗ₖ B)ᴴ * cRes mul α * ((1 : Matrix Λ Λ ℂ) ⊗ₖ B)

/-- The left factor multiplied in: `(m ⊗ I)(I ⊗ X)`. -/
def cLeftExtend {V Y : Type} (X : Matrix (Λ × V) (Λ × Y) ℂ) : Matrix (Λ × V) ((Λ × Λ) × Y) ℂ :=
  Matrix.of fun p q => ∑ t, mul p.1 (q.1.1, t) * X (t, p.2) (q.1.2, q.2)

/-- A map on `R ⊗ R ⊗ Y` read at the unit in the first factor. -/
def cAtUnit {V Y : Type} (Z : Matrix (Λ × V) ((Λ × Λ) × Y) ℂ) : Matrix (Λ × V) (Λ × Y) ℂ :=
  Matrix.of fun p q => ∑ u, unit u * Z p ((u, q.1), q.2)

/-- **The component of a map on the line of a list read through a twist**, at the unit. -/
def cTwPart {V Y : Type} [Fintype Y] [DecidableEq Y] (α B : Matrix Λ Λ ℂ) (X : Matrix (Λ × V) (Λ × Y) ℂ) :
    Matrix (Λ × V) (Λ × Y) ℂ :=
  cAtUnit unit (cLeftExtend mul X * (cConjRes mul α B ⊗ₖ (1 : Matrix Y Y ℂ)))

/-- Left multiplication by an element. -/
def cLeftMul (z : Λ → ℂ) : Matrix Λ Λ ℂ := Matrix.of fun i b => ∑ a, mul i (a, b) * z a

end Ops

section Basis

variable {mul : Matrix Λ (Λ × Λ) ℂ} {unit : Λ → ℂ} {b : ι → Λ → ℂ}

theorem coef_basis (pb : PointBasis mul unit b) (σ τ : ι) : coef b σ (b τ) = if σ = τ then 1 else 0 := pb.orth σ τ

theorem coef_add (σ : ι) (v w : Λ → ℂ) : coef b σ (v + w) = coef b σ v + coef b σ w := by
  simp [coef, dotProduct_add]

theorem coef_smul (σ : ι) (c : ℂ) (v : Λ → ℂ) : coef b σ (c • v) = c * coef b σ v := by
  simp [coef, dotProduct_smul]

theorem coef_sum {κ : Type} (S : Finset κ) (σ : ι) (v : κ → Λ → ℂ) :
    coef b σ (∑ j ∈ S, v j) = ∑ j ∈ S, coef b σ (v j) := by
  simp [coef, dotProduct_sum]

/-- The basis vectors are nonzero. -/
theorem basis_ne_zero (pb : PointBasis mul unit b) (τ : ι) : b τ ≠ 0 := by
  intro h
  have := pb.orth τ τ
  rw [h] at this
  simp at this

/-- **The completeness of the basis** read entrywise. -/
theorem sum_basis_star (pb : PointBasis mul unit b) (l l' : Λ) :
    ∑ τ, b τ l * star (b τ l') = if l = l' then 1 else 0 := by
  have h := congrFun (pb.span (Pi.single l' 1)) l
  simp only [coef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [Pi.single_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_eq_single l']
  · simp [mul_comm]
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

/-- **A vector vanishes when all its coefficients do.** -/
theorem eq_zero_of_coef (pb : PointBasis mul unit b) (v : Λ → ℂ) (h : ∀ τ, coef b τ v = 0) : v = 0 := by
  rw [pb.span v]
  simp [h]

/-- The product of two vectors: the pointwise product of their coefficients. -/
theorem mul_kv (pb : PointBasis mul unit b) (x y : Λ → ℂ) :
    mul *ᵥ kv x y = ∑ τ, (coef b τ x * coef b τ y) • b τ := by
  have hx := pb.span x
  have hy := pb.span y
  have hkv : kv x y = ∑ σ, ∑ τ, (coef b σ x * coef b τ y) • kv (b σ) (b τ) := by
    conv_lhs => rw [hx, hy]
    funext ab
    simp only [kv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [hkv, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, pb.mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ; simp [Ne.symm hτ]
  · simp

/-- The coefficient of a vector of `R ⊗ R` on a product of basis vectors. -/
def coef2 (b : ι → Λ → ℂ) (σ τ : ι) (z : Λ × Λ → ℂ) : ℂ := star (kv (b σ) (b τ)) ⬝ᵥ z

theorem coef2_kv_eq (σ τ : ι) (x y : Λ → ℂ) : coef2 b σ τ (kv x y) = coef b σ x * coef b τ y := by
  unfold coef2 coef kv
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul']
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem coef2_kv (pb : PointBasis mul unit b) (σ τ σ' τ' : ι) :
    coef2 b σ τ (kv (b σ') (b τ')) = if σ = σ' ∧ τ = τ' then 1 else 0 := by
  rw [coef2_kv_eq, coef_basis pb, coef_basis pb]
  by_cases h1 : σ = σ' <;> by_cases h2 : τ = τ' <;> simp [h1, h2]

/-- The coefficient on a product of basis vectors is read in two steps. -/
theorem coef2_eq_coef (σ τ : ι) (z : Λ × Λ → ℂ) :
    coef2 b σ τ z = coef b τ (fun c => coef b σ (fun a => z (a, c))) := by
  unfold coef2 coef kv
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **The products of basis vectors span `R ⊗ R`.** -/
theorem span2 (pb : PointBasis mul unit b) (z : Λ × Λ → ℂ) :
    z = ∑ σ, ∑ τ, coef2 b σ τ z • kv (b σ) (b τ) := by
  funext ⟨l, l'⟩
  have h1 : ∀ c, z (l, c) = ∑ σ, coef b σ (fun a => z (a, c)) * b σ l := fun c => by
    have := congrFun (pb.span (fun a => z (a, c))) l
    simpa [Finset.sum_apply] using this
  have h2 : ∀ σ, coef b σ (fun a => z (a, l')) = ∑ τ, coef b τ (fun c => coef b σ (fun a => z (a, c))) * b τ l' :=
    fun σ => by
      have := congrFun (pb.span (fun c => coef b σ (fun a => z (a, c)))) l'
      simpa [Finset.sum_apply] using this
  rw [h1 l']
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kv, coef2_eq_coef]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h2 σ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

/-- **A vector of `R ⊗ R` vanishes when all its coefficients do.** -/
theorem eq_zero_of_coef2 (pb : PointBasis mul unit b) (z : Λ × Λ → ℂ) (h : ∀ σ τ, coef2 b σ τ z = 0) : z = 0 := by
  rw [span2 pb z]
  simp [h]

/-- `star (A v) · w = star v · (A^* w)`. -/
theorem star_mulVec_dot {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (v : n → ℂ) (w : m → ℂ) :
    star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Aᴴ *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem cPi_kv (α : Matrix Λ Λ ℂ) (x y : Λ → ℂ) : cPi mul α *ᵥ kv x y = mul *ᵥ kv x (α *ᵥ y) := by
  funext i
  simp only [cPi, kv, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
  ring

variable {G : Type} {α : Matrix Λ Λ ℂ} {act : ι → ι} {ζ : ι → ℂ}

/-- **The line of a list**: the resolution keeps the products of basis vectors `b_σ ⊗ b_τ` with `σ = act τ` and kills
the others, when the slot action moves the basis by `act` up to phases. -/
theorem cRes_kv (pb : PointBasis mul unit b) (hα : ∀ τ, α *ᵥ b τ = ζ τ • b (act τ)) (hζ : ∀ τ, star (ζ τ) * ζ τ = 1)
    (hact : Function.Injective act) (σ τ : ι) :
    cRes mul α *ᵥ kv (b σ) (b τ) = if σ = act τ then kv (b σ) (b τ) else 0 := by
  have hpi : ∀ σ' τ', cPi mul α *ᵥ kv (b σ') (b τ') = if σ' = act τ' then ζ τ' • b σ' else 0 := by
    intro σ' τ'
    rw [cPi_kv, hα]
    have : kv (b σ') (ζ τ' • b (act τ')) = ζ τ' • kv (b σ') (b (act τ')) := by
      funext ab; simp [kv]; ring
    rw [this, Matrix.mulVec_smul, pb.mul]
    split_ifs <;> simp
  unfold cRes
  rw [← Matrix.mulVec_mulVec, hpi]
  split_ifs with h
  · rw [Matrix.mulVec_smul]
    refine eq_of_sub_eq_zero (eq_zero_of_coef2 pb _ fun σ' τ' => ?_)
    have hc : coef2 b σ' τ' ((cPi mul α)ᴴ *ᵥ b σ) = if σ' = act τ' ∧ σ' = σ then star (ζ τ') else 0 := by
      unfold coef2
      rw [← star_mulVec_dot, hpi]
      by_cases h1 : σ' = act τ'
      · rw [if_pos h1]
        have : star (ζ τ' • b σ') ⬝ᵥ b σ = star (ζ τ') * (star (b σ') ⬝ᵥ b σ) := by
          rw [star_smul, smul_dotProduct, smul_eq_mul]
        rw [this, pb.orth]
        by_cases h2 : σ' = σ <;> simp [h1, h2]
      · simp [h1]
    have hsub : coef2 b σ' τ' (ζ τ • ((cPi mul α)ᴴ *ᵥ b σ) - kv (b σ) (b τ)) =
        ζ τ * coef2 b σ' τ' ((cPi mul α)ᴴ *ᵥ b σ) - coef2 b σ' τ' (kv (b σ) (b τ)) := by
      simp [coef2, dotProduct_sub, dotProduct_smul]
    rw [hsub, hc, coef2_kv pb]
    by_cases h1 : σ' = σ
    · subst h1
      by_cases h2 : τ' = τ
      · subst h2
        simp only [h, and_self, ite_true]
        rw [sub_eq_zero, mul_comm]
        simpa [Complex.star_def] using hζ τ'
      · have : σ' ≠ act τ' := fun e => h2 (hact (e.symm.trans h))
        simp [this, h2]
    · simp [h1]
  · simp

theorem kron_one_kv (B : Matrix Λ Λ ℂ) (x y : Λ → ℂ) :
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ B) *ᵥ kv x y = kv x (B *ᵥ y) := by
  funext ⟨a, c⟩
  simp only [Matrix.mulVec, dotProduct, kv, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun a' _ h => by simp [Ne.symm h]) (by simp)]
  simp only [ite_true, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  ring

variable {B : Matrix Λ Λ ℂ} {tw : ι → ι} {ξ : ι → ℂ}

/-- The adjoint of a twist that moves the basis moves it back. -/
theorem adj_twist_basis (pb : PointBasis mul unit b) (hB : ∀ τ, B *ᵥ b τ = ξ τ • b (tw τ))
    (htw : Function.Injective tw) (τ : ι) : Bᴴ *ᵥ b (tw τ) = star (ξ τ) • b τ := by
  refine eq_of_sub_eq_zero (eq_zero_of_coef pb _ fun τ' => ?_)
  have h1 : coef b τ' (Bᴴ *ᵥ b (tw τ)) = if τ' = τ then star (ξ τ) else 0 := by
    unfold coef
    rw [← star_mulVec_dot, hB, star_smul, smul_dotProduct, smul_eq_mul, pb.orth]
    by_cases h : τ' = τ
    · subst h; simp
    · have : tw τ' ≠ tw τ := fun e => h (htw e)
      simp [h, this]
  have h2 : coef b τ' (Bᴴ *ᵥ b (tw τ) - star (ξ τ) • b τ) =
      coef b τ' (Bᴴ *ᵥ b (tw τ)) - star (ξ τ) * coef b τ' (b τ) := by
    simp [coef, dotProduct_sub, dotProduct_smul]
  rw [h2, h1, coef_basis pb]
  by_cases h : τ' = τ <;> simp [h]

/-- **The line of a list read through a twist**: the resolution read through `B` keeps `b_σ ⊗ b_τ` exactly when
`σ = act (tw τ)`. -/
theorem cConjRes_kv (pb : PointBasis mul unit b) (hα : ∀ τ, α *ᵥ b τ = ζ τ • b (act τ))
    (hζ : ∀ τ, star (ζ τ) * ζ τ = 1) (hact : Function.Injective act) (hB : ∀ τ, B *ᵥ b τ = ξ τ • b (tw τ))
    (hξ : ∀ τ, star (ξ τ) * ξ τ = 1) (htw : Function.Injective tw) (σ τ : ι) :
    cConjRes mul α B *ᵥ kv (b σ) (b τ) = if σ = act (tw τ) then kv (b σ) (b τ) else 0 := by
  unfold cConjRes
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_one_kv, hB]
  have hk : kv (b σ) (ξ τ • b (tw τ)) = ξ τ • kv (b σ) (b (tw τ)) := by funext ab; simp [kv]; ring
  rw [hk, Matrix.mulVec_smul, cRes_kv pb hα hζ hact]
  split_ifs with h
  · rw [Matrix.mulVec_smul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, kron_one_kv,
      adj_twist_basis pb hB htw]
    have : kv (b σ) (star (ξ τ) • b τ) = star (ξ τ) • kv (b σ) (b τ) := by funext ab; simp [kv]; ring
    rw [this, smul_smul, mul_comm, hξ, one_smul]
  · simp

end Basis

section Column

variable {mul : Matrix Λ (Λ × Λ) ℂ} {unit : Λ → ℂ} {b : ι → Λ → ℂ} {V Y : Type} [Fintype V] [DecidableEq V]
  [Fintype Y] [DecidableEq Y]

/-- The vector `w ⊗ e_y` of `R ⊗ Y`. -/
def ev (w : Λ → ℂ) (y : Y) : Λ × Y → ℂ := fun p => w p.1 * if p.2 = y then 1 else 0

theorem cAtUnit_mulVec (Z : Matrix (Λ × V) ((Λ × Λ) × Y) ℂ) (W : Λ × Y → ℂ) :
    cAtUnit unit Z *ᵥ W = Z *ᵥ (fun q => unit q.1.1 * W (q.1.2, q.2)) := by
  funext p
  simp only [cAtUnit, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem kron_one_mulVec_gen {m n : Type} [Fintype n] (P : Matrix m n ℂ) (z : n → ℂ) (y : Y) :
    (P ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ (fun q => z q.1 * if q.2 = y then 1 else 0) =
      fun q => (P *ᵥ z) q.1 * if q.2 = y then 1 else 0 := by
  funext ⟨a, y'⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single y]
  · by_cases h : y' = y <;> simp [h]
  · intro j _ hj; simp [hj]
  · simp

theorem kron_one_mulVec_ev (P : Matrix (Λ × Λ) (Λ × Λ) ℂ) (z : Λ × Λ → ℂ) (y : Y) :
    (P ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ (fun q => z q.1 * if q.2 = y then 1 else 0) =
      fun q => (P *ᵥ z) q.1 * if q.2 = y then 1 else 0 :=
  kron_one_mulVec_gen P z y

theorem cLeftExtend_mulVec (X : Matrix (Λ × V) (Λ × Y) ℂ) (x w : Λ → ℂ) (y : Y) :
    cLeftExtend mul X *ᵥ (fun q => kv x w q.1 * if q.2 = y then 1 else 0) =
      fun p => (mul *ᵥ kv x (fun t => (X *ᵥ ev w y) (t, p.2))) p.1 := by
  funext p
  simp only [cLeftExtend, ev, kv, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

theorem cLeftMul_mulVec (z w : Λ → ℂ) : cLeftMul mul z *ᵥ w = mul *ᵥ kv z w := by
  funext i
  simp only [cLeftMul, kv, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem kron_one_mulVec_ev' (P : Matrix Λ Λ ℂ) (w : Λ → ℂ) (y : Y) :
    (P ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ ev w y = ev (P *ᵥ w) y :=
  kron_one_mulVec_gen P w y

/-- **A matrix on `R ⊗ Y` vanishes exactly when it kills every `b_τ ⊗ e_y`.** -/
theorem matrix_ne_zero_iff (pb : PointBasis mul unit b) (M : Matrix (Λ × V) (Λ × Y) ℂ) :
    M ≠ 0 ↔ ∃ τ y, M *ᵥ ev (b τ) y ≠ 0 := by
  constructor
  · intro hM
    by_contra hcon
    push_neg at hcon
    apply hM
    ext p ⟨l, y⟩
    have hl : (Pi.single (l, y) 1 : Λ × Y → ℂ) = ∑ τ, coef b τ (Pi.single l 1) • ev (b τ) y := by
      have hs := pb.span (Pi.single l 1)
      funext ⟨l', y'⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ev]
      have := congrFun hs l'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      by_cases hy : y' = y
      · subst hy
        simp only [ite_true, mul_one, ← this]
        by_cases hll : l' = l
        · subst hll; simp
        · simp [Pi.single_apply, hll]
      · simp [hy]
    have := congrFun (congrArg (M *ᵥ ·) hl) p
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hcon, smul_zero, Finset.sum_const_zero] at this
    rw [Matrix.mulVec_single_one] at this
    simpa using this
  · rintro ⟨τ, y, h⟩ hM
    rw [hM, Matrix.zero_mulVec] at h
    exact h rfl

variable {α : Matrix Λ Λ ℂ} {act : ι → ι} {ζ : ι → ℂ} {B : Matrix Λ Λ ℂ} {tw : ι → ι} {ξ : ι → ℂ}

/-- **The component on the line of a list, applied to a basis vector**: `b_(act (tw q))` beside the component of
`X b_q` on it. -/
theorem cTwPart_mulVec (pb : PointBasis mul unit b) (hα : ∀ τ, α *ᵥ b τ = ζ τ • b (act τ))
    (hζ : ∀ τ, star (ζ τ) * ζ τ = 1) (hact : Function.Injective act) (hB : ∀ τ, B *ᵥ b τ = ξ τ • b (tw τ))
    (hξ : ∀ τ, star (ξ τ) * ξ τ = 1) (htw : Function.Injective tw) (X : Matrix (Λ × V) (Λ × Y) ℂ) (q : ι) (y : Y) :
    cTwPart mul unit α B X *ᵥ ev (b q) y =
      fun p => coef b (act (tw q)) (fun t => (X *ᵥ ev (b q) y) (t, p.2)) * b (act (tw q)) p.1 := by
  unfold cTwPart
  rw [cAtUnit_mulVec, ← Matrix.mulVec_mulVec]
  have hW : (fun q' : (Λ × Λ) × Y => unit q'.1.1 * ev (b q) y (q'.1.2, q'.2)) =
      fun q' => kv unit (b q) q'.1 * if q'.2 = y then 1 else 0 := by
    funext q'; simp [ev, kv, mul_assoc]
  rw [hW, kron_one_mulVec_ev]
  have hu : kv unit (b q) = ∑ σ, kv (b σ) (b q) := by
    rw [pb.unit]; funext ab; simp [kv, Finset.sum_apply, Finset.sum_mul]
  have hres : cConjRes mul α B *ᵥ kv unit (b q) = kv (b (act (tw q))) (b q) := by
    rw [hu, Matrix.mulVec_sum]
    simp_rw [cConjRes_kv pb hα hζ hact hB hξ htw]
    rw [Finset.sum_ite_eq']
    simp
  rw [hres, cLeftExtend_mulVec]
  funext p
  rw [mul_kv pb]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (act (tw q))]
  · rw [coef_basis pb]; simp
  · intro τ _ hτ; rw [coef_basis pb]; simp [hτ]
  · simp

/-- **The column criterion**: the component on the line of the list, read through the twist, has a nonzero column at
the left multiplication by `b_c` exactly when, for some coordinate `y` of the input and some coordinate `v` of `V`,
the component of `X (b_c ⊗ e_y)` at `v` on `b_(act (tw c))` is nonzero. -/
theorem cTwPart_column_ne_zero_iff (pb : PointBasis mul unit b) (hα : ∀ τ, α *ᵥ b τ = ζ τ • b (act τ))
    (hζ : ∀ τ, star (ζ τ) * ζ τ = 1) (hact : Function.Injective act) (hB : ∀ τ, B *ᵥ b τ = ξ τ • b (tw τ))
    (hξ : ∀ τ, star (ξ τ) * ξ τ = 1) (htw : Function.Injective tw) (X : Matrix (Λ × V) (Λ × Y) ℂ) (c : ι) :
    cTwPart mul unit α B X * (cLeftMul mul (b c) ⊗ₖ (1 : Matrix Y Y ℂ)) ≠ 0 ↔
      ∃ y v, coef b (act (tw c)) (fun t => (X *ᵥ ev (b c) y) (t, v)) ≠ 0 := by
  rw [matrix_ne_zero_iff pb]
  have key : ∀ τ y, (cTwPart mul unit α B X * (cLeftMul mul (b c) ⊗ₖ (1 : Matrix Y Y ℂ))) *ᵥ ev (b τ) y =
      (if c = τ then (1 : ℂ) else 0) • (cTwPart mul unit α B X *ᵥ ev (b c) y) := by
    intro τ y
    rw [← Matrix.mulVec_mulVec, kron_one_mulVec_ev', cLeftMul_mulVec, mul_kv pb]
    have : (∑ σ, (coef b σ (b c) * coef b σ (b τ)) • b σ) = (if c = τ then (1 : ℂ) else 0) • b c := by
      rw [Finset.sum_eq_single c]
      · rw [coef_basis pb, coef_basis pb]; by_cases h : c = τ <;> simp [h]
      · intro σ _ hσ; rw [coef_basis pb]; simp [hσ]
      · simp
    rw [this]
    have hev : ev ((if c = τ then (1 : ℂ) else 0) • b c) y = (if c = τ then (1 : ℂ) else 0) • ev (b c) y := by
      funext p; simp [ev, mul_assoc]
    rw [hev, Matrix.mulVec_smul]
  simp_rw [key]
  constructor
  · rintro ⟨τ, y, h⟩
    by_cases hc : c = τ
    · rw [if_pos hc, one_smul, cTwPart_mulVec pb hα hζ hact hB hξ htw] at h
      by_contra hcon
      push_neg at hcon
      apply h
      funext p
      simp [hcon y p.2]
    · simp [hc] at h
  · rintro ⟨y, v, h⟩
    refine ⟨c, y, ?_⟩
    rw [if_pos rfl, one_smul, cTwPart_mulVec pb hα hζ hact hB hξ htw]
    intro h0
    obtain ⟨l, hl⟩ : ∃ l, b (act (tw c)) l ≠ 0 := by
      by_contra hne; push_neg at hne
      exact basis_ne_zero pb _ (funext hne)
    have := congrFun h0 (l, v)
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact h h1
    · exact hl h1

end Column

end SymPlGH.Paper.LeafF8.Column
