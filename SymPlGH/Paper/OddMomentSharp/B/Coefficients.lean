module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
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
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# The coefficients of a list of representatives

The linear algebra of Step 2 of the proof of Theorem 43.9. A wire `Z`, with a basis indexed by `ιZ`, passes the
strings of the colour wire: for a string with basis `X` the passage is a matrix `c : (X × ιZ) × (ιZ × X)`, a map
`Z ⊗ X → X ⊗ Z`. A map `A : X → Y` between strings *commutes with the passages* if `c_Y (1 ⊗ A) = (A ⊗ 1) c_X`
(`Passes`). The family of Section 43 consists of the class maps with this property.

For a vector `v` on a string, `rpass c v = (v^* ⊗ 1) c (1 ⊗ v) / ⟨v, v⟩` is its restricted passage, a map of `Z`.
If the projection `v v^*` commutes with the passage, then `c (ζ ⊗ v) = v ⊗ rpass c v ζ` (`passage_col`).

**The coefficient.** If `r` is a unit vector and `v` a nonzero vector whose projections commute with the passages,
and the two have the same restricted passage, then the coefficient `v r^*`, which maps `r` to `v`, commutes with
the passages (`coefficient_passes`).

The normalisation `nrmVec v = v / ‖v‖` (`star_nrmVec_dotProduct`) is the one by which the representatives are
listed; it keeps the restricted passage (`rpass_nrmVec`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace SymPlGH.Paper.OddMomentSharp

open Matrix
open scoped Kronecker

variable {ιZ : Type*} [Fintype ιZ] [DecidableEq ιZ]
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A map `A` from the string `X` to the string `Y` **commutes with the passages** `cX`, `cY` of the wire `Z`
through the two strings: `cY (1_Z ⊗ A) = (A ⊗ 1_Z) cX`. -/
def Passes (cX : Matrix (X × ιZ) (ιZ × X) ℂ) (cY : Matrix (Y × ιZ) (ιZ × Y) ℂ) (A : Matrix Y X ℂ) : Prop :=
  cY * ((1 : Matrix ιZ ιZ ℂ) ⊗ₖ A) = (A ⊗ₖ (1 : Matrix ιZ ιZ ℂ)) * cX

/-- The restricted passage `(v^* ⊗ 1) c (1 ⊗ v)` of a vector `v`, before normalisation. -/
def rpassRaw (c : Matrix (X × ιZ) (ιZ × X) ℂ) (v : X → ℂ) : Matrix ιZ ιZ ℂ :=
  fun z z₀ => ∑ x, (∑ y, star (v y) * c (y, z) (z₀, x)) * v x

/-- The **restricted passage** `(v^* ⊗ 1) c (1 ⊗ v) / ⟨v, v⟩` of a vector `v` on a string: the restricted passage of
the normalised vector. -/
def rpass (c : Matrix (X × ιZ) (ιZ × X) ℂ) (v : X → ℂ) : Matrix ιZ ιZ ℂ :=
  (star v ⬝ᵥ v)⁻¹ • rpassRaw c v

omit [Fintype ιZ] [DecidableEq ιZ] in
theorem star_dotProduct_self_eq (v : X → ℂ) : star v ⬝ᵥ v = ((∑ x, Complex.normSq (v x) : ℝ) : ℂ) := by
  unfold dotProduct
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

omit [Fintype ιZ] [DecidableEq ιZ] in
theorem normSq_sum_pos {v : X → ℂ} (hv : v ≠ 0) : 0 < ∑ x, Complex.normSq (v x) := by
  have hnn : ∀ x ∈ Finset.univ, 0 ≤ Complex.normSq (v x) := fun x _ => Complex.normSq_nonneg _
  rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hv
    funext x
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm x (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.1 this

omit [Fintype ιZ] [DecidableEq ιZ] in
/-- A nonzero vector has `⟨v, v⟩ ≠ 0`. -/
theorem star_dotProduct_self_ne_zero {v : X → ℂ} (hv : v ≠ 0) : star v ⬝ᵥ v ≠ 0 := by
  rw [star_dotProduct_self_eq]
  exact Complex.ofReal_ne_zero.2 (normSq_sum_pos hv).ne'

/-- The entries of the commutation with the passages. -/
theorem passes_iff [DecidableEq X] [DecidableEq Y] (cX : Matrix (X × ιZ) (ιZ × X) ℂ)
    (cY : Matrix (Y × ιZ) (ιZ × Y) ℂ) (A : Matrix Y X ℂ) :
    Passes cX cY A ↔ ∀ y z z₀ x, ∑ y', cY (y, z) (z₀, y') * A y' x = ∑ x', A y x' * cX (x', z) (z₀, x) := by
  unfold Passes
  constructor
  · intro h y z z₀ x
    have := congrFun (congrFun h (y, z)) (z₀, x)
    simp only [Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Matrix.one_apply] at this
    simpa [Finset.sum_ite_eq', Finset.sum_ite_eq] using this
  · intro h
    ext ⟨y, z⟩ ⟨z₀, x⟩
    simp only [Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simpa [Finset.sum_ite_eq', Finset.sum_ite_eq] using h y z z₀ x

omit [Fintype ιZ] [DecidableEq ιZ] in
/-- The restricted passage summed the other way. -/
theorem rpassRaw_eq_sum (c : Matrix (X × ιZ) (ιZ × X) ℂ) (v : X → ℂ) (z z₀ : ιZ) :
    rpassRaw c v z z₀ = ∑ y, star (v y) * ∑ x, c (y, z) (z₀, x) * v x := by
  unfold rpassRaw
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The passage of `Z` through a vector**: if `v v^*` commutes with the passage, then
`⟨v, v⟩ c (ζ ⊗ v) = v ⊗ (v^* ⊗ 1) c (1 ⊗ v) ζ`. -/
theorem passage_col [DecidableEq X] {c : Matrix (X × ιZ) (ιZ × X) ℂ} {v : X → ℂ}
    (hv : Passes c c (vecMulVec v (star v))) (y : X) (z z₀ : ιZ) :
    (star v ⬝ᵥ v) * ∑ x, c (y, z) (z₀, x) * v x = v y * rpassRaw c v z z₀ := by
  rw [passes_iff] at hv
  have h : ∀ x, (∑ y', c (y, z) (z₀, y') * v y') * star (v x) =
      v y * ∑ x', star (v x') * c (x', z) (z₀, x) := by
    intro x
    have := hv y z z₀ x
    simp only [vecMulVec_apply, Pi.star_apply] at this
    rw [Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun _ _ => by ring).trans (this.trans ?_)
    exact Finset.sum_congr rfl fun _ _ => by ring
  set col := ∑ x, c (y, z) (z₀, x) * v x with hcol
  have e : (star v ⬝ᵥ v) * col = ∑ x, (col * star (v x)) * v x := by
    unfold dotProduct
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by simp only [Pi.star_apply]; ring
  rw [e]
  unfold rpassRaw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h x, mul_assoc]

/-- **The passage of `Z` through a vector, from the other side**: if `r r^*` commutes with the passage, then
`⟨r, r⟩ (r^* ⊗ 1) c = (r^* ⊗ 1) c (1 ⊗ r) ⊗ r^*`. -/
theorem passage_row [DecidableEq X] {c : Matrix (X × ιZ) (ιZ × X) ℂ} {r : X → ℂ}
    (hr : Passes c c (vecMulVec r (star r))) (z z₀ : ιZ) (x : X) :
    (star r ⬝ᵥ r) * ∑ y, star (r y) * c (y, z) (z₀, x) = star (r x) * rpassRaw c r z z₀ := by
  rw [passes_iff] at hr
  have h : ∀ y, star (r y) * ((∑ y', c (y, z) (z₀, y') * r y') * star (r x)) =
      star (r y) * (r y * ∑ x', star (r x') * c (x', z) (z₀, x)) := by
    intro y
    congr 1
    have := hr y z z₀ x
    simp only [vecMulVec_apply, Pi.star_apply] at this
    rw [Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun _ _ => by ring).trans (this.trans ?_)
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [rpassRaw_eq_sum]
  unfold dotProduct
  simp only [Pi.star_apply]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := h y
  calc star (r y) * r y * ∑ y_1, star (r y_1) * c (y_1, z) (z₀, x)
      = star (r y) * (r y * ∑ x', star (r x') * c (x', z) (z₀, x)) := by ring
    _ = star (r y) * ((∑ y', c (y, z) (z₀, y') * r y') * star (r x)) := this.symm
    _ = star (r x) * (star (r y) * ∑ x_1, c (y, z) (z₀, x_1) * r x_1) := by ring

omit [Fintype ιZ] [DecidableEq ιZ] [Fintype Y] in
/-- **The coefficient `v r^*` maps `r` to `v`** for a unit vector `r`. -/
theorem vecMulVec_mulVec_unit {v : Y → ℂ} {r : X → ℂ} (hr : star r ⬝ᵥ r = 1) :
    vecMulVec v (star r) *ᵥ r = v := by
  ext y
  simp only [mulVec, dotProduct, vecMulVec_apply]
  have : ∑ x, v y * star r x * r x = v y * ∑ x, star r x * r x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  change v y * (star r ⬝ᵥ r) = v y
  rw [hr, mul_one]

/-- **The coefficient commutes with the passages.** Let `r` be a unit vector on the string `X` and `v` a nonzero
vector on the string `Y`, whose projections `r r^*` and `v v^*` commute with the passages, and with the same
restricted passage. Then the coefficient `v r^*` commutes with the passages. -/
theorem coefficient_passes [DecidableEq X] [DecidableEq Y] {cX : Matrix (X × ιZ) (ιZ × X) ℂ}
    {cY : Matrix (Y × ιZ) (ιZ × Y) ℂ} {r : X → ℂ} {v : Y → ℂ} (hr : Passes cX cX (vecMulVec r (star r)))
    (hv : Passes cY cY (vecMulVec v (star v))) (hr1 : star r ⬝ᵥ r = 1) (hv0 : v ≠ 0)
    (hkey : rpass cY v = rpass cX r) : Passes cX cY (vecMulVec v (star r)) := by
  have hn : star v ⬝ᵥ v ≠ 0 := star_dotProduct_self_ne_zero hv0
  rw [passes_iff]
  intro y z z₀ x
  simp only [vecMulVec_apply, Pi.star_apply]
  have hcol := passage_col hv y z z₀
  have hrow := passage_row hr z z₀ x
  rw [hr1, one_mul] at hrow
  have hk := congrFun (congrFun hkey z) z₀
  unfold rpass at hk
  rw [hr1, inv_one, one_smul] at hk
  simp only [Matrix.smul_apply, smul_eq_mul] at hk
  have hcol' : ∑ x', cY (y, z) (z₀, x') * v x' = v y * rpassRaw cX r z z₀ := by
    rw [← hk, ← mul_assoc, mul_comm (v y), mul_assoc, ← hcol, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have e1 : ∑ y', cY (y, z) (z₀, y') * (v y' * star (r x)) = (∑ x', cY (y, z) (z₀, x') * v x') * star (r x) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ x', v y * star (r x') * cX (x', z) (z₀, x) = v y * ∑ x', star (r x') * cX (x', z) (z₀, x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2, hcol', hrow]
  ring

/-! ### Normalisation -/

omit [Fintype ιZ] [DecidableEq ιZ] in
/-- The length `‖v‖ = (∑ |v_x|²)^(1/2)` of a vector. -/
def vecNorm (v : X → ℂ) : ℝ := Real.sqrt (∑ x, Complex.normSq (v x))

omit [Fintype ιZ] [DecidableEq ιZ] in
/-- The normalised vector `v / ‖v‖`. -/
def nrmVec (v : X → ℂ) : X → ℂ := ((vecNorm v)⁻¹ : ℂ) • v

omit [Fintype ιZ] [DecidableEq ιZ] in
theorem star_smul_dotProduct (a : ℂ) (v : X → ℂ) :
    star (a • v) ⬝ᵥ (a • v) = (star a * a) * (star v ⬝ᵥ v) := by
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  ring

omit [Fintype ιZ] [DecidableEq ιZ] in
/-- **A normalised nonzero vector is a unit vector.** -/
theorem star_nrmVec_dotProduct {v : X → ℂ} (hv : v ≠ 0) : star (nrmVec v) ⬝ᵥ nrmVec v = 1 := by
  have hs := normSq_sum_pos hv
  unfold nrmVec
  rw [star_smul_dotProduct, star_dotProduct_self_eq]
  have hsq : vecNorm v ^ 2 = ∑ x, Complex.normSq (v x) := Real.sq_sqrt hs.le
  have hpos : vecNorm v ≠ 0 := by
    intro h; rw [h] at hsq; simp at hsq; linarith
  rw [← hsq]
  have : star ((vecNorm v : ℂ)⁻¹) = ((vecNorm v : ℂ)⁻¹) := by
    rw [star_inv₀]; exact congrArg _ (Complex.conj_ofReal _)
  rw [this]
  push_cast
  have hc : (vecNorm v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos
  field_simp

omit [Fintype ιZ] [DecidableEq ιZ] in
theorem nrmVec_ne_zero {v : X → ℂ} (hv : v ≠ 0) : nrmVec v ≠ 0 := by
  intro h
  have := star_nrmVec_dotProduct hv
  rw [h] at this
  simp at this

omit [Fintype ιZ] [DecidableEq ιZ] in
/-- A nonzero multiple keeps the restricted passage. -/
theorem rpass_smul (c : Matrix (X × ιZ) (ιZ × X) ℂ) (v : X → ℂ) {a : ℂ} (ha : a ≠ 0) :
    rpass c (a • v) = rpass c v := by
  unfold rpass
  rw [star_smul_dotProduct]
  have hraw : rpassRaw c (a • v) = (star a * a) • rpassRaw c v := by
    ext z z₀
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [rpassRaw, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hraw, smul_smul]
  have hsa : star a * a ≠ 0 := mul_ne_zero (star_ne_zero.2 ha) ha
  by_cases h0 : star v ⬝ᵥ v = 0
  · rw [h0]; simp
  · congr 1
    rw [mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hsa, one_mul]

omit [Fintype ιZ] [DecidableEq ιZ] in
/-- **Normalisation keeps the restricted passage.** -/
theorem rpass_nrmVec (c : Matrix (X × ιZ) (ιZ × X) ℂ) {v : X → ℂ} (hv : v ≠ 0) :
    rpass c (nrmVec v) = rpass c v := by
  unfold nrmVec
  refine rpass_smul c v ?_
  intro h
  apply nrmVec_ne_zero hv
  unfold nrmVec
  rw [h, zero_smul]

/-- A multiple of a projection that commutes with the passages commutes with them. -/
theorem passes_smul_proj [DecidableEq X] {c : Matrix (X × ιZ) (ιZ × X) ℂ} {v : X → ℂ} (a : ℂ)
    (hv : Passes c c (vecMulVec v (star v))) : Passes c c (vecMulVec (a • v) (star (a • v))) := by
  have : vecMulVec (a • v) (star (a • v)) = (a * star a) • vecMulVec v (star v) := by
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul', Matrix.smul_apply]
    ring
  unfold Passes at hv ⊢
  rw [this, kronecker_smul, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, hv]

end SymPlGH.Paper.OddMomentSharp
