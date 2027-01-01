module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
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
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Characters selected by bounded squares

Lemma 13.33, character lemma. Let `B` be a commutative complex star
algebra and `P` a cone in `B` containing `1`, closed under sums, nonnegative real
scaling and products, containing every `star b * b`, and *bounded*: for every
`b` some real multiple of `1` minus `star b * b` lies in `P`. A *state* is a
unital complex-linear functional with real nonnegative values on `P`.

`exists_character` gives, for every `b` with a state that is positive on
`star b * b`, a unital star homomorphism `B → ℂ` nonnegative on `P` and nonzero
at `b`. With a faithful state these characters separate the points of `B`
(`characters_separate`).

The proof follows the text: the states form a compact convex set in the
product topology, the maximizers of the value at `star b * b` form a closed
extreme subset, and every extreme state is multiplicative by the splitting
`x ↦ φ ((M ± h) x) / (M ± φ h)`. The text selects the extreme state by nested
maximization along a countable real spanning list. Here Krein–Milman on the
compact face replaces that selection, so no countability hypothesis is needed.
-/

@[expose] public section

noncomputable section

open Set Complex ComplexStarModule
open scoped ComplexOrder

namespace SymPlGH.Tensor.Opening

variable (B : Type*) [CommRing B] [StarRing B] [Algebra ℂ B]

/-- The cone of sums of squares of Lemma 13.33, axiomatized by the properties
the character lemma uses. -/
structure SquareCone where
  /-- The elements of the cone. -/
  carrier : Set B
  one_mem : (1 : B) ∈ carrier
  add_mem : ∀ {p q : B}, p ∈ carrier → q ∈ carrier → p + q ∈ carrier
  smul_mem : ∀ {r : ℝ}, 0 ≤ r → ∀ {p : B}, p ∈ carrier → (r : ℂ) • p ∈ carrier
  mul_mem : ∀ {p q : B}, p ∈ carrier → q ∈ carrier → p * q ∈ carrier
  star_mul_self_mem : ∀ b : B, star b * b ∈ carrier
  /-- Bounded squares: `M 1 - b* b` is in the cone for some real `M`. -/
  bounded : ∀ b : B, ∃ M : ℝ, (M : ℂ) • (1 : B) - star b * b ∈ carrier

variable {B}

namespace SquareCone

variable (P : SquareCone B)

/-- A state: a unital complex-linear functional, real and nonnegative on the
cone Lemma 13.33. -/
structure IsState (φ : B → ℂ) : Prop where
  map_add : ∀ x y : B, φ (x + y) = φ x + φ y
  map_smul : ∀ (c : ℂ) (x : B), φ (c • x) = c * φ x
  map_one : φ 1 = 1
  re_nonneg : ∀ p ∈ P.carrier, 0 ≤ (φ p).re
  im_eq_zero : ∀ p ∈ P.carrier, (φ p).im = 0

/-- The set of states. -/
def states : Set (B → ℂ) := {φ | P.IsState φ}

variable {P}

namespace IsState

variable {φ : B → ℂ} (hφ : P.IsState φ)
include hφ

/-- A linear functional on the algebra sends zero to zero. -/
theorem map_zero : φ 0 = 0 := by
  simpa using hφ.map_smul 0 0

/-- A linear functional on the algebra commutes with negation. -/
theorem map_neg (x : B) : φ (-x) = -φ x := by
  simpa using hφ.map_smul (-1) x

/-- A linear functional on the algebra commutes with subtraction. -/
theorem map_sub (x y : B) : φ (x - y) = φ x - φ y := by
  rw [sub_eq_add_neg, hφ.map_add, hφ.map_neg, sub_eq_add_neg]

/-- A character sends scalar multiples of the unit to the scalar. -/
theorem map_scalar (c : ℂ) : φ (c • (1 : B)) = c := by
  rw [hφ.map_smul, hφ.map_one, mul_one]

/-- A self-adjoint element between `-M` and `M` in the cone order has a real
value of absolute value at most `M`. -/
theorem bound_of_mem {h : B} {M : ℝ} (hp : (M : ℂ) • (1 : B) + h ∈ P.carrier)
    (hm : (M : ℂ) • (1 : B) - h ∈ P.carrier) :
    (φ h).im = 0 ∧ |(φ h).re| ≤ M := by
  have e1 := hφ.re_nonneg _ hp
  have e2 := hφ.re_nonneg _ hm
  have e3 := hφ.im_eq_zero _ hm
  rw [hφ.map_add, hφ.map_scalar] at e1
  rw [hφ.map_sub, hφ.map_scalar] at e2 e3
  simp only [add_re, sub_re, sub_im, ofReal_re, ofReal_im] at e1 e2 e3
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

end IsState

variable [StarModule ℂ B]

/-- Every self-adjoint element is order bounded by a positive multiple of `1`
(Lemma 13.33, from bounded squares). -/
theorem exists_order_bound {h : B} (hh : star h = h) :
    ∃ M : ℝ, 0 < M ∧ (M : ℂ) • (1 : B) + h ∈ P.carrier ∧
      (M : ℂ) • (1 : B) - h ∈ P.carrier := by
  obtain ⟨M₀, hM₀⟩ := P.bounded h
  rw [hh] at hM₀
  set M : ℝ := |M₀| + 1 with hMdef
  have hMpos : 0 < M := by positivity
  have hgap : 0 ≤ M ^ 2 - M₀ := by
    nlinarith [abs_nonneg M₀, le_abs_self M₀]
  have h1 := P.smul_mem hgap P.one_mem
  have hsq := P.add_mem h1 hM₀
  -- the two signs
  have key : ∀ s : ℂ, (s = 1 ∨ s = -1) → (M : ℂ) • (1 : B) + s • h ∈ P.carrier := by
    intro s hs
    have hstar : star ((M : ℂ) • (1 : B) + s • h) = (M : ℂ) • (1 : B) + s • h := by
      rcases hs with rfl | rfl <;>
        simp [star_add, star_smul, hh]
    have h3 := P.star_mul_self_mem ((M : ℂ) • (1 : B) + s • h)
    rw [hstar] at h3
    have h4 := P.add_mem h3 hsq
    have h5 := P.smul_mem (r := (2 * M)⁻¹) (by positivity) h4
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hX : ((M : ℂ) • (1 : B) + s • h) * ((M : ℂ) • (1 : B) + s • h) +
        ((((M ^ 2 - M₀ : ℝ)) : ℂ) • (1 : B) + ((M₀ : ℂ) • (1 : B) - h * h)) =
        (((2 * M : ℝ)) : ℂ) • ((M : ℂ) • (1 : B) + s • h) := by
      simp only [Algebra.smul_def, mul_one, ofReal_mul, ofReal_sub, ofReal_pow,
        ofReal_ofNat, map_mul, map_sub, map_pow, map_ofNat]
      have hc : algebraMap ℂ B s * algebraMap ℂ B s = 1 := by
        rw [← map_mul, hs2, map_one]
      linear_combination (h * h) * hc
    rw [hX, smul_smul, ← ofReal_mul, inv_mul_cancel₀ (by positivity), ofReal_one,
      one_smul] at h5
    exact h5
  exact ⟨M, hMpos, by simpa using key 1 (Or.inl rfl), by
    simpa [sub_eq_add_neg] using key (-1) (Or.inr rfl)⟩

/-- A state is real on self-adjoint elements. -/
theorem IsState.im_eq_zero_of_star {φ : B → ℂ} (hφ : P.IsState φ) {h : B}
    (hh : star h = h) : (φ h).im = 0 := by
  obtain ⟨M, -, hp, hm⟩ := P.exists_order_bound hh
  exact (hφ.bound_of_mem hp hm).1

/-- The values of all states at one element are uniformly bounded. -/
theorem exists_norm_bound (b : B) : ∃ C : ℝ, ∀ φ, P.IsState φ → ‖φ b‖ ≤ C := by
  have h1 : star (ℜ b : B) = ℜ b := (ℜ b).2
  have h2 : star (ℑ b : B) = ℑ b := (ℑ b).2
  obtain ⟨M₁, -, hp₁, hm₁⟩ := P.exists_order_bound h1
  obtain ⟨M₂, -, hp₂, hm₂⟩ := P.exists_order_bound h2
  refine ⟨M₁ + M₂, fun φ hφ => ?_⟩
  obtain ⟨i₁, r₁⟩ := hφ.bound_of_mem hp₁ hm₁
  obtain ⟨i₂, r₂⟩ := hφ.bound_of_mem hp₂ hm₂
  have e : φ b = φ (ℜ b) + I * φ (ℑ b) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart b]
    rw [hφ.map_add, hφ.map_smul]
  have n₁ : ‖φ (ℜ b)‖ = |(φ (ℜ b)).re| := (Complex.abs_re_eq_norm.2 i₁).symm
  have n₂ : ‖φ (ℑ b)‖ = |(φ (ℑ b)).re| := (Complex.abs_re_eq_norm.2 i₂).symm
  rw [e]
  calc ‖φ (ℜ b) + I * φ (ℑ b)‖ ≤ ‖φ (ℜ b)‖ + ‖I * φ (ℑ b)‖ := norm_add_le _ _
    _ = ‖φ (ℜ b)‖ + ‖φ (ℑ b)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ M₁ + M₂ := by rw [n₁, n₂]; linarith

omit [StarModule ℂ B] in
/-- The set of states is closed. -/
theorem isClosed_states : IsClosed P.states := by
  have e : P.states =
      (⋂ x : B, ⋂ y : B, {φ : B → ℂ | φ (x + y) = φ x + φ y}) ∩
      (⋂ c : ℂ, ⋂ x : B, {φ : B → ℂ | φ (c • x) = c * φ x}) ∩
      {φ : B → ℂ | φ 1 = 1} ∩
      (⋂ p ∈ P.carrier, {φ : B → ℂ | 0 ≤ (φ p).re}) ∩
      (⋂ p ∈ P.carrier, {φ : B → ℂ | (φ p).im = 0}) := by
    ext φ
    simp only [states, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨a, b, c, d, e⟩
      exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
    · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
      exact ⟨a, b, c, d, e⟩
  rw [e]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun c => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  · exact isClosed_eq (continuous_apply _) continuous_const
  · exact isClosed_biInter fun p _ =>
      isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply p))
  · exact isClosed_biInter fun p _ =>
      isClosed_eq (Complex.continuous_im.comp (continuous_apply p)) continuous_const

/-- The states form a compact set in the product topology. -/
theorem isCompact_states : IsCompact P.states := by
  choose C hC using fun b : B => P.exists_norm_bound b
  refine (isCompact_univ_pi fun b => isCompact_closedBall (0 : ℂ) (C b)).of_isClosed_subset
    P.isClosed_states fun φ hφ => ?_
  simp only [mem_pi, mem_univ, Metric.mem_closedBall, dist_zero_right, forall_const]
  exact fun b => hC b φ hφ

omit [StarModule ℂ B] in
/-- Multiplying by a cone element of positive value and renormalizing gives
a state. -/
theorem IsState.mulLeft {φ : B → ℂ} (hφ : P.IsState φ) {p : B} (hp : p ∈ P.carrier)
    (hpos : 0 < (φ p).re) : P.IsState fun x => φ (p * x) / φ p := by
  have hre : φ p = ((φ p).re : ℂ) := Complex.ext (by simp) (by simp [hφ.im_eq_zero p hp])
  have hne : φ p ≠ 0 := fun h => by simp [h] at hpos
  refine ⟨fun x y => ?_, fun c x => ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [mul_add, hφ.map_add, add_div]
  · rw [mul_smul_comm, hφ.map_smul, mul_div_assoc]
  · rw [mul_one, div_self hne]
  · rw [hre, Complex.div_ofReal_re]
    exact div_nonneg (hφ.re_nonneg _ (P.mul_mem hp hq)) hpos.le
  · rw [hre, Complex.div_ofReal_im, hφ.im_eq_zero _ (P.mul_mem hp hq), zero_div]

omit [StarModule ℂ B] in
/-- An extreme state factors through every splitting `p + p' = c 1` of a
positive multiple of the unit into cone elements with positive values. -/
theorem map_mul_of_extreme {φ : B → ℂ} (hφ : φ ∈ P.states.extremePoints ℝ)
    {p p' : B} {c : ℝ} (hp : p ∈ P.carrier) (hp' : p' ∈ P.carrier)
    (hsum : p + p' = (c : ℂ) • (1 : B)) (hu : 0 < (φ p).re) (hv : 0 < (φ p').re)
    (x : B) : φ (p * x) = φ p * φ x := by
  have hs : P.IsState φ := hφ.1
  have hre : φ p = ((φ p).re : ℂ) := Complex.ext (by simp) (by simp [hs.im_eq_zero p hp])
  have hre' : φ p' = ((φ p').re : ℂ) :=
    Complex.ext (by simp) (by simp [hs.im_eq_zero p' hp'])
  set u := (φ p).re
  set v := (φ p').re
  have hc : (u : ℂ) + v = c := by
    rw [← hre, ← hre', ← hs.map_add, hsum, hs.map_scalar]
  have hc' : u + v = c := by exact_mod_cast hc
  have hcpos : 0 < c := by linarith
  have hψ := hs.mulLeft hp hu
  have hψ' := hs.mulLeft hp' hv
  have hseg : φ ∈ openSegment ℝ (fun x => φ (p * x) / φ p) (fun x => φ (p' * x) / φ p') := by
    refine ⟨u / c, v / c, div_pos hu hcpos, div_pos hv hcpos, by
      rw [← add_div, hc', div_self hcpos.ne'], ?_⟩
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, real_smul]
    have hpy : φ (p * y) + φ (p' * y) = c * φ y := by
      rw [← hs.map_add, ← add_mul, hsum, smul_mul_assoc, one_mul, hs.map_smul]
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
    rw [hre, hre']
    push_cast
    field_simp
    linear_combination hpy
  have heq := hφ.2 hψ hψ' hseg
  have := congrFun heq x
  have hne : φ p ≠ 0 := by rw [hre]; exact_mod_cast hu.ne'
  rw [div_eq_iff hne] at this
  rw [this, mul_comm]

/-- An extreme state is multiplicative against self-adjoint elements. -/
theorem map_mul_selfAdjoint_of_extreme {φ : B → ℂ} (hφ : φ ∈ P.states.extremePoints ℝ)
    {h : B} (hh : star h = h) (x : B) : φ (h * x) = φ h * φ x := by
  have hs : P.IsState φ := hφ.1
  obtain ⟨M₀, hM₀, hp, hm⟩ := P.exists_order_bound hh
  obtain ⟨-, hb⟩ := hs.bound_of_mem hp hm
  have hp1 := P.add_mem hp P.one_mem
  have hm1 := P.add_mem hm P.one_mem
  have e1 : (M₀ : ℂ) • (1 : B) + h + 1 = ((M₀ + 1 : ℝ) : ℂ) • (1 : B) + h := by
    push_cast; rw [add_smul, one_smul]; abel
  have e2 : (M₀ : ℂ) • (1 : B) - h + 1 = ((M₀ + 1 : ℝ) : ℂ) • (1 : B) - h := by
    push_cast; rw [add_smul, one_smul]; abel
  rw [e1] at hp1
  rw [e2] at hm1
  have hval : ∀ s : ℂ, φ (((M₀ + 1 : ℝ) : ℂ) • (1 : B) + s • h) =
      ((M₀ + 1 : ℝ) : ℂ) + s * φ h := by
    intro s; rw [hs.map_add, hs.map_scalar, hs.map_smul]
  have hI := hs.im_eq_zero_of_star hh
  have hpos : 0 < (φ (((M₀ + 1 : ℝ) : ℂ) • (1 : B) + h)).re := by
    have := hval 1; rw [one_smul] at this
    rw [this]; simp only [one_mul, add_re, ofReal_re]
    linarith [neg_abs_le (φ h).re]
  have hneg : 0 < (φ (((M₀ + 1 : ℝ) : ℂ) • (1 : B) - h)).re := by
    have := hval (-1); rw [neg_one_smul, ← sub_eq_add_neg] at this
    rw [this]; simp only [neg_mul, one_mul, add_re, neg_re, ofReal_re]
    linarith [le_abs_self (φ h).re]
  have hsum : (((M₀ + 1 : ℝ) : ℂ) • (1 : B) + h) + (((M₀ + 1 : ℝ) : ℂ) • (1 : B) - h) =
      ((2 * (M₀ + 1) : ℝ) : ℂ) • (1 : B) := by
    rw [show ((2 * (M₀ + 1) : ℝ) : ℂ) = ((M₀ + 1 : ℝ) : ℂ) + ((M₀ + 1 : ℝ) : ℂ) by
      push_cast; ring, add_smul]
    abel
  have key := P.map_mul_of_extreme hφ hp1 hm1 hsum hpos hneg x
  rw [add_mul, smul_mul_assoc, one_mul, hs.map_add, hs.map_smul, hs.map_add,
    hs.map_scalar] at key
  linear_combination key

/-- An extreme state as a character: a unital star homomorphism. -/
def characterOfExtreme {φ : B → ℂ} (hφ : φ ∈ P.states.extremePoints ℝ) : B →⋆ₐ[ℂ] ℂ where
  toFun := φ
  map_one' := hφ.1.map_one
  map_mul' x y := by
    have hs : P.IsState φ := hφ.1
    have h1 : star (ℜ x : B) = ℜ x := (ℜ x).2
    have h2 : star (ℑ x : B) = ℑ x := (ℑ x).2
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
    conv_rhs => rw [← realPart_add_I_smul_imaginaryPart x]
    rw [add_mul, smul_mul_assoc, hs.map_add, hs.map_smul, hs.map_add, hs.map_smul,
      P.map_mul_selfAdjoint_of_extreme hφ h1, P.map_mul_selfAdjoint_of_extreme hφ h2]
    ring
  map_zero' := hφ.1.map_zero
  map_add' := hφ.1.map_add
  commutes' c := by
    show φ (algebraMap ℂ B c) = algebraMap ℂ ℂ c
    rw [Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one]
    exact hφ.1.map_scalar c
  map_star' x := by
    have hs : P.IsState φ := hφ.1
    have h1 : star (ℜ x : B) = ℜ x := (ℜ x).2
    have h2 : star (ℑ x : B) = ℑ x := (ℑ x).2
    have i1 := hs.im_eq_zero_of_star h1
    have i2 := hs.im_eq_zero_of_star h2
    have hx : star x = (ℜ x : B) - I • (ℑ x : B) := by
      conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
      rw [star_add, star_smul, h1, h2, Complex.star_def, Complex.conj_I, neg_smul,
        sub_eq_add_neg]
    show φ (star x) = star (φ x)
    rw [hx, hs.map_sub, hs.map_smul]
    conv_rhs => rw [← realPart_add_I_smul_imaginaryPart x]
    rw [hs.map_add, hs.map_smul]
    apply Complex.ext <;> simp [i1, i2]

omit [StarModule ℂ B] in
/-- A state takes nonnegative real values on every element of the positive cone. -/
theorem IsState.nonneg {φ : B → ℂ} (hφ : P.IsState φ) {p : B} (hp : p ∈ P.carrier) :
    0 ≤ φ p :=
  Complex.nonneg_iff.2 ⟨hφ.re_nonneg p hp, (hφ.im_eq_zero p hp).symm⟩

/-- **Character lemma** (Lemma 13.33). If some state is positive at
`star b * b`, a character nonnegative on the cone is nonzero at `b`. -/
theorem exists_character {τ : B → ℂ} (hτ : P.IsState τ) {b : B}
    (hb : 0 < (τ (star b * b)).re) :
    ∃ χ : B →⋆ₐ[ℂ] ℂ, (∀ p ∈ P.carrier, 0 ≤ χ p) ∧ χ b ≠ 0 := by
  set q := star b * b
  obtain ⟨φ₀, hφ₀, hmax⟩ := P.isCompact_states.exists_isMaxOn ⟨τ, hτ⟩
    ((Complex.continuous_re.comp (continuous_apply q)).continuousOn)
  set F : Set (B → ℂ) := P.states ∩ {φ | (φ₀ q).re ≤ (φ q).re}
  have hFc : IsCompact F := P.isCompact_states.of_isClosed_subset
    (P.isClosed_states.inter
      (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply q))))
    inter_subset_left
  have hFn : F.Nonempty := ⟨φ₀, hφ₀, show (φ₀ q).re ≤ (φ₀ q).re from le_rfl⟩
  have hext : IsExtreme ℝ P.states F := by
    refine ⟨inter_subset_left, fun x₁ hx₁ x₂ hx₂ z hz hseg => ⟨hx₁, ?_⟩⟩
    obtain ⟨a, c, ha, hc, hac, rfl⟩ := hseg
    have m₁ : (x₁ q).re ≤ (φ₀ q).re := hmax hx₁
    have m₂ : (x₂ q).re ≤ (φ₀ q).re := hmax hx₂
    have hz2 := hz.2
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, real_smul, add_re,
      re_ofReal_mul] at hz2 ⊢
    by_contra hlt
    have hlt' := not_le.1 hlt
    have h3 : (a + c) * (φ₀ q).re = (φ₀ q).re := by rw [hac, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left m₂ hc.le, mul_lt_mul_of_pos_left hlt' ha]
  obtain ⟨φ, hφF⟩ := hFc.extremePoints_nonempty hFn
  have hφ : φ ∈ P.states.extremePoints ℝ := hext.extremePoints_subset_extremePoints hφF
  refine ⟨P.characterOfExtreme hφ, fun p hp => hφ.1.nonneg hp, fun h0 => ?_⟩
  have hq : P.characterOfExtreme hφ q = 0 := by
    simp only [q, map_mul, map_star, h0, mul_zero]
  have hφq : (φ q).re ≤ 0 := by
    have : φ q = 0 := hq
    simp [this]
  have : (τ q).re ≤ (φ₀ q).re := hmax hτ
  have := (extremePoints_subset hφF).2
  simp only [mem_ofPred_eq] at this
  linarith

/-- With a faithful state the characters nonnegative on the cone separate the
points of `B` (Lemma 13.33). -/
theorem characters_separate {τ : B → ℂ} (hτ : P.IsState τ)
    (hfaith : ∀ b : B, b ≠ 0 → 0 < (τ (star b * b)).re) {x y : B} (hxy : x ≠ y) :
    ∃ χ : B →⋆ₐ[ℂ] ℂ, (∀ p ∈ P.carrier, 0 ≤ χ p) ∧ χ x ≠ χ y := by
  obtain ⟨χ, hχ, hne⟩ := P.exists_character hτ (hfaith (x - y) (sub_ne_zero.2 hxy))
  exact ⟨χ, hχ, fun h => hne (by rw [map_sub, h, sub_self])⟩

end SquareCone

end SymPlGH.Tensor.Opening
