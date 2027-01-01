/-
Adapted from `planar-homomorphisms-lean/PlanarHom/BooleanEigenvalueBranches.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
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
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.WithTopology

/-! Actual positive eigenvalue branches for Section5.1, with exact logarithmic
ratio derivative throughout the real continuation interval. -/

@[expose] public section

noncomputable section
namespace PlanarHom.BooleanEigenvalueBranches

def root (a w y : ℝ) : ℝ := Real.sqrt (a^2+w^2*y)
def plus (c a w y : ℝ) : ℝ := c+root a w y
def minus (c a w y : ℝ) : ℝ := c-root a w y
def ratio (c a w y : ℝ) : ℝ := minus c a w y/plus c a w y
def logRatio (c a w y : ℝ) : ℝ := Real.log (ratio c a w y)

theorem branches_positive (c a w y : ℝ) (hc : 0<c) (hca : c^2-a^2=1)
    (ha : 0<a^2+w^2*y) (hy : w^2*y<1) :
    0<minus c a w y ∧ 0<plus c a w y ∧ 0<ratio c a w y ∧ ratio c a w y<1 := by
  have hs : 0<root a w y := Real.sqrt_pos.mpr ha
  have hsq : (root a w y)^2=a^2+w^2*y := Real.sq_sqrt ha.le
  have hlt : root a w y<c := by nlinarith
  have hm : 0<minus c a w y := sub_pos.mpr hlt
  have hp : 0<plus c a w y := add_pos hc hs
  refine ⟨hm,hp,div_pos hm hp,?_⟩
  apply (div_lt_one hp).mpr
  change c-root a w y<c+root a w y
  linarith

theorem hasDerivAt_root (a w y : ℝ) (ha : 0<a^2+w^2*y) :
    HasDerivAt (root a w) (w^2/(2*root a w y)) y := by
  have hg : HasDerivAt (fun t : ℝ=>a^2+w^2*t) (w^2) y := by
    have h := (hasDerivAt_const y (a^2)).add ((hasDerivAt_id y).const_mul (w^2))
    convert h using 1
    all_goals first | rfl | ring
  have h := (Real.hasDerivAt_sqrt (ne_of_gt ha)).comp y hg
  convert h using 1
  all_goals first | rfl | simp [root, div_eq_mul_inv, mul_comm]

/-- The exact derivative used after the substitution y=x². It holds wherever
both eigenvalues are positive, including negative y above the branch point. -/
theorem hasDerivAt_logRatio (c a w y : ℝ) (hc : 0<c) (hca : c^2-a^2=1)
    (ha : 0<a^2+w^2*y) (hy : w^2*y<1) :
    HasDerivAt (logRatio c a w)
      (-c*w^2/(root a w y*(1-w^2*y))) y := by
  have hb := branches_positive c a w y hc hca ha hy
  have hr := hasDerivAt_root a w y ha
  have hm : HasDerivAt (minus c a w) (-(w^2/(2*root a w y))) y := by
    have h := (hasDerivAt_const y c).sub hr
    convert h using 1
    all_goals first | rfl | ring
  have hp : HasDerivAt (plus c a w) (w^2/(2*root a w y)) y := by
    have h := (hasDerivAt_const y c).add hr
    convert h using 1
    all_goals first | rfl | ring
  have hl := (hm.div hp (ne_of_gt hb.2.1)).log (ne_of_gt hb.2.2.1)
  have hs : root a w y≠0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have hsquare : (root a w y)^2=a^2+w^2*y := Real.sq_sqrt ha.le
  have hh : 1-w^2*y≠0 := ne_of_gt (sub_pos.mpr hy)
  have hn : c-root a w y≠0 := ne_of_gt hb.1
  have hd : c+root a w y≠0 := ne_of_gt hb.2.1
  have hdif : (c-root a w y)*(c+root a w y)=1-w^2*y := by nlinarith [hsquare]
  have hfun : (fun t => Real.log ((minus c a w / plus c a w) t)) = logRatio c a w := by
    funext t
    rfl
  rw [hfun] at hl
  convert hl using 1
  simp only [minus,plus,Pi.div_apply]
  symm
  calc
    _ = -c*w^2/(root a w y*((c-root a w y)*(c+root a w y))) := by
      field_simp [hs,hn,hd]
      ring
    _ = _ := by rw [hdif]

theorem logRatio_eq_log_sub (c a w y : ℝ) (hc : 0<c) (hca : c^2-a^2=1)
    (ha : 0<a^2+w^2*y) (hy : w^2*y<1) :
    logRatio c a w y=Real.log (minus c a w y)-Real.log (plus c a w y) := by
  have hb := branches_positive c a w y hc hca ha hy
  exact Real.log_div (ne_of_gt hb.1) (ne_of_gt hb.2.1)

def cParameter (θ : ℝ) (t : ℕ) : ℝ := (θ^t+(θ^t)⁻¹)/2
def aParameter (θ : ℝ) (t : ℕ) : ℝ := (θ^t-(θ^t)⁻¹)/2

theorem parameter_identity (θ : ℝ) (t : ℕ) (hθ : θ≠0) :
    (cParameter θ t)^2-(aParameter θ t)^2=1 := by
  have hp : θ^t≠0 := pow_ne_zero _ hθ
  unfold cParameter aParameter
  field_simp
  ring

theorem cParameter_pos {θ : ℝ} (hθ : 0<θ) (t : ℕ) : 0<cParameter θ t :=
  div_pos (add_pos (pow_pos hθ t) (inv_pos.mpr (pow_pos hθ t))) (by norm_num)

theorem aParameter_pos {θ : ℝ} {t : ℕ} (hθ : 1<θ) (ht : 0<t) : 0<aParameter θ t := by
  have hp : 1<θ^t := one_lt_pow₀ hθ (Nat.ne_of_gt ht)
  have hi : (θ^t)⁻¹<1 := inv_lt_one_of_one_lt₀ hp
  exact div_pos (sub_pos.mpr (hi.trans hp)) (by norm_num)

@[simp] theorem aParameter_one (t : ℕ) : aParameter 1 t=0 := by simp [aParameter]
@[simp] theorem cParameter_one (t : ℕ) : cParameter 1 t=1 := by norm_num [cParameter]

theorem aParameter_ne_zero_iff {θ : ℝ} {t : ℕ} (hθ : 1≤θ) (ht : 0<t) :
    aParameter θ t≠0 ↔ 1<θ := by
  constructor
  · intro hn
    rcases lt_or_eq_of_le hθ with h|h
    · exact h
    · subst θ
      exact (hn (aParameter_one t)).elim
  · intro h
    exact ne_of_gt (aParameter_pos h ht)

theorem aParameter_nonneg {θ : ℝ} (hθ : 1≤θ) (t : ℕ) : 0≤aParameter θ t := by
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · simp [aParameter]
  rcases lt_or_eq_of_le hθ with h|h
  · exact (aParameter_pos h ht).le
  · subst θ
    simp

def bParameter (θ w : ℝ) (t : ℕ) : ℝ := (aParameter θ t/w)^2

end PlanarHom.BooleanEigenvalueBranches
