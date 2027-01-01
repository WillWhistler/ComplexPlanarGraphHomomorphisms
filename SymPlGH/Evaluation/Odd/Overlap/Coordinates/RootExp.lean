module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import SymPlGH.Util.SharedFacts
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
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Control.Applicative
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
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
# Roots of unity indexed by `ZMod M`

Lemma 10.8 (coordinates of bounded modulus). For `M > 0` write
`ζ = exp(2πi/M)` and `ex x = ζ^{x.val}` for `x ∈ ZMod M`: an injective additive character of
`ZMod M` onto the `M`-th roots of unity (`ex_add`, `ex_injective`, `exists_ex_eq`). Every `M`-th
root of unity has a logarithm `logM z ∈ ZMod M` (`ex_logM`), additive on roots of unity
(`logM_mul`). The half period gives the sign: `ex ((M/2) · v) = (-1)^v` for `M` even
(`ex_half_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Complex

/-- An `if` with a true condition is its first branch. -/
alias if_true_of := SymPlGH.Shared.if_true_of'

/-- An `if` with a false condition is its second branch. -/
alias if_false_of := SymPlGH.Shared.if_false_of'

variable (M : ℕ) [NeZero M]

/-- The primitive `M`-th root of unity `exp(2πi/M)`. -/
def zetaM : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)

/-- `zetaM M` is a primitive `M`-th root of unity. -/
theorem zetaM_prim : IsPrimitiveRoot (zetaM M) M := Complex.isPrimitiveRoot_exp M (NeZero.ne M)

/-- The character `x ↦ ζ^{x.val}` of `ZMod M`. -/
def ex (x : ZMod M) : ℂ := zetaM M ^ x.val

variable {M}

/-- Powers of `zetaM M` depend only on the exponent modulo `M`. -/
theorem zetaM_pow_mod (n : ℕ) : zetaM M ^ (n % M) = zetaM M ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n M]
  rw [pow_add, pow_mul, (zetaM_prim M).pow_eq_one, one_pow, mul_one]

/-- The root-of-unity exponential is additive to multiplicative. -/
theorem ex_add (x y : ZMod M) : ex M (x + y) = ex M x * ex M y := by
  unfold ex
  rw [ZMod.val_add, zetaM_pow_mod, pow_add]

omit [NeZero M] in
/-- The root-of-unity exponential of zero is one. -/
theorem ex_zero : ex M 0 = 1 := by simp [ex]

/-- The root-of-unity exponential is nonzero. -/
theorem ex_ne_zero (x : ZMod M) : ex M x ≠ 0 :=
  pow_ne_zero _ ((zetaM_prim M).ne_zero (NeZero.ne M))

/-- Each value of the modular exponential is an `M`-th root of unity. -/
theorem ex_pow_M (x : ZMod M) : ex M x ^ M = 1 := by
  unfold ex
  rw [← pow_mul, mul_comm, pow_mul, (zetaM_prim M).pow_eq_one, one_pow]

/-- The root-of-unity exponential has modulus one. -/
theorem star_ex_mul_ex (x : ZMod M) : star (ex M x) * ex M x = 1 := by
  have h := ex_pow_M x
  have hn : ‖ex M x‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne M)).mp this
  rw [mul_comm, Complex.star_def, Complex.mul_conj', hn]
  simp

/-- The root-of-unity exponential is injective. -/
theorem ex_injective : Function.Injective (ex M) := by
  intro x y h
  have := (zetaM_prim M).pow_inj (ZMod.val_lt x) (ZMod.val_lt y) h
  exact ZMod.val_injective M this

/-- The exponential of a multiple is the power. -/
theorem ex_nsmul (k : ℕ) (x : ZMod M) : ex M (k • x) = ex M x ^ k := by
  induction k with
  | zero => simp [ex_zero]
  | succ k ih => rw [succ_nsmul, ex_add, ih, pow_succ]

/-- Every `M`-th root of unity is a value of the modular exponential. -/
theorem exists_ex_eq {z : ℂ} (hz : z ^ M = 1) : ∃ x : ZMod M, ex M x = z := by
  obtain ⟨i, hi, hiz⟩ := (zetaM_prim M).eq_pow_of_pow_eq_one hz
  refine ⟨(i : ZMod M), ?_⟩
  unfold ex
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hiz]

open Classical in
/-- The logarithm of an `M`-th root of unity. -/
def logM (z : ℂ) : ZMod M := if h : ∃ x : ZMod M, ex M x = z then h.choose else 0

/-- The exponential of the discrete logarithm of an `M`-th root of unity is the root. -/
theorem ex_logM {z : ℂ} (hz : z ^ M = 1) : ex M (logM z) = z := by
  have h := exists_ex_eq hz
  unfold logM
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- The modular logarithm inverts the modular exponential. -/
theorem logM_ex (x : ZMod M) : logM (ex M x) = x :=
  ex_injective (ex_logM (ex_pow_M x))

/-- The discrete logarithm of a product of `M`-th roots of unity is the sum. -/
theorem logM_mul {z w : ℂ} (hz : z ^ M = 1) (hw : w ^ M = 1) :
    logM (M := M) (z * w) = logM z + logM w := by
  apply ex_injective (M := M)
  rw [ex_logM (by rw [mul_pow, hz, hw, one_mul]), ex_add, ex_logM hz, ex_logM hw]

/-- The discrete logarithm of one is zero. -/
theorem logM_one : logM (M := M) (1 : ℂ) = 0 := by
  rw [← ex_zero (M := M), logM_ex (M := M)]

/-- `ζ^{M/2} = -1` for even `M`. -/
theorem zetaM_half (hM : 2 ∣ M) : zetaM M ^ (M / 2) = -1 := by
  have sq : (zetaM M ^ (M / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hM, (zetaM_prim M).pow_eq_one]
  rcases sq_eq_one_iff.mp sq with h | h
  · exfalso
    have pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have := (zetaM_prim M).pow_eq_one_iff_dvd (M / 2) |>.mp h
    have lt : M / 2 < M := Nat.div_lt_self pos one_lt_two
    have p2 : 0 < M / 2 := Nat.div_pos (Nat.le_of_dvd pos hM) two_pos
    exact absurd (Nat.le_of_dvd p2 this) (by omega)
  · exact h

/-- `ex ((M/2) v) = (-1)^v`. -/
theorem ex_half_mul (hM : 2 ∣ M) (v : ℕ) :
    ex M (((M / 2 : ℕ) : ZMod M) * (v : ZMod M)) = (-1) ^ v := by
  rw [← Nat.cast_mul, ← zetaM_half hM, ← pow_mul]
  unfold ex
  rw [ZMod.val_natCast, zetaM_pow_mod]

omit [NeZero M] in
/-- `(M/2) (v mod 2) = (M/2) v` in `ZMod M`. -/
theorem half_mul_mod_two (hM : 2 ∣ M) (v : ℕ) :
    ((M / 2 : ℕ) : ZMod M) * ((v % 2 : ℕ) : ZMod M) = ((M / 2 : ℕ) : ZMod M) * (v : ZMod M) := by
  have e : (v : ZMod M) = ((v % 2 : ℕ) : ZMod M) + ((M / 2 * 2 : ℕ) : ZMod M) * 0 +
      (2 : ZMod M) * ((v / 2 : ℕ) : ZMod M) := by
    rw [mul_zero, add_zero]
    norm_cast
    rw [Nat.mod_add_div]
  have two : ((M / 2 : ℕ) : ZMod M) * 2 = 0 := by
    rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) by norm_cast, ← Nat.cast_mul,
      Nat.div_mul_cancel hM, ZMod.natCast_self]
  rw [e, mul_zero, add_zero, mul_add, ← mul_assoc, two, zero_mul, add_zero]

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
