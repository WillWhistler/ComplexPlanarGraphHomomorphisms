module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# The degrees of the legs on a shore (Section 15 and Lemma 15.7)

Section 15 (a leg of charge `r` of a physical vertex is expanded by the actual degree on its
shore: a charge `r` is a word of `|r|` unit letters of one sign, and a charge-zero strand is split into the charges `1`
and `-1`), Lemma 15.7 (the vertex expansion, adding charges modulo the period).

A degree on a shore is an integer `d` with `|d| ≤ degreeBound N`, the bound being `N / 2` and at least `1`; its
charge is `d` modulo `N`. A degree is recorded with its charge (`Degree.charge`), so that the charges of the unit
degrees and of a canonical degree are the given charges by definition. The legs of a vertex have the signed unit
degrees: `-1` at the vertex and `+1` after the edge map, also when `N = 2`, where their charges coincide. A carrier
has the canonical degree of its charge, its representative in `(degreeBound N - N, degreeBound N]`
(`Degree.canon`): in `(-N/2, N/2]` when `N ≥ 2`. The degree `1` is canonical for every `N` (`canon_one`), so the
carrier of a vertex entered across an edge map, of degree `1`, has the canonical degree of its charge.

* `Degree N`: the degrees, numbered by `d + degreeBound N` (`Degree.num`, `Degree.val`), with their charges;
  `Degree.toInt`;
* `Degree.zero`, `Degree.one`, `Degree.negOne`, the negation `-d`;
* `Degree.canon`: the canonical degree of a charge, of that charge, with `canon_one`;
* `Degree.ofNum`: the degree of a number, `ofNum_num`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- The bound of the degrees modulo `N`: `N / 2`, at least `1`. -/
def degreeBound (N : ℕ) : ℕ := max 1 (N / 2)

/-- The degree bound is at least `1`. -/
theorem one_le_degreeBound (N : ℕ) : 1 ≤ degreeBound N := le_max_left _ _

/-- The degree bound is at least `N / 2`. -/
theorem half_le_degreeBound (N : ℕ) : N / 2 ≤ degreeBound N := le_max_right _ _

/-- The degree bound is at most `N` for `N ≥ 1`. -/
theorem degreeBound_le {N : ℕ} (h : 1 ≤ N) : degreeBound N ≤ N := max_le h (Nat.div_le_self N 2)

/-- **A degree on a shore** (Section 15): an integer `d` with `|d| ≤ degreeBound N`, numbered by
`d + degreeBound N`, with its charge `d` modulo `N`. -/
structure Degree (N : ℕ) where
  /-- The number of the degree: the degree plus `degreeBound N`. -/
  num : Fin (2 * degreeBound N + 1)
  /-- The charge of the degree, modulo `N`. -/
  charge : ZMod N
  charge_eq : charge = (((num : ℕ) : ℤ) - degreeBound N : ℤ)

namespace Degree

variable {N : ℕ}

/-- Degrees with equal numbers are equal. -/
theorem ext {d d' : Degree N} (h : d.num = d'.num) : d = d' := by
  obtain ⟨n, c, hc⟩ := d
  obtain ⟨n', c', hc'⟩ := d'
  simp only at h
  subst h
  obtain rfl : c = c' := hc.trans hc'.symm
  rfl

instance : DecidableEq (Degree N) := fun d d' =>
  decidable_of_iff (d.num = d'.num) ⟨ext, fun h => h ▸ rfl⟩

/-- The degree of a number. -/
def ofNum (n : Fin (2 * degreeBound N + 1)) : Degree N := ⟨n, _, rfl⟩

/-- The degree of the number of a degree is the degree. -/
theorem ofNum_num (d : Degree N) : ofNum d.num = d := ext rfl

/-- The number of a degree, as a natural number. -/
def val (d : Degree N) : ℕ := d.num

/-- The value of a degree is below `2 · bound + 1`. -/
theorem val_lt (d : Degree N) : d.val < 2 * degreeBound N + 1 := d.num.isLt

/-- The integer of a degree. -/
def toInt (d : Degree N) : ℤ := (d.num : ℤ) - degreeBound N

/-- The charge of a degree is its integer value modulo `N`. -/
theorem charge_eq_toInt (d : Degree N) : d.charge = (d.toInt : ZMod N) := d.charge_eq

/-- The degree `0`. -/
def zero : Degree N := ⟨⟨degreeBound N, by omega⟩, 0, by simp⟩

/-- The degree `1`. -/
def one : Degree N := ⟨⟨degreeBound N + 1, by have := one_le_degreeBound N; omega⟩, 1, by push_cast; ring⟩

/-- The degree `-1`. -/
def negOne : Degree N :=
  ⟨⟨degreeBound N - 1, by have := one_le_degreeBound N; omega⟩, -1, by
    have := one_le_degreeBound N
    rw [Nat.cast_sub this]
    push_cast
    ring⟩

/-- The negative of a degree. -/
instance : Neg (Degree N) :=
  ⟨fun d => ⟨⟨2 * degreeBound N - d.num, by omega⟩, -d.charge, by
    rw [d.charge_eq, Nat.cast_sub (by have := d.num.isLt; omega)]
    push_cast
    ring⟩⟩

/-- The number of `-d` is `2 · degreeBound N` minus the number of `d`. -/
theorem neg_num (d : Degree N) : ((-d).num : ℕ) = 2 * degreeBound N - d.num := rfl

/-- The charge of `-d` is the negative of the charge. -/
theorem charge_neg (d : Degree N) : (-d).charge = -d.charge := rfl

/-- The integer value of `-d` is the negative. -/
theorem toInt_neg (d : Degree N) : (-d).toInt = -d.toInt := by
  unfold toInt
  rw [neg_num]
  have := d.num.isLt
  omega

/-- Negation of degrees is an involution. -/
theorem neg_neg (d : Degree N) : -(-d) = d := by
  apply ext
  apply Fin.ext
  rw [neg_num, neg_num]
  have := d.num.isLt
  omega

/-- The negative of the degree `1` is `-1`. -/
theorem neg_one_eq : -(one : Degree N) = negOne := by
  apply ext
  apply Fin.ext
  rw [neg_num]
  have := one_le_degreeBound N
  simp only [one, negOne]
  omega

/-- The negative of the degree `-1` is `1`. -/
theorem neg_negOne_eq : -(negOne : Degree N) = one := by
  rw [← neg_one_eq, neg_neg]

/-- The degree `1` has charge `1`. -/
theorem charge_one : (one : Degree N).charge = 1 := rfl

/-- The degree `-1` has charge `-1`. -/
theorem charge_negOne : (negOne : Degree N).charge = -1 := rfl

variable [NeZero N]

/-- The number of the canonical degree of a charge. -/
def canonIdx (u : ZMod N) : Fin (2 * degreeBound N + 1) :=
  ⟨2 * degreeBound N - (degreeBound N + N - u.val) % N, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

/-- A charge is the charge of its canonical degree. -/
theorem canon_charge_eq (u : ZMod N) : u = ((((canonIdx u : ℕ) : ℤ) - degreeBound N : ℤ) : ZMod N) := by
  have h1 := Nat.mod_lt (degreeBound N + N - u.val) (NeZero.pos N)
  have h2 := half_le_degreeBound N
  have hu := ZMod.val_lt u
  have hd := Nat.div_add_mod (degreeBound N + N - u.val) N
  unfold canonIdx
  simp only
  generalize (degreeBound N + N - u.val) % N = r at hd h1 ⊢
  generalize (degreeBound N + N - u.val) / N = k at hd
  have e : (((2 * degreeBound N - r : ℕ) : ℤ) - degreeBound N : ℤ) = (u.val : ℤ) + (N : ℤ) * (k : ℤ) - N := by
    have h : ((N * k + r : ℕ) : ℤ) = ((degreeBound N + N - u.val : ℕ) : ℤ) := by rw [hd]
    rw [Nat.cast_sub (by omega)] at h
    rw [Nat.cast_sub (by omega)]
    push_cast at h ⊢
    omega
  rw [e]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, sub_zero, ZMod.natCast_zmod_val]

/-- **The canonical degree of a charge**: its representative in `(degreeBound N - N, degreeBound N]`, that is in
`(-N/2, N/2]` when `N ≥ 2`; its charge is the given charge. -/
def canon (u : ZMod N) : Degree N := ⟨canonIdx u, u, canon_charge_eq u⟩

/-- **The canonical degree has the charge.** -/
theorem charge_canon (u : ZMod N) : (canon u).charge = u := rfl

/-- **The degree `1` is canonical.** -/
theorem canon_one : canon (1 : ZMod N) = one := by
  apply ext
  apply Fin.ext
  have h1 := one_le_degreeBound N
  have hN := NeZero.pos N
  simp only [canon, canonIdx, one]
  rw [ZMod.val_one_eq_one_mod]
  rcases Nat.lt_or_ge N 2 with h2 | h2
  · obtain rfl : N = 1 := by omega
    simp [degreeBound]
  · have h3 := degreeBound_le (N := N) (by omega)
    rw [Nat.mod_eq_of_lt (by omega : 1 < N), show degreeBound N + N - 1 = degreeBound N - 1 + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show degreeBound N - 1 < N by omega)]
    omega

end Degree

end SymPlGH.Evaluation.Odd.Record
