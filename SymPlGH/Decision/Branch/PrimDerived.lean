module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# The numbers of Lemma 45.1 computed from a sorted edge

Lemma 45.1 (dephase `K` by absorbing the row and column multipliers
into the twin phases, with one row and one column of `K` equal to one, and split each
entry of `K` into its odd and two-power parts by the Chinese remainder theorem).

`PrimIn l r` lists the finite choices: the classes of the colours of both shores, a
colour of each class, a base row `x₀` and column `y₀`, the split of the classes into
odd and two-power labels, and the periods. From an edge `B` over any field the
dephased data are computed by field operations (`kap`, `xi`, `eta`, `core`), the odd
and two-power tables by the powers `e_o = (2^t)^{φ(oddPeriod)}` and
`e_2 = oddPeriod^{φ(2^t)}` (`oddTab`, `twoTab`), and the class moments by sums
(`mom`). All of them commute with ring maps (`map_core`, …).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

/-- **The finite choices of Lemma 45.1.** -/
structure PrimIn (l r : ℕ) where
  q : ℕ
  m : ℕ
  n : ℕ
  q_pos : 0 < q
  lcl : Fin l → Fin q
  rcl : Fin r → Fin q
  lrep : Fin q → Fin l
  rrep : Fin q → Fin r
  x₀ : Fin l
  y₀ : Fin r
  row : Fin q ≃ Fin m × Fin n
  col : Fin q ≃ Fin m × Fin n
  oddPeriod : ℕ
  t : ℕ
  period : ℕ
  coupon : ℕ

namespace PrimIn

variable {l r : ℕ} (I : PrimIn l r)

/-- The odd part `m` of the split is positive. -/
theorem m_pos : 0 < I.m := (I.row ⟨0, I.q_pos⟩).1.pos
/-- The two-power part `n` of the split is positive. -/
theorem n_pos : 0 < I.n := (I.row ⟨0, I.q_pos⟩).2.pos

/-- The odd label `0`. -/
def a₀ : Fin I.m := ⟨0, I.m_pos⟩
/-- The two-power label `0`. -/
def u₀ : Fin I.n := ⟨0, I.n_pos⟩

/-- The exponent extracting the odd part: `≡ 1` modulo the odd period, `≡ 0` modulo `2^t`. -/
def eo : ℕ := (2 ^ I.t) ^ Nat.totient I.oddPeriod
/-- The exponent extracting the two-power part: `≡ 0` modulo the odd period, `≡ 1` modulo `2^t`. -/
def e2 : ℕ := I.oddPeriod ^ Nat.totient (2 ^ I.t)

variable {K : Type*} [Field K] (B : Fin l → Fin r → K)

/-- The scalar `κ = B(x₀, y₀)`. -/
def kap : K := B I.x₀ I.y₀
/-- The row phases `ξₓ = B(x, y₀)/κ`. -/
def xi (x : Fin l) : K := B x I.y₀ / I.kap B
/-- The column phases `η_y = B(x₀, y)/κ`. -/
def eta (y : Fin r) : K := B I.x₀ y / I.kap B
/-- The dephased core `K(i,j) = B(rᵢ,sⱼ) κ / (B(rᵢ,y₀) B(x₀,sⱼ))`. -/
def core (i j : Fin I.q) : K :=
  B (I.lrep i) (I.rrep j) * I.kap B / (B (I.lrep i) I.y₀ * B I.x₀ (I.rrep j))
/-- The odd table. -/
def oddTab (a b : Fin I.m) : K := I.core B (I.row.symm (a, I.u₀)) (I.col.symm (b, I.u₀)) ^ I.eo
/-- The two-power table. -/
def twoTab (u v : Fin I.n) : K := I.core B (I.row.symm (I.a₀, u)) (I.col.symm (I.a₀, v)) ^ I.e2
/-- The class moments of both shores (`false` rows, `true` columns). -/
def mom (side : Bool) (s : ℕ) (i : Fin I.q) : K :=
  if side then ∑ y, if I.rcl y = i then I.eta B y ^ s else 0
  else ∑ x, if I.lcl x = i then I.xi B x ^ s else 0

variable {L : Type*} [Field L] (f : K →+* L)

/-- The row multipliers commute with a ring map applied to the entries of the edge. -/
theorem map_xi (x : Fin l) : f (I.xi B x) = I.xi (fun x y => f (B x y)) x := by
  simp [xi, kap, map_div₀]
/-- The column multipliers commute with a ring map applied to the entries of the edge. -/
theorem map_eta (y : Fin r) : f (I.eta B y) = I.eta (fun x y => f (B x y)) y := by
  simp [eta, kap, map_div₀]
/-- The core commutes with a ring map applied to the entries of the edge. -/
theorem map_core (i j : Fin I.q) : f (I.core B i j) = I.core (fun x y => f (B x y)) i j := by
  simp [core, kap, map_div₀]
/-- The odd table commutes with a ring map applied to the entries of the edge. -/
theorem map_oddTab (a b : Fin I.m) : f (I.oddTab B a b) = I.oddTab (fun x y => f (B x y)) a b := by
  simp [oddTab, map_core]
/-- The two-power table commutes with a ring map applied to the entries of the edge. -/
theorem map_twoTab (u v : Fin I.n) : f (I.twoTab B u v) = I.twoTab (fun x y => f (B x y)) u v := by
  simp [twoTab, map_core]
/-- The moments commute with a ring map applied to the entries of the edge. -/
theorem map_mom (side : Bool) (s : ℕ) (i : Fin I.q) :
    f (I.mom B side s i) = I.mom (fun x y => f (B x y)) side s i := by
  cases side <;> simp [mom, map_sum, map_xi, map_eta, apply_ite f]

end PrimIn

end SymPlGH.Decision.Branch
