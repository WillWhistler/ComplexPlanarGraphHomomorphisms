module

public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Typed plane effects on a cyclic boundary

Lemma 43.1 (each diagram is a finite expression in the listed maps, identities,
composition, tensor and adjoint) and Section 43 (the edge ends of each inner
vertex and its weight are joined by the coordinate spider), at the literal level. The boundary of an effect
carries a list of sorts (in Section 43 the parity sorts `A` and `X` of Section 17, in Section 44 the letters
`V_(s,u)` of the two shores); every sort `s` has its finite set of colours `col s`. An *effect* at
the sorts `ss` is a function on lists of colours, one colour of `col` of its sort per position (only
its values on such lists matter). A family of effects is **plane** (`PlaneEffects`) when it contains
zero, the unit and the weighted spiders at the admissible pairs of legs and weight, and is closed
under insertion of one effect into the boundary of another, rotation of the boundary and the cap of
two adjacent positions of sorts `s, s′` with a listed edge weight on `[s, s′]` (in a bipartite datum
an edge joins two sorts). These are the operations of a plane diagram on a disk whose boundary
carries the effect. Spiders exist only at admissible pairs: in the parity palette a class spider
exists only when the parities of its legs and of its weight add to an even number.

The plane maps on words of letters of the even branch (`SymPlGH.Decision.Even.PlaneMaps`) are an instance:
letters with flags as sorts, colours below the dimension of the letter, the coordinate pairing of a
letter with its dual as the only edge weight, and no spiders (`EvenPlane`).

* `PlaneEffects.juxt`: juxtaposition at the end of the boundary.
* `ColList`: the lists of colours fitting a list of sorts.
* `zsum`: the sum over a list of `k` colours, appended one at a time, used for the strands cut
  open along an arc between two boundary components.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Diagram

open scoped BigOperators

/-- The sum over the lists of `k` colours, the last colour summed first. -/
def zsum {C M : Type} [Fintype C] [AddCommMonoid M] : ℕ → (List C → M) → M
  | 0, F => F []
  | k + 1, F => zsum k fun z => ∑ c, F (z ++ [c])

section Zsum

variable {C M : Type} [Fintype C]

/-- Sums over colour lists of length `k` agree for summands that agree on such lists. -/
theorem zsum_congr [AddCommMonoid M] (k : ℕ) {F G : List C → M}
    (h : ∀ z : List C, z.length = k → F z = G z) : zsum k F = zsum k G := by
  induction k generalizing F G with
  | zero => exact h [] rfl
  | succ k ih =>
    exact ih fun z hz => Finset.sum_congr rfl fun c _ => h _ (by simp [hz])

/-- A sum over colour lists commutes with a finite sum. -/
theorem zsum_sum [AddCommMonoid M] {ι : Type} [Fintype ι] (k : ℕ) (F : ι → List C → M) :
    zsum k (fun z => ∑ i, F i z) = ∑ i, zsum k (F i) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [zsum]
    rw [← ih]
    exact congrArg _ (funext fun z => Finset.sum_comm)

/-- Left multiplication distributes over a sum over colour lists. -/
theorem mul_zsum [NonUnitalNonAssocSemiring M] (k : ℕ) (a : M) (F : List C → M) :
    a * zsum k F = zsum k (fun z => a * F z) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [zsum, ih, Finset.mul_sum]

/-- Right multiplication distributes over a sum over colour lists. -/
theorem zsum_mul [NonUnitalNonAssocSemiring M] (k : ℕ) (a : M) (F : List C → M) :
    zsum k F * a = zsum k (fun z => F z * a) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [zsum, ih, Finset.sum_mul]

end Zsum

/-- The weighted spider over the colours `cs` on a list: `Σ_{c ∈ cs} u c ∏_x [x = c]`. -/
def spiderOn {C K : Type} [DecidableEq C] [CommRing K] (cs : Finset C) (u : C → K) (l : List C) : K :=
  ∑ c ∈ cs, u c * (l.map fun x => if x = c then (1 : K) else 0).prod

/-- The weighted spider on a list: `Σ_c u c ∏_x [x = c]`. -/
def spiderEff {C K : Type} [Fintype C] [DecidableEq C] [CommRing K] (u : C → K) (l : List C) : K :=
  spiderOn Finset.univ u l

/-- The lists of colours fitting the sorts `ss`: one colour of `col s` at each position of sort
`s`. -/
def ColList {σ C : Type} (col : σ → Finset C) (ss : List σ) (l : List C) : Prop :=
  List.Forall₂ (fun s c => c ∈ col s) ss l

/-- A colour list matching a sort list has its length. -/
theorem ColList.length_eq {σ C : Type} {col : σ → Finset C} {ss : List σ} {l : List C}
    (h : ColList col ss l) : l.length = ss.length := (List.Forall₂.length_eq h).symm

/-- With all colours allowed, a list matches a sort list exactly when the lengths agree. -/
theorem colList_univ {σ C : Type} [Fintype C] (ss : List σ) (l : List C) :
    ColList (fun _ => Finset.univ) ss l ↔ l.length = ss.length := by
  unfold ColList
  induction ss generalizing l with
  | nil => cases l <;> simp
  | cons s ss ih =>
    cases l with
    | nil => simp
    | cons c l =>
      have := ih l
      simp only [Finset.mem_univ] at this
      simp [this]

/-- **Typed plane effects** with the colours `col s` of each sort `s`, the spider colours `cs`, the
edge weights `Ws s s′` on two adjacent positions of sorts `s, s′`, and the admissible pairs `Adm` of
a list of leg sorts and a vertex weight. -/
structure PlaneEffects (σ C K : Type) [DecidableEq C] [CommRing K] (col : σ → Finset C)
    (cs : Finset C) (Ws : σ → σ → Set (Matrix C C K)) (Adm : List σ → (C → K) → Prop) where
  /-- Membership of an effect at a list of sorts. -/
  mem : List σ → (List C → K) → Prop
  ext : ∀ ss t t', mem ss t → (∀ l : List C, ColList col ss l → t l = t' l) → mem ss t'
  zero : ∀ ss, mem ss fun _ => 0
  unit : mem [] fun _ => 1
  insert : ∀ ss ss' t s i, i ≤ ss.length → mem ss t → mem ss' s →
    mem (ss.take i ++ ss' ++ ss.drop i) fun l =>
      t (l.take i ++ l.drop (i + ss'.length)) * s ((l.drop i).take ss'.length)
  rot : ∀ s ss t, mem (s :: ss) t → mem (ss ++ [s]) fun l => t (l.rotate ss.length)
  cap : ∀ ss t s s', ∀ ω ∈ Ws s s', ∀ i, i ≤ ss.length →
    mem (ss.take i ++ s :: s' :: ss.drop i) t →
    mem ss fun l => ∑ a ∈ col s, ∑ b ∈ col s', ω a b * t (l.take i ++ a :: b :: l.drop i)
  spider : ∀ ss u, Adm ss u → mem ss (spiderOn cs u)

/-- Typed plane effects whose sorts all have every colour of a finite colour set. -/
abbrev UPlaneEffects (σ C K : Type) [Fintype C] [DecidableEq C] [CommRing K]
    (Ws : σ → σ → Set (Matrix C C K)) (Adm : List σ → (C → K) → Prop) :=
  PlaneEffects σ C K (fun _ => Finset.univ) Finset.univ Ws Adm

namespace PlaneEffects

variable {σ C K : Type} [DecidableEq C] [CommRing K] {col : σ → Finset C} {cs : Finset C}
  {Ws : σ → σ → Set (Matrix C C K)} {Adm : List σ → (C → K) → Prop}
  (S : PlaneEffects σ C K col cs Ws Adm)

/-- **Juxtaposition** at the end of the boundary. -/
theorem juxt {ss ss' : List σ} {t s : List C → K} (ht : S.mem ss t) (hs : S.mem ss' s) :
    S.mem (ss ++ ss') fun l => t (l.take ss.length) * s (l.drop ss.length) := by
  have h := S.insert ss ss' t s ss.length le_rfl ht hs
  rw [List.take_length, List.drop_length, List.append_nil] at h
  refine S.ext _ _ _ h fun l hl => ?_
  have hl' := hl.length_eq
  rw [List.length_append] at hl'
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil,
    List.take_of_length_le (l := l.drop ss.length) (by simp; omega)]

end PlaneEffects

end SymPlGH.Decision.Diagram
