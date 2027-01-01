module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinCrossingSites
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.WithTopology

/-!
# Disjoint neighborhoods for the signed graph replacements

Each crossing has a positive closed ball above the parabola. It meets
no unrelated chord segment or other chosen crossing ball. The proof
uses compactness of the finitely many old straight segments and then
shrinks all open radii by a factor of three.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open Set

noncomputable section

namespace ParabolicChord

/-- The straight segment coordinate before flattening the parabola. -/
def straightPoint (edge : ParabolicChord) (x : ℝ) : ℝ × ℝ :=
  (x, x ^ 2 + edge.height x)

def straightSegment (edge : ParabolicChord) : Set (ℝ × ℝ) :=
  edge.straightPoint '' Icc edge.left edge.right

theorem continuous_straightPoint (edge : ParabolicChord) : Continuous edge.straightPoint := by
  unfold straightPoint height
  fun_prop

theorem isClosed_straightSegment (edge : ParabolicChord) : IsClosed edge.straightSegment :=
  (isCompact_Icc.image edge.continuous_straightPoint).isClosed

end ParabolicChord

namespace ParabolicBoundary

variable {n : ℕ} (boundary : ParabolicBoundary n)

/-- Each chosen crossing lies strictly above the parabola. -/
theorem crossingPoint_above (site : BoundaryCrossing n) :
    (boundary.crossingPoint site).1 ^ 2 < (boundary.crossingPoint site).2 := by
  have inside := (boundary.crossingAbscissa_meets site).1
  exact lt_add_of_pos_right _ ((boundary.chord site.val.1).height_pos inside)

/-- The two open chords at a crossing are the only closed straight
segments through its point. Closed endpoints lie on the parabola. -/
theorem crossingPoint_mem_straightSegment_iff (site : BoundaryCrossing n) (edge : BoundaryChord n) :
    boundary.crossingPoint site ∈ (boundary.chord edge).straightSegment ↔
      edge = site.val.1 ∨ edge = site.val.2 := by
  let x := boundary.crossingAbscissa site
  let chord := boundary.chord edge
  constructor
  · rintro ⟨y, limits, exactPoint⟩
    have yEq : y = x := congrArg Prod.fst exactPoint
    subst y
    have actual : x ^ 2 + chord.height x = (boundary.crossingPoint site).2 := congrArg Prod.snd exactPoint
    have positive : 0 < chord.height x := by
      have above := boundary.crossingPoint_above site
      change x ^ 2 < (boundary.crossingPoint site).2 at above
      linarith
    have left : chord.left < x := by
      apply lt_of_le_of_ne limits.1
      intro same
      have atLeft : chord.left = x := same
      have zero : chord.height x = 0 := by simp [ParabolicChord.height, atLeft]
      linarith
    have right : x < chord.right := by
      apply lt_of_le_of_ne limits.2
      intro same
      have atRight : chord.right = x := same.symm
      have zero : chord.height x = 0 := by simp [ParabolicChord.height, atRight]
      linarith
    exact (boundary.chord_at_crossing_iff site edge).mp ⟨⟨left, right⟩, actual⟩
  · intro incident
    obtain ⟨inside, actual⟩ := (boundary.chord_at_crossing_iff site edge).mpr incident
    exact ⟨x, ⟨inside.1.le, inside.2.le⟩, Prod.ext rfl actual⟩

private def crossingObstacles (site : BoundaryCrossing n) : Set (ℝ × ℝ) :=
  (boundary.crossingPoint '' {other | other ≠ site}) ∪
    ⋃ edge : {edge : BoundaryChord n // edge ≠ site.val.1 ∧ edge ≠ site.val.2},
      (boundary.chord edge.val).straightSegment

private theorem isClosed_crossingObstacles (site : BoundaryCrossing n) : IsClosed (boundary.crossingObstacles site) := by
  apply IsClosed.union
  · exact ((Set.toFinite {other : BoundaryCrossing n | other ≠ site}).image _).isClosed
  · exact isClosed_iUnion_of_finite (fun edge => (boundary.chord edge.val).isClosed_straightSegment)

private theorem crossingPoint_avoids_obstacles (site : BoundaryCrossing n) :
    boundary.crossingPoint site ∉ boundary.crossingObstacles site := by
  intro member
  rcases member with ⟨other, distinct, same⟩ | inChord
  · exact distinct (boundary.crossingPoint_injective same)
  · obtain ⟨edge, incident⟩ := Set.mem_iUnion.mp inChord
    exact ((boundary.crossingPoint_mem_straightSegment_iff site edge.val).mp incident).elim
      edge.property.1 edge.property.2

/-- Local positive radii that realize all crossing replacements in
disjoint closed regions, away from every old boundary vertex. -/
structure CrossingNeighborhoods where
  radius : BoundaryCrossing n → ℝ
  positive : ∀ site, 0 < radius site
  above : ∀ site point, point ∈ Metric.closedBall (boundary.crossingPoint site) (radius site) →
    point.1 ^ 2 < point.2
  avoidsOtherChords : ∀ site (edge : BoundaryChord n), edge ≠ site.val.1 → edge ≠ site.val.2 →
    Disjoint (Metric.closedBall (boundary.crossingPoint site) (radius site)) (boundary.chord edge).straightSegment
  disjoint : Pairwise (fun a b => Disjoint
    (Metric.closedBall (boundary.crossingPoint a) (radius a))
    (Metric.closedBall (boundary.crossingPoint b) (radius b)))

/-- A finite arrangement has simultaneous disjoint neighborhoods at
each of its crossing sites. -/
theorem crossingNeighborhoods_nonempty : Nonempty boundary.CrossingNeighborhoods := by
  let above : Set (ℝ × ℝ) := {point | point.1 ^ 2 < point.2}
  have openAbove : IsOpen above := isOpen_lt (by fun_prop) continuous_snd
  have localRadius (site : BoundaryCrossing n) : ∃ r : ℝ, 0 < r ∧
      Metric.ball (boundary.crossingPoint site) r ⊆ above ∩ (boundary.crossingObstacles site)ᶜ := by
    have openSet := openAbove.inter (boundary.isClosed_crossingObstacles site).isOpen_compl
    exact Metric.isOpen_iff.mp openSet _
      ⟨boundary.crossingPoint_above site, boundary.crossingPoint_avoids_obstacles site⟩
  choose r positive within using localRadius
  have small (site : BoundaryCrossing n) {point : ℝ × ℝ}
      (member : point ∈ Metric.closedBall (boundary.crossingPoint site) (r site / 3)) :
      point ∈ above ∩ (boundary.crossingObstacles site)ᶜ := by
    apply within site
    have le := Metric.mem_closedBall.mp member
    exact Metric.mem_ball.mpr (le.trans_lt (by linarith [positive site]))
  refine ⟨⟨fun site => r site / 3, fun site => by linarith [positive site],
    fun site point member => (small site member).1, ?_, ?_⟩⟩
  · intro site edge first second
    apply Set.disjoint_left.mpr
    intro point inBall inChord
    exact (small site inBall).2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨edge, first, second⟩, inChord⟩))
  · have separated {a b : BoundaryCrossing n} (different : a ≠ b) :
        r a ≤ dist (boundary.crossingPoint b) (boundary.crossingPoint a) := by
      by_contra tooClose
      have inBall := Metric.mem_ball.mpr (lt_of_not_ge tooClose)
      exact (within a inBall).2 (Or.inl ⟨b, different.symm, rfl⟩)
    intro a b different
    have first := separated different
    have second := separated different.symm
    rw [dist_comm] at first
    have positiveDist : 0 < dist (boundary.crossingPoint a) (boundary.crossingPoint b) :=
      dist_pos.mpr (fun equal => different (boundary.crossingPoint_injective equal))
    exact Metric.closedBall_disjoint_closedBall (by linarith)

end ParabolicBoundary

end

end SymPlGH.Bridge.CaiGorenstein
