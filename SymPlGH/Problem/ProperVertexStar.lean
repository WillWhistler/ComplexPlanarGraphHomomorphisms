module

public import SymPlGH.Problem.ProperArcFamilyIsotopy
public import PlanarHom.PolygonalArc

/-!
# Proper vertex stars in closed disks

Two branches of a vertex star form a proper crosscut. The crosscut's
two halves retain the original parameters of the two branches.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- Simple named arcs from one interior vertex to a disk frontier, with no
common point away from the vertex. -/
structure ProperVertexStar (A : Type*) (H : Plane ≃ₜ Plane) (root : Plane) (exit : A → Plane) where
  arm : ∀ i, Path root (exit i)
  rootInside : root ∈ interior (homeomorphicClosedDisk H)
  exitOn : ∀ i, exit i ∈ frontier (homeomorphicClosedDisk H)
  simple : ∀ i, Function.Injective (arm i)
  inside : ∀ i (t : I), t < 1 → arm i t ∈ interior (homeomorphicClosedDisk H)
  apart : Pairwise fun i j => range (arm i) ∩ range (arm j) ⊆ {root}

namespace ProperVertexStar

variable {A : Type*} {H : Plane ≃ₜ Plane} {root : Plane} {exit : A → Plane}
variable (S : ProperVertexStar A H root exit)

include S in
/-- The marked boundary endpoints of different branches are distinct. -/
theorem exit_injective : Function.Injective exit := by
  intro i j same
  by_contra different
  have atRoot := S.apart different (show exit i ∈ range (S.arm i) ∩ range (S.arm j) from
    ⟨(S.arm i).target_mem_range,by simp [same]⟩)
  apply (S.exitOn i).2
  rw [mem_singleton_iff.mp atRoot]
  exact S.rootInside

/-- A positive parameter of one branch does not lie on a different branch. -/
theorem arm_not_mem_range (i j : A) (different : i ≠ j) (t : I) (positive : t ≠ 0) :
    S.arm i t ∉ range (S.arm j) := by
  intro hit
  have atRoot := mem_singleton_iff.mp (S.apart different ⟨mem_range_self t,hit⟩)
  exact positive (S.simple i (atRoot.trans (S.arm i).source.symm))

/-- The reverse of the first arm followed by the second arm. -/
def crosscut (i j : A) : Path (exit i) (exit j) := (S.arm i).symm.trans (S.arm j)

/-- The crosscut through arms `i` and `j` has the union of the two arms as range. -/
theorem crosscut_range (i j : A) :
    range (S.crosscut i j) = range (S.arm i) ∪ range (S.arm j) := by
  rw [crosscut,Path.trans_range,Path.symm_range]

/-- The crosscut through two distinct arms is injective. -/
theorem crosscut_injective {i j : A} (different : i ≠ j) :
    Function.Injective (S.crosscut i j) := by
  apply Polygonal.path_trans_injective (S.arm i).symm (S.arm j)
    ((S.simple i).comp unitInterval.symm_bijective.injective)
    (S.simple j)
  intro p first second
  rw [Path.symm_range] at first
  exact mem_singleton_iff.mp (S.apart different ⟨first,second⟩)

/-- The interior points of a crosscut lie inside the disk. -/
theorem crosscut_inside (i j : A) (t : I) (mid : Inside t) :
    S.crosscut i j t ∈ interior (homeomorphicClosedDisk H) := by
  rw [← (S.crosscut i j).extend_extends' t]
  by_cases first : (t : ℝ) ≤ 1/2
  · rw [crosscut,Path.extend_trans_of_le_half _ _ first,Path.extend_symm_apply]
    have ht : 1 - 2 * (t : ℝ) ∈ (Icc 0 1 : Set ℝ) := ⟨by linarith, by linarith [mid.1]⟩
    rw [Path.extend_apply _ ht]
    exact S.inside i ⟨_,ht⟩ (show 1 - 2 * (t : ℝ) < 1 by linarith [mid.1])
  · rw [crosscut,Path.extend_trans_of_half_le _ _ (le_of_lt (lt_of_not_ge first))]
    have ht : 2 * (t : ℝ) - 1 ∈ (Icc 0 1 : Set ℝ) := ⟨by linarith, by linarith [mid.2]⟩
    rw [Path.extend_apply _ ht]
    exact S.inside j ⟨_,ht⟩ (show 2 * (t : ℝ) - 1 < 1 by linarith [mid.2])

/-- Time on the first half of a crosscut corresponding to a named arm time. -/
def firstCrosscutTime (t : I) : I :=
  ⟨(1 - (t : ℝ))/2, by constructor <;> linarith [t.2.1,t.2.2]⟩

/-- Time on the second half of a crosscut corresponding to a named arm time. -/
def lastCrosscutTime (t : I) : I :=
  ⟨(1 + (t : ℝ))/2, by constructor <;> linarith [t.2.1,t.2.2]⟩

/-- The crosscut follows the first arm in its first half. -/
@[simp] theorem crosscut_firstTime (i j : A) (t : I) :
    S.crosscut i j (firstCrosscutTime t) = S.arm i t := by
  rw [← (S.crosscut i j).extend_extends',crosscut,Path.extend_trans_of_le_half,
    Path.extend_symm_apply]
  · have time : 1 - 2 * (firstCrosscutTime t : ℝ) = (t : ℝ) := by
      dsimp [firstCrosscutTime]
      ring
    rw [time,Path.extend_extends']
  · dsimp [firstCrosscutTime]
    linarith [t.2.1]

/-- The crosscut from arm `i` to arm `j` ends along arm `j`. -/
@[simp] theorem crosscut_lastTime (i j : A) (t : I) :
    S.crosscut i j (lastCrosscutTime t) = S.arm j t := by
  rw [← (S.crosscut i j).extend_extends',crosscut,Path.extend_trans_of_half_le]
  · have time : 2 * (lastCrosscutTime t : ℝ) - 1 = (t : ℝ) := by
      dsimp [lastCrosscutTime]
      ring
    rw [time,Path.extend_extends']
  · dsimp [lastCrosscutTime]
    linarith [t.2.1]

end ProperVertexStar

end PlanarHom.MultiGraph
