module

public import SymPlGH.Problem.BasedRimChart

/-!
# A four-side chart based at the upper left corner

The exact times of the four sides preserve their linear lane
coordinates. A marked coupon can use these times directly.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval

private def unitClamp (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem unitClamp_of_lt {x : ℝ} (lo : x ≤ 0) : unitClamp x = 0 :=
  max_eq_left ((min_le_right _ _).trans lo)

private theorem unitClamp_of_gt {x : ℝ} (hi : 1 ≤ x) : unitClamp x = 1 := by
  simp only [unitClamp,min_eq_left hi,max_eq_right zero_le_one]

private theorem unitClamp_of_le {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) : unitClamp x = x := by
  simp only [unitClamp,min_eq_right hi,max_eq_right lo]

private def squareCornerPoint (t : ℝ) : Plane :=
  (-1+2*unitClamp (4*t-1)-2*unitClamp (4*t-3),1-2*unitClamp (4*t)+2*unitClamp (4*t-2))

private theorem squareCornerPoint_left {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1/4) :
    squareCornerPoint t = (-1,1-8*t) := by
  unfold squareCornerPoint
  rw [unitClamp_of_lt (show 4*t-1 ≤ 0 by linarith),
    unitClamp_of_lt (show 4*t-3 ≤ 0 by linarith),
    unitClamp_of_le (show 0 ≤ 4*t by linarith) (show 4*t ≤ 1 by linarith),
    unitClamp_of_lt (show 4*t-2 ≤ 0 by linarith)]
  apply Prod.ext <;> dsimp only <;> ring

private theorem squareCornerPoint_bottom {t : ℝ} (lo : 1/4 ≤ t) (hi : t ≤ 1/2) :
    squareCornerPoint t = (-3+8*t,-1) := by
  unfold squareCornerPoint
  rw [unitClamp_of_le (show 0 ≤ 4*t-1 by linarith) (show 4*t-1 ≤ 1 by linarith),
    unitClamp_of_lt (show 4*t-3 ≤ 0 by linarith),
    unitClamp_of_gt (show 1 ≤ 4*t by linarith),
    unitClamp_of_lt (show 4*t-2 ≤ 0 by linarith)]
  apply Prod.ext <;> dsimp only <;> ring

private theorem squareCornerPoint_right {t : ℝ} (lo : 1/2 ≤ t) (hi : t ≤ 3/4) :
    squareCornerPoint t = (1,-5+8*t) := by
  unfold squareCornerPoint
  rw [unitClamp_of_gt (show 1 ≤ 4*t-1 by linarith),
    unitClamp_of_lt (show 4*t-3 ≤ 0 by linarith),
    unitClamp_of_gt (show 1 ≤ 4*t by linarith),
    unitClamp_of_le (show 0 ≤ 4*t-2 by linarith) (show 4*t-2 ≤ 1 by linarith)]
  apply Prod.ext <;> dsimp only <;> ring

private theorem squareCornerPoint_top {t : ℝ} (lo : 3/4 ≤ t) (hi : t ≤ 1) :
    squareCornerPoint t = (7-8*t,1) := by
  unfold squareCornerPoint
  rw [unitClamp_of_gt (show 1 ≤ 4*t-1 by linarith),
    unitClamp_of_le (show 0 ≤ 4*t-3 by linarith) (show 4*t-3 ≤ 1 by linarith),
    unitClamp_of_gt (show 1 ≤ 4*t by linarith),
    unitClamp_of_gt (show 1 ≤ 4*t-2 by linarith)]
  apply Prod.ext <;> dsimp only <;> ring

private theorem unitSquare_frontier (p : Plane) :
    p ∈ frontier (homeomorphicClosedDisk (Homeomorph.refl Plane)) ↔
      |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ (|p.1| = 1 ∨ |p.2| = 1) := by
  rw [homeomorphicClosedDisk_frontier_eq]
  change p ∈ id '' Metric.sphere (0 : Plane) 1 ↔ _
  rw [Set.image_id,Metric.mem_sphere,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor
  · intro eq
    exact ⟨eq ▸ le_max_left _ _,eq ▸ le_max_right _ _,(max_choice _ _).imp
      (fun read => read.symm.trans eq) (fun read => read.symm.trans eq)⟩
  · rintro ⟨left,right,ends⟩
    exact le_antisymm (max_le left right) (ends.elim
      (fun eq => eq ▸ le_max_left _ _) (fun eq => eq ▸ le_max_right _ _))

private theorem squareCornerPoint_simple : InjOn (fun t : I => squareCornerPoint t) {t : I | t < 1} := by
  intro s hs t ht read
  apply Subtype.ext
  have zones (v : I) (live : v < 1) :
      ((v : ℝ) < 1/4 ∧ squareCornerPoint v = (-1,1-8*(v : ℝ))) ∨
      ((1/4 : ℝ) ≤ v ∧ (v : ℝ) < 1/2 ∧ squareCornerPoint v = (-3+8*(v : ℝ),-1)) ∨
      ((1/2 : ℝ) ≤ v ∧ (v : ℝ) < 3/4 ∧ squareCornerPoint v = (1,-5+8*(v : ℝ))) ∨
      ((3/4 : ℝ) ≤ v ∧ (v : ℝ) < 1 ∧ squareCornerPoint v = (7-8*(v : ℝ),1)) := by
    by_cases a : (v : ℝ) < 1/4
    · exact Or.inl ⟨a,squareCornerPoint_left v.prop.1 a.le⟩
    by_cases b : (v : ℝ) < 1/2
    · exact Or.inr (Or.inl ⟨le_of_not_gt a,b,squareCornerPoint_bottom (le_of_not_gt a) b.le⟩)
    by_cases c : (v : ℝ) < 3/4
    · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_gt b,c,squareCornerPoint_right (le_of_not_gt b) c.le⟩))
    exact Or.inr (Or.inr (Or.inr ⟨le_of_not_gt c,live,squareCornerPoint_top (le_of_not_gt c) v.prop.2⟩))
  rcases zones s hs with ⟨s1,sRead⟩ | ⟨s0,s1,sRead⟩ | ⟨s0,s1,sRead⟩ | ⟨s0,s1,sRead⟩ <;>
    rcases zones t ht with ⟨t1,tRead⟩ | ⟨t0,t1,tRead⟩ | ⟨t0,t1,tRead⟩ | ⟨t0,t1,tRead⟩ <;>
    change squareCornerPoint (s : ℝ) = squareCornerPoint (t : ℝ) at read <;>
    rw [sRead,tRead] at read <;> simp only [Prod.mk.injEq] at read <;> linarith [read.1,read.2]

private theorem squareCornerPoint_boundary :
    range (fun t : I => squareCornerPoint t) = frontier (homeomorphicClosedDisk (Homeomorph.refl Plane)) := by
  ext p
  rw [unitSquare_frontier]
  constructor
  · rintro ⟨t,rfl⟩
    change |(squareCornerPoint t).1| ≤ 1 ∧ |(squareCornerPoint t).2| ≤ 1 ∧
      (|(squareCornerPoint t).1| = 1 ∨ |(squareCornerPoint t).2| = 1)
    by_cases a : (t : ℝ) ≤ 1/4
    · rw [squareCornerPoint_left t.prop.1 a]
      exact ⟨by norm_num,abs_le.mpr ⟨by linarith,by linarith [t.prop.1]⟩,Or.inl (by norm_num)⟩
    by_cases b : (t : ℝ) ≤ 1/2
    · rw [squareCornerPoint_bottom (le_of_not_ge a) b]
      exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by norm_num,Or.inr (by norm_num)⟩
    by_cases c : (t : ℝ) ≤ 3/4
    · rw [squareCornerPoint_right (le_of_not_ge b) c]
      exact ⟨by norm_num,abs_le.mpr ⟨by linarith,by linarith⟩,Or.inl (by norm_num)⟩
    · rw [squareCornerPoint_top (le_of_not_ge c) t.prop.2]
      exact ⟨abs_le.mpr ⟨by linarith [t.prop.2],by linarith⟩,by norm_num,Or.inr (by norm_num)⟩
  · rcases p with ⟨x,y⟩
    rintro ⟨xBounds,yBounds,outer⟩
    obtain ⟨xLo,xHi⟩ := abs_le.mp xBounds
    obtain ⟨yLo,yHi⟩ := abs_le.mp yBounds
    rcases outer with xEdge | yEdge
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp xEdge with rfl | rfl
      · refine ⟨⟨(5+y)/8,by constructor <;> linarith⟩,?_⟩
        change squareCornerPoint ((5+y)/8) = (1,y)
        rw [squareCornerPoint_right (by linarith) (by linarith)]
        exact Prod.ext rfl (by dsimp; ring)
      · refine ⟨⟨(1-y)/8,by constructor <;> linarith⟩,?_⟩
        change squareCornerPoint ((1-y)/8) = (-1,y)
        rw [squareCornerPoint_left (by linarith) (by linarith)]
        exact Prod.ext rfl (by dsimp; ring)
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp yEdge with rfl | rfl
      · refine ⟨⟨(7-x)/8,by constructor <;> linarith⟩,?_⟩
        change squareCornerPoint ((7-x)/8) = (x,1)
        rw [squareCornerPoint_top (by linarith) (by linarith)]
        exact Prod.ext (by dsimp; ring) rfl
      · refine ⟨⟨(3+x)/8,by constructor <;> linarith⟩,?_⟩
        change squareCornerPoint ((3+x)/8) = (x,-1)
        rw [squareCornerPoint_bottom (by linarith) (by linarith)]
        exact Prod.ext (by dsimp; ring) rfl

/-- The square chart reads one increasing turn, starting at the
upper left corner and keeping every original side coordinate. -/
theorem exists_squareCornerClock :
    ∃ H : Plane ≃ₜ Plane,
      homeomorphicClosedDisk H = homeomorphicClosedDisk (Homeomorph.refl Plane) ∧
      (∀ t : I, (t : ℝ) ≤ 1/4 → roundRimTraversal H 1 t = (-1,1-8*(t : ℝ))) ∧
      (∀ t : I, 1/4 ≤ (t : ℝ) → (t : ℝ) ≤ 1/2 → roundRimTraversal H 1 t = (-3+8*(t : ℝ),-1)) ∧
      (∀ t : I, 1/2 ≤ (t : ℝ) → (t : ℝ) ≤ 3/4 → roundRimTraversal H 1 t = (1,-5+8*(t : ℝ))) ∧
      ∀ t : I, 3/4 ≤ (t : ℝ) → roundRimTraversal H 1 t = (7-8*(t : ℝ),1) := by
  let P : Path ((-1,1) : Plane) ((-1,1) : Plane) :=
    ⟨⟨fun t => squareCornerPoint t,by unfold squareCornerPoint unitClamp; fun_prop⟩,
      by change squareCornerPoint 0 = _; rw [squareCornerPoint_left (by norm_num) (by norm_num)]; norm_num,
      by change squareCornerPoint 1 = _; rw [squareCornerPoint_top (by norm_num) (by norm_num)]; norm_num⟩
  let rim : BasedRimWord (fun _ : Unit => (0 : Plane)) ∅ (frontier
      (homeomorphicClosedDisk (Homeomorph.refl Plane))) (-1,1) [] :=
    ⟨P,squareCornerPoint_simple,squareCornerPoint_boundary,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,by simp⟩
  obtain ⟨H,disk,read⟩ := rim.exists_roundChart
  exact ⟨H,disk,fun t hi => (read t).trans (squareCornerPoint_left t.prop.1 hi),
    fun t lo hi => (read t).trans (squareCornerPoint_bottom lo hi),
    fun t lo hi => (read t).trans (squareCornerPoint_right lo hi),
    fun t lo => (read t).trans (squareCornerPoint_top lo t.prop.2)⟩

end PlanarHom.MultiGraph
