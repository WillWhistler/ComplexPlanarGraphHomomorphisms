module

public import SymPlGH.Problem.ClosedDiskFirstExit
public import SymPlGH.Problem.RadialVertexStar
public import PlanarHom.PlanarityLRRealizationGermPieces
public import PlanarHom.RadialPottsAssemblyRibbonMiddle

/-!
# First-exit vertex stars of an ordinary drawing

Each arm is an affine restriction of its original directed edge
occurrence. The two directions of a loop use disjoint open halves.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn Set unitInterval RibbonDrawing

variable {V E : Type*} {G : MultiGraph V E}

private theorem dartPath_zero_exact (D : PlaneDrawing G) (a : Dart E) :
    D.dartPath a 0 = D.point (G.dartPair a).1 := by
  rcases a with ⟨e, forward⟩
  cases forward <;> simp [PlaneDrawing.dartPath,dartPair,D.curve_zero,D.curve_one]

private theorem dartPath_oriented (D : PlaneDrawing G) (a : Dart E) (t : I) :
    D.dartPath a t = D.curve a.1 (orientedTime (!a.2) t) := by
  rcases a with ⟨e, forward⟩
  cases forward <;> rfl

private theorem half_dartPath_eq (D : PlaneDrawing G) (a : Dart E) :
    D.dartPath a half = D.curve a.1 half := by
  rw [dartPath_oriented]
  congr 1
  cases a.2 <;> apply Subtype.ext
  · change (1 : ℝ) - 1/2 = 1/2
    norm_num
  · rfl

/-- A prefix of the actual outgoing dart ends at its first disk frontier
point, strictly before the midpoint of the original edge. -/
theorem exists_dart_firstExit (D : PlaneDrawing G) (H : Plane ≃ₜ Plane) (a : Dart E)
    (startsInside : D.point (G.dartPair a).1 ∈ interior (homeomorphicClosedDisk H))
    (midpointOutside : D.curve a.1 half ∉ homeomorphicClosedDisk H) :
    ∃ c : I, 0 < c ∧ c < half ∧
      D.dartPath a c ∈ frontier (homeomorphicClosedDisk H) ∧
      ∀ t : I, t < c → D.dartPath a t ∈ interior (homeomorphicClosedDisk H) := by
  let outgoing := (D.dartPath a).comp (middleParameter 0 half bot_le)
  have toHalf : (0 : I) < half := half_inside.1
  have increasing : StrictMono (middleParameter 0 half bot_le) :=
    middleParameter_strictMono _ _ toHalf
  have start : outgoing 0 ∈ H '' Metric.ball (0 : Plane) 1 := by
    rw [← homeomorphicClosedDisk_interior_eq]
    simpa [outgoing,dartPath_zero_exact] using startsInside
  have ends : outgoing 1 ∉ H '' Metric.closedBall (0 : Plane) 1 := by
    change outgoing 1 ∉ homeomorphicClosedDisk H
    simpa [outgoing,half_dartPath_eq] using midpointOutside
  obtain ⟨s,between,on,before⟩ := exists_closedDisk_firstExit H 1 outgoing start ends
  let c := middleParameter 0 half bot_le s
  refine ⟨c,?_,?_,?_,?_⟩
  · simpa [c] using increasing (show (0 : I) < s from between.1)
  · simpa [c] using increasing (show s < (1 : I) from between.2)
  · rw [homeomorphicClosedDisk_frontier_eq]
    exact on
  · intro t earlier
    have below : t ≤ half := (earlier.trans (by
      simpa [c] using increasing (show s < (1 : I) from between.2))).le
    obtain ⟨r,read⟩ := middleParameter_surjective_Icc 0 half toHalf bot_le below
    have rFirst : r < s := increasing.lt_iff_lt.mp (read.symm ▸ earlier)
    rw [homeomorphicClosedDisk_interior_eq,← read]
    exact before r rFirst

/-- The original open initial halves have separate occurrence and time keys.
Opposite directions on the same loop use opposite sides of its midpoint. -/
theorem dartPath_initialHalf_injective (D : PlaneDrawing G) {a b : Dart E} {s t : I}
    (sPos : 0 < s) (tPos : 0 < t) (sHalf : s < half) (tHalf : t < half)
    (same : D.dartPath a s = D.dartPath b t) : a = b ∧ s = t := by
  rw [dartPath_oriented,dartPath_oriented] at same
  have sInside : Inside s := ⟨sPos,(show (s : ℝ) < (half : ℝ) from sHalf).trans half_inside.2⟩
  have tInside : Inside t := ⟨tPos,(show (t : ℝ) < (half : ℝ) from tHalf).trans half_inside.2⟩
  obtain ⟨edges,times⟩ := D.interior_injective _ _ _ _
    (orientedTime_inside _ _ sInside) (orientedTime_inside _ _ tInside) same
  have orientations : a.2 = b.2 := by
    have equal := congrArg Subtype.val times
    have sShort : (s : ℝ) < 1/2 := sHalf
    have tShort : (t : ℝ) < 1/2 := tHalf
    cases ha : a.2 <;> cases hb : b.2
    · rfl
    · rw [ha,hb] at equal
      change 1 - (s : ℝ) = (t : ℝ) at equal
      linarith
    · rw [ha,hb] at equal
      change (s : ℝ) = 1 - (t : ℝ) at equal
      linarith
    · rfl
  exact ⟨Prod.ext edges orientations,orientedTime_injective _ (orientations ▸ times)⟩

/-- A finite star of literal first-exit slices, indexed by all outgoing
darts of one old vertex. Each arm's parameter is read in the original
oriented edge. -/
theorem exists_firstExitVertexStar (D : PlaneDrawing G) (H : Plane ≃ₜ Plane) (v : V)
    (vInside : D.point v ∈ interior (homeomorphicClosedDisk H))
    (midpointOutside : ∀ a : {a : Dart E // (G.dartPair a).1 = v},
      D.curve a.val.1 half ∉ homeomorphicClosedDisk H) :
    ∃ c : {a : Dart E // (G.dartPair a).1 = v} → I,
      ∃ positive : ∀ a, 0 < c a,
        (∀ a, c a < half) ∧
        ∃ S : ProperVertexStar {a : Dart E // (G.dartPair a).1 = v} H (D.point v)
            (fun a => D.dartPath a.val (c a)),
          (∀ a (t : I), S.arm a t = D.dartPath a.val (middleParameter 0 (c a) (positive a).le t)) ∧
          ∀ a (t : I), t < c a → D.dartPath a.val t ∈ interior (homeomorphicClosedDisk H) := by
  classical
  let A := {a : Dart E // (G.dartPair a).1 = v}
  have exits (a : A) := D.exists_dart_firstExit H a.val (by rw [a.prop]; exact vInside) (midpointOutside a)
  choose c hc using exits
  have positive (a : A) : 0 < c a := (hc a).1
  have short (a : A) : c a < half := (hc a).2.1
  let time (a : A) := middleParameter 0 (c a) (positive a).le
  have increasing (a : A) : StrictMono (time a) := middleParameter_strictMono _ _ (positive a)
  have atStart (a : A) : time a 0 = 0 := middleParameter_zero _ _ _
  have atExit (a : A) : time a 1 = c a := middleParameter_one _ _ _
  have start (a : A) : D.dartPath a.val 0 = D.point v :=
    (D.dartPath_zero_exact a.val).trans (congrArg D.point a.prop)
  let arm (a : A) : Path (D.point v) (D.dartPath a.val (c a)) :=
    ⟨(D.dartPath a.val).comp (time a),by
      change D.dartPath a.val (time a 0) = D.point v
      rw [atStart,start],by
      change D.dartPath a.val (time a 1) = D.dartPath a.val (c a)
      rw [atExit]⟩
  have timePos (a : A) {t : I} (off : t ≠ 0) : 0 < time a t := by
    rw [← atStart a]
    exact increasing a (lt_of_le_of_ne bot_le off.symm)
  have timeShort (a : A) (t : I) : time a t < half := by
    apply lt_of_le_of_lt _ (short a)
    rw [← atExit a]
    exact (increasing a).monotone le_top
  have offRoot (a : A) {t : I} (off : t ≠ 0) : arm a t ≠ D.point v := by
    change D.dartPath a.val (time a t) ≠ D.point v
    rw [dartPath_oriented]
    have short : (time a t : ℝ) < (half : ℝ) := timeShort a t
    exact D.interior_avoids _ _ (orientedTime_inside _ _
      ⟨timePos a off,short.trans half_inside.2⟩) v
  have equalPositive {a b : A} {s t : I} (sOff : s ≠ 0) (tOff : t ≠ 0)
      (equal : arm a s = arm b t) : a = b ∧ time a s = time b t := by
    obtain ⟨darts,times⟩ := D.dartPath_initialHalf_injective (timePos a sOff) (timePos b tOff)
      (timeShort a s) (timeShort b t) equal
    exact ⟨Subtype.ext darts,times⟩
  refine ⟨c,positive,short,⟨arm,vInside,fun a => (hc a).2.2.1,?_,?_,?_⟩,
    fun _ _ => rfl,fun a => (hc a).2.2.2⟩
  · intro a s t equal
    by_cases sZero : s = 0
    · by_contra different
      exact offRoot a (fun tZero => different (sZero.trans tZero.symm))
        (equal.symm.trans (sZero ▸ (arm a).source))
    · have tOff : t ≠ 0 := fun tZero => offRoot a sZero (equal.trans (tZero ▸ (arm a).source))
      exact (increasing a).injective (equalPositive sZero tOff equal).2
  · intro a t before
    apply (hc a).2.2.2
    rw [← atExit a]
    exact increasing a before
  · intro a b distinct p both
    obtain ⟨s,rfl⟩ := both.1
    obtain ⟨t,equal⟩ := both.2
    by_cases sZero : s = 0
    · exact mem_singleton_iff.mpr (sZero ▸ (arm a).source)
    · have tOff : t ≠ 0 := fun tZero => offRoot a sZero
        (equal.symm.trans (tZero ▸ (arm b).source))
      exact (distinct (equalPositive sZero tOff equal.symm).1).elim

end PlanarHom.MultiGraph.PlaneDrawing
