module

public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves

/-!
# Split an even plane map at a degree-two parallel petal

First split the two-dart vertex into two unary ends. The two faces
beside it join. Splitting the opposite vertex at the two old
successors separates the new unary ends into different plane
components. The two paired edges retain their original darts.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation

variable {D : Type*} [Fintype D] [DecidableEq D] (S : PermutationSystem D)

/-- The two original edges remain attached to their own side of the
cut. Their degree-two endpoint is split into two unary vertices. -/
def splitParallelPetal (d : D) : PermutationSystem D :=
  (S.swapLeft d (S.left d)).swapLeft
    (S.left (S.right d)) (S.left (S.right (S.left d)))

/-- A successor swap outside an orbit leaves the orbit intact. -/
theorem sameCycle_swap_away {p : Perm D} {d e x y : D}
    (awayD : ¬p.SameCycle x d) (awayE : ¬p.SameCycle x e) (same : p.SameCycle x y) :
    (Equiv.swap d e * p).SameCycle x y := by
  obtain ⟨n, read⟩ := same.exists_nat_pow_eq
  refine ⟨n, ?_⟩
  rw [zpow_natCast, ← read]
  clear read same y
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
    have reachable : p.SameCycle x (p ((p ^ n) x)) :=
      ⟨(n + 1 : ℕ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]⟩
    have missesD : p ((p ^ n) x) ≠ d := by
      intro hit
      exact awayD (by simpa only [hit] using reachable)
    have missesE : p ((p ^ n) x) ≠ e := by
      intro hit
      exact awayE (by simpa only [hit] using reachable)
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne missesD missesE

/-- The two ends of a parallel petal separate into different components
after the two indicated splits. Planarity and the exact component
count use only the original checkerboard map. -/
theorem splitParallelPetal_plane_components
    (C : S.CheckerboardColouring) (plane : S.planarEulerMeasure = 0)
    (d : D) (two : TwoDartCycle S.left d)
    (parallel : S.left.SameCycle (S.right d) (S.right (S.left d))) :
    let split := S.splitParallelPetal d
    split.planarEulerMeasure = 0 ∧ split.componentCount = S.componentCount + 1 ∧
      ¬split.Connected (S.right d) (S.right (S.left d)) := by
  let e := S.left d
  let a := S.right d
  let b := S.right e
  let x := S.left a
  let y := S.left b
  let cut := S.swapLeft d e
  let split := cut.swapLeft x y
  let face := S.left * S.right
  let cutFace := cut.left * cut.right
  let _ : LinearOrder D := LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  have fixed : ∀ z, S.right z ≠ z := C.pair_fixed_point_free
  have cutPlane : cut.planarEulerMeasure = 0 := by
    have nonneg := cut.planarEulerMeasure_nonnegative C.pairInvolutive fixed
    have le := S.eulerPotential_swapLeft_le_of_left_sameCycle
      (TwoDartCycle.sameCycle_next (p := S.left) (d := d))
    change cut.eulerPotential ≤ S.eulerPotential at le
    unfold planarEulerMeasure at plane nonneg ⊢
    omega
  have xSide : C.shore x = !(C.shore d) := by simp only [x, a, C.shoreAtVertex, C.shoreAcrossEdge]
  have ySide : C.shore y = !(C.shore d) := by simp only [y, b, e, C.shoreAtVertex, C.shoreAcrossEdge]
  have away (v : D) (side : C.shore v = !(C.shore d)) :
      ¬S.left.SameCycle v d ∧ ¬S.left.SameCycle v e := by
    constructor
    · intro same
      have read := (C.sameShore_of_sameVertex same).trans side
      cases bit : C.shore d <;> simp [bit] at read
    · intro same
      have read := (C.shoreAtVertex d).symm.trans ((C.sameShore_of_sameVertex same).trans side)
      cases bit : C.shore d <;> simp [bit] at read
  have xAway := away x xSide
  have yAway := away y ySide
  have aStep : cut.left a = x := by
    change Equiv.swap d e x = x
    exact Equiv.swap_apply_of_ne_of_ne
      (fun hit => xAway.1 (hit ▸ SameCycle.refl S.left x))
      (fun hit => xAway.2 (hit ▸ SameCycle.refl S.left x))
  have bStep : cut.left b = y := by
    change Equiv.swap d e y = y
    exact Equiv.swap_apply_of_ne_of_ne
      (fun hit => yAway.1 (hit ▸ SameCycle.refl S.left y))
      (fun hit => yAway.2 (hit ▸ SameCycle.refl S.left y))
  have cutProduct : cutFace = Equiv.swap d e * face := by
    change Equiv.swap d e * S.left * S.right = _
    rw [mul_assoc]
  have cutFaceJoin : cutFace.SameCycle d e := by
    rw [cutProduct]
    exact sameCycle_swap_mul_of_not_sameCycle (C.next_at_differentFace d)
  have cutFaceXY : cutFace.SameCycle x y := by
    change cutFace d = x at aStep
    change cutFace e = y at bStep
    rw [← aStep, ← bStep, sameCycle_apply_left, sameCycle_apply_right]
    exact cutFaceJoin
  have oldCycleXY : S.left.SameCycle x y :=
    sameCycle_apply_left.mpr (sameCycle_apply_right.mpr parallel)
  have cutCycleXY : cut.left.SameCycle x y :=
    sameCycle_swap_away xAway.1 xAway.2 oldCycleXY
  have distinct : x ≠ y := S.left.injective.ne (S.right.injective.ne two.distinct)
  have sep : ¬split.Connected x y := by
    intro linked
    have sameComponents := cut.componentCount_swapLeft_eq_of_connected
      (cut.connected_of_left_sameCycle cutCycleXY) linked
    change split.componentCount = cut.componentCount at sameComponents
    have moreVertices := orbitCount_swap_mul_of_sameCycle distinct cutCycleXY
    change orbitCount split.left = orbitCount cut.left + 1 at moreVertices
    have splitProduct : split.left * split.right = Equiv.swap x y * cutFace := by
      change Equiv.swap x y * cut.left * cut.right = _
      rw [mul_assoc]
    have moreFaces : orbitCount (split.left * split.right) = orbitCount cutFace + 1 := by
      rw [splitProduct]
      exact orbitCount_swap_mul_of_sameCycle distinct cutFaceXY
    have nonneg := split.planarEulerMeasure_nonnegative C.pairInvolutive fixed
    unfold planarEulerMeasure eulerPotential at cutPlane nonneg
    change (2 : ℤ) * cut.componentCount - orbitCount cut.left - orbitCount cutFace +
        (Fintype.card D / 2 : ℕ) = 0 at cutPlane
    omega
  have splitPlane : split.planarEulerMeasure = 0 := by
    have nonneg := split.planarEulerMeasure_nonnegative C.pairInvolutive fixed
    have le := cut.eulerPotential_swapLeft_le_of_left_sameCycle cutCycleXY
    change split.eulerPotential ≤ cut.eulerPotential at le
    unfold planarEulerMeasure at cutPlane nonneg ⊢
    omega
  have cutCount : cut.componentCount = S.componentCount := by
    have moreVertices := orbitCount_swap_mul_of_sameCycle two.distinct
      (TwoDartCycle.sameCycle_next (p := S.left) (d := d))
    change orbitCount cut.left = orbitCount S.left + 1 at moreVertices
    have fewerFaces : orbitCount cutFace + 1 = orbitCount face := by
      rw [cutProduct]
      exact orbitCount_swap_mul_of_not_sameCycle (C.next_at_differentFace d)
    unfold planarEulerMeasure eulerPotential at cutPlane plane
    change (2 : ℤ) * S.componentCount - orbitCount S.left - orbitCount face +
        (Fintype.card D / 2 : ℕ) = 0 at plane
    change (2 : ℤ) * cut.componentCount - orbitCount cut.left - orbitCount cutFace +
        (Fintype.card D / 2 : ℕ) = 0 at cutPlane
    omega
  have splitCount := cut.componentCount_swapLeft_eq_add_one_of_split
    (cut.connected_of_left_sameCycle cutCycleXY) sep
  have first : split.left a = y := by
    change Equiv.swap x y (cut.left a) = y
    rw [aStep, Equiv.swap_apply_left]
  have second : split.left b = x := by
    change Equiv.swap x y (cut.left b) = x
    rw [bStep, Equiv.swap_apply_right]
  have aLink : split.Connected a y :=
    Relation.EqvGen.rel _ _ (Or.inl first)
  have bLink : split.Connected b x :=
    Relation.EqvGen.rel _ _ (Or.inl second)
  change split.planarEulerMeasure = 0 ∧ split.componentCount = S.componentCount + 1 ∧ ¬split.Connected a b
  refine ⟨splitPlane, splitCount.trans (congrArg (· + 1) cutCount), ?_⟩
  intro linked
  exact sep (Relation.EqvGen.trans x b y (Relation.EqvGen.symm _ _ bLink)
    (Relation.EqvGen.trans b a y (Relation.EqvGen.symm _ _ linked) aLink))

end SymPlGH.Source.PermutationSystem
