module

public import SymPlGH.Source.CyclicRimOrder
public import PlanarHom.PlanarityCircleCrossing
public import PlanarHom.PlaneDrawingReverse
public import PlanarHom.OrderedPortTransport

/-!
# Recover the order of rim paths outside a disk

Each path joins two consecutive named sockets on the same
circle. The four endpoints of two disjoint paths cannot
alternate. The resulting cyclic order allows either orientation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open PlanarHom PlanarHom.MultiGraph PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.PlanarityCircleCrossing

abbrev CircleRimPaths.Interval := unitInterval
open CircleRimPaths

/-- A path meeting the circle only at its two specified heights. -/
structure OutsideCircleArc (center : Plane) (radius first last : ℝ) where
  path : C(Interval,Plane)
  start : path 0 = center + radius • diskMap (0,first)
  finish : path 1 = center + radius • diskMap (0,last)
  outside : ∀ t, Inside t → radius < rayLength (path t-center)

namespace OutsideCircleArc

variable {center : Plane} {radius a b c d : ℝ}

/-- The arc traversed backwards. -/
def reverse (A : OutsideCircleArc center radius a b) : OutsideCircleArc center radius b a where
  path := ⟨fun t => A.path (unitInterval.symm t),A.path.continuous.comp unitInterval.continuous_symm⟩
  start := by simpa using A.finish
  finish := by simpa using A.start
  outside t ht := A.outside _ ((inside_symm_iff _).mpr ht)

/-- The reversed rim path runs backwards. -/
@[simp] theorem reverse_apply (A : OutsideCircleArc center radius a b) (t : Interval) :
    A.reverse.path t = A.path (unitInterval.symm t) := rfl

private theorem not_interleave (positive : 0 < radius)
    (A : OutsideCircleArc center radius a b) (B : OutsideCircleArc center radius c d)
    (apart : ∀ s t, A.path s ≠ B.path t) (ac : a < c) (cb : c < b) (bd : b < d) : False := by
  obtain ⟨s,t,contact⟩ := alternating_scaledCircle_paths_intersect A.path B.path center radius positive
    ac cb bd A.start A.finish B.start B.finish A.outside B.outside
  exact apart s t contact

private theorem noncross_of_increasing (positive : 0 < radius)
    (A : OutsideCircleArc center radius a b) (B : OutsideCircleArc center radius c d)
    (apart : ∀ s t, A.path s ≠ B.path t) (ab : a < b) (cd : c < d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    PortNoncrossing a b c d := by
  simp only [PortNoncrossing,min_eq_left ab.le,max_eq_right ab.le,min_eq_left cd.le,max_eq_right cd.le]
  by_cases read : a < c
  · by_cases before : b < c
    · exact Or.inl before
    · have middle : c < b := lt_of_le_of_ne (not_lt.mp before) bc.symm
      by_cases endOrder : b < d
      · exact (not_interleave positive A B apart read middle endOrder).elim
      · exact Or.inr (Or.inr (Or.inl ⟨read,lt_of_le_of_ne (not_lt.mp endOrder) bd.symm⟩))
  · have read' : c < a := lt_of_le_of_ne (not_lt.mp read) ac.symm
    by_cases before : d < a
    · exact Or.inr (Or.inl before)
    · have middle : a < d := lt_of_le_of_ne (not_lt.mp before) ad
      by_cases endOrder : d < b
      · exact (not_interleave positive B A (fun s t => (apart t s).symm) read' middle endOrder).elim
      · exact Or.inr (Or.inr (Or.inr ⟨read',lt_of_le_of_ne (not_lt.mp endOrder) bd⟩))

/-- Disjoint exterior arcs with distinct endpoints give
nonalternating pairs in the height order at the circle cut. -/
theorem noncross (positive : 0 < radius) (A : OutsideCircleArc center radius a b)
    (B : OutsideCircleArc center radius c d) (apart : ∀ s t, A.path s ≠ B.path t)
    (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    PortNoncrossing a b c d := by
  rcases lt_or_gt_of_ne ab with ab | ba <;> rcases lt_or_gt_of_ne cd with cd | dc
  · exact noncross_of_increasing positive A B apart ab cd ac ad bc bd
  · exact (noncross_of_increasing positive A B.reverse
      (fun s t => apart s (unitInterval.symm t)) ab dc ad ac bd bc).swap_right
  · exact (noncross_of_increasing positive A.reverse B
      (fun s t => apart (unitInterval.symm s) t) ba cd bc bd ac ad).swap_left
  · exact (noncross_of_increasing positive A.reverse B.reverse
      (fun s t => apart (unitInterval.symm s) (unitInterval.symm t))
        ba dc bd bc ad ac).swap_left.swap_right

end OutsideCircleArc

variable {m : ℕ} {center : Plane} {radius : ℝ}

/-- Disjoint pairs of rim paths certify the given cyclic order
of the cut ranks, up to reversing the local disk orientation. -/
theorem rimOrder_of_disjoint_exteriorArcs
    (positive : 0 < radius) (f : Fin (m+3) ≃ Fin (m+3))
    (height : Fin (m+3) → ℝ) (sorted : StrictMono height)
    (arc : ∀ i, OutsideCircleArc center radius (height (f i)) (height (f (finRotate (m+3) i))))
    (apart : ∀ i j, i ≠ j → i ≠ finRotate (m+3) j → finRotate (m+3) i ≠ j →
      ∀ s t, (arc i).path s ≠ (arc j).path t) :
    Function.Semiconj f (finRotate (m+3)) (finRotate (m+3)) ∨
      Function.Semiconj f (finRotate (m+3)) (finRotate (m+3)).symm := by
  apply rimOrder_forward_or_backward
  intro i j distinct across along
  let next := finRotate (m+3)
  have neNext (k : Fin (m+3)) : k ≠ next k := by
    intro same
    have h := congrArg Fin.val same
    simp only [next,SymPlGH.Bridge.RotationContour.finRotate_value] at h
    split_ifs at h <;> omega
  have injective := sorted.injective.comp f.injective
  have paths := (arc i).noncross positive (arc j) (apart i j distinct across along)
    (injective.ne (neNext i)) (injective.ne (neNext j))
    (injective.ne distinct) (injective.ne across) (injective.ne along)
    (injective.ne (next.injective.ne distinct))
  exact PortNoncrossing.map_with (height ∘ f) f
    (fun {_ _} before => sorted.lt_iff_lt.mp before) paths

end SymPlGH.Source
