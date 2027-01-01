module

public import SymPlGH.Problem.BoundaryWindingReplacement
public import SymPlGH.Problem.RoundRimReverse
public import SymPlGH.Problem.RoundRimRecut
public import PlanarHom.RadialPottsAssemblyRibbonMiddle

/-!
# Winding the two actual sides of a split boundary

Breaking a positively traversed rim into two arcs keeps its winding
in both traversal directions. The proof uses the original circle
clock on each arc and concatenates those clocks.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval PlaneOrientation RibbonDrawing

/-- A full physical rim based at its specified circle angle. -/
def chartRimLoop (H : Plane ≃ₜ Plane) (base : Circle) : Path (roundRimPoint H base) (roundRimPoint H base) :=
  ⟨roundRimTraversal H base,roundRimTraversal_zero H base,roundRimTraversal_one H base⟩

private def intervalClock (a b : I) : Path a b :=
  ⟨⟨Icc.convexComb a b,by fun_prop⟩,by simp,by simp⟩

/-- The original seam is the first arc in a based positive rim
and the remainder is its actual complementary arc. -/
structure ChartRimSplit (H : Plane ≃ₜ Plane) (a b : Plane) where
  base : Circle
  time : I
  proper : Inside time
  starts : roundRimPoint H base = a
  stops : roundRimTraversal H base time = b

namespace ChartRimSplit

variable {H : Plane ≃ₜ Plane} {a b : Plane}

/-- The positive cap from its old start to its old finish. -/
def first (S : ChartRimSplit H a b) : Path a b :=
  ((chartRimLoop H S.base).subpath 0 S.time).cast
    (S.starts.symm.trans (roundRimTraversal_zero H S.base).symm) S.stops.symm

/-- The positive remainder, starting immediately after the cap. -/
def rest (S : ChartRimSplit H a b) : Path b a :=
  ((chartRimLoop H S.base).subpath S.time 1).cast S.stops.symm
    (S.starts.symm.trans (roundRimTraversal_one H S.base).symm)

variable (S : ChartRimSplit H a b)

/-- The first side follows the rim traversal from the base to the split time. -/
@[simp] theorem first_apply (t : I) :
    S.first t = roundRimTraversal H S.base (Icc.convexComb 0 S.time t) := rfl

/-- The rest of a rim split traverses the rim from the split time to the end. -/
@[simp] theorem rest_apply (t : I) :
    S.rest t = roundRimTraversal H S.base (Icc.convexComb S.time 1 t) := rfl

private theorem split_clock (t : I) : roundRimTraversal H S.base
    (((intervalClock 0 S.time).trans (intervalClock S.time 1)) t) = (S.first.trans S.rest) t := by
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs <;> rfl

/-- The cap is exactly the first closed parameter interval. -/
theorem first_range : range S.first = roundRimTraversal H S.base '' Icc (0 : I) S.time :=
  (chartRimLoop H S.base).range_subpath_of_le 0 S.time bot_le

/-- The exposed remainder is the terminal parameter interval. -/
theorem rest_range : range S.rest = roundRimTraversal H S.base '' Icc S.time (1 : I) :=
  (chartRimLoop H S.base).range_subpath_of_le S.time 1 le_top

/-- The two arcs cover the entire original disk rim. -/
theorem rim (S : ChartRimSplit H a b) :
    frontier (homeomorphicClosedDisk H) = range S.rest ∪ range S.first := by
  rw [S.first_range,S.rest_range,← image_union]
  have interval : Icc S.time (1 : I) ∪ Icc (0 : I) S.time = univ := by
    ext t
    simp only [mem_union,mem_Icc,mem_univ,iff_true]
    exact (le_total S.time t).imp (fun after => ⟨after,le_top⟩) (fun earlier => ⟨bot_le,earlier⟩)
  rw [interval,image_univ,roundRimTraversal_range]

/-- Only the two original seam tips occur on both arcs. -/
theorem meets : range S.rest ∩ range S.first ⊆ ({a,b} : Set Plane) := by
  rw [S.rest_range,S.first_range]
  rintro p ⟨⟨u,⟨later,_⟩,atU⟩,⟨v,⟨_,earlier⟩,atV⟩⟩
  have same := atU.trans atV.symm
  have short : v < 1 := earlier.trans_lt S.proper.2
  rcases lt_or_eq_of_le (show u ≤ 1 from le_top) with inside | atEnd
  · have sameTime := roundRimTraversal_injOn_before_end H S.base inside short same
    have atCut : u = S.time := le_antisymm (sameTime.symm ▸ earlier) later
    exact Or.inr (mem_singleton_iff.mpr (atU.symm.trans ((congrArg (roundRimTraversal H S.base) atCut).trans S.stops)))
  · exact Or.inl (atU.symm.trans ((congrArg (roundRimTraversal H S.base) atEnd).trans
       ((roundRimTraversal_one H S.base).trans S.starts)))

private theorem comb_middle (u v t : I) (order : u ≤ v) :
    Icc.convexComb u v t = middleParameter u v order t := by
  apply Subtype.ext
  rw [Icc.coe_convexComb]
  change (1-(t : ℝ))*(u : ℝ)+(t : ℝ)*(v : ℝ) = (u : ℝ)+((v : ℝ)-(u : ℝ))*(t : ℝ)
  ring

/-- The rest of a rim split is injective. -/
theorem rest_simple : Function.Injective S.rest := by
  intro s t equal
  have positive (u : I) : 0 < Icc.convexComb S.time (1 : I) u := by
    rw [comb_middle S.time (1 : I) u le_top]
    exact S.proper.1.trans_le (middleParameter_bounds _ _ _ _).1
  let d := Icc.convexComb S.time (1 : I) s
  let e := Icc.convexComb S.time (1 : I) t
  have read : roundRimTraversal H S.base d = roundRimTraversal H S.base e := equal
  have matchTime : d = e := by
    rcases lt_or_eq_of_le (show d ≤ 1 from le_top) with left | dEnd
    · rcases lt_or_eq_of_le (show e ≤ 1 from le_top) with right | eEnd
      · exact roundRimTraversal_injOn_before_end H S.base left right read
      · have atZero : roundRimTraversal H S.base d = roundRimTraversal H S.base 0 :=
          read.trans (eEnd ▸ (roundRimTraversal_one H S.base).trans (roundRimTraversal_zero H S.base).symm)
        exact ((positive s).ne' (roundRimTraversal_injOn_before_end H S.base left (show (0 : I) < 1 from zero_lt_one) atZero)).elim
    · rcases lt_or_eq_of_le (show e ≤ 1 from le_top) with right | eEnd
      · have atZero : roundRimTraversal H S.base e = roundRimTraversal H S.base 0 :=
          read.symm.trans (dEnd ▸ (roundRimTraversal_one H S.base).trans (roundRimTraversal_zero H S.base).symm)
        exact ((positive t).ne' (roundRimTraversal_injOn_before_end H S.base right (show (0 : I) < 1 from zero_lt_one) atZero)).elim
      · exact dEnd.trans eEnd.symm
  change Icc.convexComb S.time (1 : I) s = Icc.convexComb S.time (1 : I) t at matchTime
  rw [comb_middle S.time (1 : I) s le_top,comb_middle S.time (1 : I) t le_top] at matchTime
  exact (middleParameter_strictMono _ _ S.proper.2).injective matchTime

/-- The split loop has the orientation of the original chart. -/
theorem winding (z : Plane) (inside : z ∈ interior (homeomorphicClosedDisk H))
    (away : z ∉ range (S.first.trans S.rest)) : windingOfLoop (S.first.trans S.rest) z away = planeSign H := by
  let clock := (intervalClock 0 S.time).trans (intervalClock S.time 1)
  have outside : z ∉ range (roundRimTraversal H S.base) := by
    rintro ⟨t,rfl⟩
    exact (roundRimTraversal_on_frontier H S.base t).2 inside
  let loop := S.first.trans S.rest
  have close := (roundRimTraversal_one H S.base).trans (roundRimTraversal_zero H S.base).symm
  have winding := boundaryPathWinding_eq_of_reparam (roundRimTraversal H S.base)
    loop.toContinuousMap close (loop.target.trans loop.source.symm) z outside away clock.toContinuousMap
    clock.source clock.target (S.split_clock)
  exact winding.symm.trans (boundaryPathWinding_roundRim_inside H S.base z inside)

end ChartRimSplit
end PlanarHom.MultiGraph
