module

public import SymPlGH.Problem.Ribbon.RibbonOrderedCapRoster
public import SymPlGH.Problem.RoundRimRecut

/-!
# Read the endpoints and centre of each numbered cap

The consecutive measured cap interval contains its literal
centre at a strictly interior time. The original cap parameter
is allowed to traverse that interval in either direction.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing PlaneDrawing Kasteleyn

/-- The actual clocks of a finite disjoint cap row around a vertex
circle, including each cap's original middle sample. -/
structure NumberedRimCapMeasure {J : Type*} (H : Plane ≃ₜ Plane) (cap : J → C(I,Plane)) where
  base : Circle
  label : Fin (Nat.card J) ≃ J
  reverseCap : J → Bool
  first : Fin (Nat.card J) → I
  last : Fin (Nat.card J) → I
  centre : Fin (Nat.card J) → I
  firstInside : ∀ i, Inside (first i)
  lastInside : ∀ i, Inside (last i)
  separated : ∀ {i j}, i < j → last i < first j
  centreBetween : ∀ i, first i < centre i ∧ centre i < last i
  firstRead : ∀ i, cap (label i) (orientedTime (reverseCap (label i)) 0) = roundRimTraversal H base (first i)
  lastRead : ∀ i, cap (label i) (orientedTime (reverseCap (label i)) 1) = roundRimTraversal H base (last i)
  centreRead : ∀ i, cap (label i) PlaneDrawing.half = roundRimTraversal H base (centre i)
  rangeRead : ∀ i, range (cap (label i)) ⊆ roundRimTraversal H base '' Icc (first i) (last i)

namespace NumberedRimCapMeasure

variable {J : Type*} {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}

/-- Every cap centre lies inside the disk. -/
theorem centre_inside (row : NumberedRimCapMeasure H cap) (i : Fin (Nat.card J)) :
    Inside (row.centre i) := by
  change (0 : I) < row.centre i ∧ row.centre i < (1 : I)
  exact ⟨(show (0 : I) < row.first i from (row.firstInside i).1).trans (row.centreBetween i).1,
    (row.centreBetween i).2.trans (show row.last i < (1 : I) from (row.lastInside i).2)⟩

/-- The cap centres are strictly increasing. -/
theorem centres_ordered (row : NumberedRimCapMeasure H cap) : StrictMono row.centre :=
  fun i j prior => (row.centreBetween i).2.trans ((row.separated prior).trans (row.centreBetween j).1)

end NumberedRimCapMeasure

private theorem orientedTime_half (b : Bool) : orientedTime b PlaneDrawing.half = PlaneDrawing.half := by
  cases b
  · rfl
  · apply Subtype.ext
    change 1 - (1 / 2 : ℝ) = 1 / 2
    ring

/-- Read the exact cap clocks from the already numbered measured
row, preserving each first, last and centre label. -/
theorem exists_numberedRimCapMeasure {J : Type*} [Finite J]
    (H : Plane ≃ₜ Plane) (cap : J → C(I,Plane))
    (simple : ∀ j, Function.Injective (cap j))
    (onRim : ∀ j t, cap j t ∈ frontier (homeomorphicClosedDisk H))
    (apart : Pairwise fun i j => Disjoint (range (cap i)) (range (cap j))) :
    Nonempty (NumberedRimCapMeasure H cap) := by
  obtain ⟨base,label,back,time,increasing,inside,offBase,endpoints⟩ :=
    exists_numberedRimCapRow H cap simple onRim apart
  let n := Nat.card J
  let fromIndex (i : Fin n) : Fin (n*2) := finProdFinEquiv (i,0)
  let toIndex (i : Fin n) : Fin (n*2) := finProdFinEquiv (i,1)
  let first := time ∘ fromIndex
  let last := time ∘ toIndex
  let cut := OrderedEdgeCuts.ofSortedTimes (fun _ : Unit => n*2) (fun _ => time)
    (fun _ => increasing) (fun _ => inside)
  have before (i : Fin n) : first i < last i := increasing (by
    change 0+2*i.val < 1+2*i.val
    omega)
  have separated {i j : Fin n} (prior : i < j) : last i < first j := increasing (by
    change 1+2*i.val < 0+2*j.val
    omega)
  have atFirst (i : Fin n) : cut.time () (orderedCapPiece n i).castSucc = first i := by
    have clock : (orderedCapPiece n i).castSucc = cut.cutIndex ⟨(),fromIndex i⟩ := by
      apply Fin.ext
      change 2*i.val+1 = (0+2*i.val)+1
      omega
    rw [clock,OrderedEdgeCuts.ofSortedTimes_cutTime]
    rfl
  have atLast (i : Fin n) : cut.time () (orderedCapPiece n i).succ = last i := by
    have clock : (orderedCapPiece n i).succ = cut.cutIndex ⟨(),toIndex i⟩ := by
      apply Fin.ext
      change (2*i.val+1)+1 = (1+2*i.val)+1
      omega
    rw [clock,OrderedEdgeCuts.ofSortedTimes_cutTime]
    rfl
  let oriented (i : Fin n) := (cap (label i)).comp (orientedTime (back (label i)))
  have firstRead (i : Fin n) : oriented i 0 = roundRimTraversal H base (first i) := by
    rw [(endpoints i).1]
    change roundRimTraversal H base (cut.parameter ⟨(), orderedCapPiece n i⟩ 0) = _
    exact congrArg (roundRimTraversal H base) ((middleParameter_zero _ _ _).trans (atFirst i))
  have lastRead (i : Fin n) : oriented i 1 = roundRimTraversal H base (last i) := by
    rw [(endpoints i).2]
    change roundRimTraversal H base (cut.parameter ⟨(), orderedCapPiece n i⟩ 1) = _
    exact congrArg (roundRimTraversal H base) ((middleParameter_one _ _ _).trans (atLast i))
  have measure (i : Fin n) :=
    exists_roundRimArc_speed H base (oriented i)
      ((simple (label i)).comp (orientedTime_injective _))
      (fun t => onRim (label i) _) (fun t => offBase (label i) _) (before i) (firstRead i) (lastRead i)
  choose speed start finish reads using measure
  let centre (i : Fin n) := middleParameter (first i) (last i) (before i).le (speed i PlaneDrawing.half)
  have interiorClock (i : Fin n) : Inside (speed i PlaneDrawing.half) := by
    apply PlaneDrawing.inside_of_ne_endpoints
    · intro firstPoint
      exact (show (0 : I) < PlaneDrawing.half from half_inside.1).ne' ((speed i).injective (firstPoint.trans (start i).symm))
    · intro lastPoint
      exact (show PlaneDrawing.half < (1 : I) from half_inside.2).ne ((speed i).injective (lastPoint.trans (finish i).symm))
  refine ⟨⟨base,label,back,first,last,centre,fun i => inside (fromIndex i),fun i => inside (toIndex i),
    separated,?_,firstRead,lastRead,?_,?_⟩⟩
  · intro i
    have advancing := middleParameter_strictMono (first i) (last i) (before i)
    have lower := advancing (show (0 : I) < speed i PlaneDrawing.half from (interiorClock i).1)
    have upper := advancing (show speed i PlaneDrawing.half < (1 : I) from (interiorClock i).2)
    rw [middleParameter_zero] at lower
    rw [middleParameter_one] at upper
    exact ⟨lower,upper⟩
  · intro i
    have read := reads i PlaneDrawing.half
    change cap (label i) (orientedTime (back (label i)) PlaneDrawing.half) = _ at read
    rwa [orientedTime_half] at read
  · rintro i _ ⟨t,rfl⟩
    obtain ⟨u,read⟩ := (orientedTime_involutive (back (label i))).surjective t
    refine ⟨_,middleParameter_bounds (first i) (last i) (before i).le (speed i u),?_⟩
    exact (reads i u).symm.trans (congrArg (cap (label i)) read)

end PlanarHom.MultiGraph
