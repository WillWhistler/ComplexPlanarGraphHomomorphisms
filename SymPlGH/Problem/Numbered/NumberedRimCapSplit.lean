module

public import SymPlGH.Problem.RoundRimSplitWinding
public import SymPlGH.Problem.Numbered.NumberedRimCapMeasurements

/-!
# Split a measured original owner rim at its named cap

Cut at the actual first cap tip. The first arc covers the same
physical cap in the original direction. The remaining owner ports
are met on the complementary charted interval.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing Kasteleyn PlaneDrawing

variable {J : Type*} {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}

namespace NumberedRimCapMeasure

variable (row : NumberedRimCapMeasure H cap) (i : Fin (Nat.card J))

/-- A measured cap covers its full original closed interval. -/
theorem cap_range_eq (simple : Function.Injective (cap (row.label i))) :
    range (cap (row.label i)) = roundRimTraversal H row.base '' Icc (row.first i) (row.last i) := by
  let P := (cap (row.label i)).comp (orientedTime (row.reverseCap (row.label i)))
  have before := (row.centreBetween i).1.trans (row.centreBetween i).2
  have onRim (t : I) : P t ∈ frontier (homeomorphicClosedDisk H) := by
    obtain ⟨s,_,read⟩ := row.rangeRead i (mem_range_self (orientedTime (row.reverseCap (row.label i)) t))
    change roundRimTraversal H row.base s = P t at read
    exact read ▸ roundRimTraversal_on_frontier H row.base s
  have offBase (t : I) : P t ≠ roundRimTraversal H row.base 0 := by
    obtain ⟨s,placed,read⟩ := row.rangeRead i (mem_range_self (orientedTime (row.reverseCap (row.label i)) t))
    have proper : Inside s := by
      change (0 : I) < s ∧ s < 1
      exact ⟨(show (0 : I) < row.first i from (row.firstInside i).1).trans_le placed.1,
        placed.2.trans_lt (show row.last i < (1 : I) from (row.lastInside i).2)⟩
    intro same
    exact roundRimTraversal_off_base H row.base proper (read.trans same)
  obtain ⟨speed,_,_,reads⟩ := exists_roundRimArc_speed H row.base P (simple.comp (orientedTime_injective _))
    onRim offBase before (row.firstRead i) (row.lastRead i)
  refine Subset.antisymm (row.rangeRead i) ?_
  rintro p ⟨t,placed,rfl⟩
  obtain ⟨u,readU⟩ := middleParameter_surjective_Icc _ _ before placed.1 placed.2
  obtain ⟨s,readS⟩ := speed.surjective u
  refine ⟨orientedTime (row.reverseCap (row.label i)) s,?_⟩
  change P s = _
  rw [reads,readS,readU]

/-- For `s ≤ t`, the recut rim time is `t - s`. -/
theorem recut_time_of_le (s t : I) (after : s ≤ t) :
    (recutRimTime s t : ℝ) = (t : ℝ) - (s : ℝ) := by
  simp only [recutRimTime,dite_eq_left after]

theorem recut_same (t : I) : recutRimTime t t = 0 := by
  apply Subtype.ext
  rw [recut_time_of_le t t le_rfl,sub_self]
  rfl

/-- The original locked cap, followed by the rest of the same
oriented physical rim. -/
def splitAtCap : ChartRimSplit H
    (cap (row.label i) (orientedTime (row.reverseCap (row.label i)) 0))
    (cap (row.label i) (orientedTime (row.reverseCap (row.label i)) 1)) where
  base := recutRimBase row.base (row.first i)
  time := recutRimTime (row.first i) (row.last i)
  proper := recutRimTime_inside (row.lastInside i) ((row.centreBetween i).1.trans (row.centreBetween i).2).ne'
  starts := by
    calc
      roundRimPoint H (recutRimBase row.base (row.first i)) =
        roundRimTraversal H (recutRimBase row.base (row.first i)) 0 := (roundRimTraversal_zero _ _).symm
      _ = roundRimTraversal H (recutRimBase row.base (row.first i)) (recutRimTime (row.first i) (row.first i)) :=
        congrArg _ (recut_same (row.first i)).symm
      _ = _ := (roundRimTraversal_recut H row.base (row.first i) (row.first i)).trans (row.firstRead i).symm
  stops := by
    rw [roundRimTraversal_recut]
    exact (row.lastRead i).symm

/-- The first piece after recutting is the very same cap. -/
theorem splitAtCap_first_range (simple : Function.Injective (cap (row.label i))) :
    range (row.splitAtCap i).first = range (cap (row.label i)) := by
  rw [ChartRimSplit.first_range,row.cap_range_eq i simple]
  let lo := row.first i
  let hi := row.last i
  have ordered : lo ≤ hi := ((row.centreBetween i).1.trans (row.centreBetween i).2).le
  change roundRimTraversal H (recutRimBase row.base lo) '' Icc (0 : I) (recutRimTime lo hi) =
    roundRimTraversal H row.base '' Icc lo hi
  apply Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    have bound : (lo : ℝ)+(s : ℝ) ≤ hi := by
      have upper : (s : ℝ) ≤ (recutRimTime lo hi : ℝ) := hs.2
      rw [recut_time_of_le lo hi ordered] at upper
      linarith
    let t : I := ⟨(lo : ℝ)+(s : ℝ),⟨by linarith [lo.property.1,s.property.1],bound.trans hi.property.2⟩⟩
    have later : lo ≤ t := by change (lo : ℝ) ≤ (lo : ℝ)+(s : ℝ); linarith [s.property.1]
    refine ⟨t,⟨later,bound⟩,?_⟩
    have clock : recutRimTime lo t = s := by
      apply Subtype.ext
      rw [recut_time_of_le _ _ later]
      change (lo : ℝ)+(s : ℝ)-(lo : ℝ) = s
      ring
    exact (clock ▸ roundRimTraversal_recut H row.base lo t).symm
  · rintro _ ⟨t,ht,rfl⟩
    refine ⟨recutRimTime lo t,⟨bot_le,?_⟩,roundRimTraversal_recut H row.base lo t⟩
    change (recutRimTime lo t : ℝ) ≤ (recutRimTime lo hi : ℝ)
    rw [recut_time_of_le lo t ht.1,recut_time_of_le lo hi ordered]
    exact sub_le_sub_right (show (t : ℝ) ≤ (hi : ℝ) from ht.2) (lo : ℝ)

end NumberedRimCapMeasure
end PlanarHom.MultiGraph
