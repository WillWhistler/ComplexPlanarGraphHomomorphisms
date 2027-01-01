module

public import SymPlGH.Problem.PairedPlacedCapRows
public import SymPlGH.Problem.PlaneSignFromLocalSides

/-!
# The local angular order of a measured cap

The oriented cap has a continuous strictly increasing clock.
Near its measured centre the sine of its angular displacement
has the same sign as this ordered parameter displacement.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.NumberedRimCapMeasure

open Set Metric unitInterval PlaneDrawing RibbonDrawing Kasteleyn PlaneOrientation

variable {J : Type*} {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}

private theorem orient_half (b : Bool) : orientedTime b PlaneDrawing.half = PlaneDrawing.half := by
  cases b
  · rfl
  · apply Subtype.ext
    change 1 - (1/2 : ℝ) = 1/2
    ring

private theorem strictMono_of_intervalHomeomorph (speed : I ≃ₜ I) (origin : speed 0 = 0) :
    StrictMono speed := by
  intro s t prior
  by_contra! backwards
  have hit : speed t ∈ Icc (speed 0) (speed s) := ⟨origin.symm ▸ bot_le,backwards⟩
  obtain ⟨u,earlier,between⟩ :=
    (intermediate_value_Icc (show (0 : I) ≤ s from bot_le) speed.continuous.continuousOn) hit
  exact (earlier.2.trans_lt prior).ne (speed.injective between)

/-- The recorded cap orientation supplies its exact monotone clock,
with the same base and the stored physical centre time. -/
theorem exists_orientedAngularClock (row : NumberedRimCapMeasure H cap) (j : J)
    (simple : Function.Injective (cap j))
    (onRim : ∀ t, cap j t ∈ frontier (homeomorphicClosedDisk H)) :
    ∃ clock : C(I,I), StrictMono clock ∧ clock PlaneDrawing.half = row.labelCentre j ∧
      (∀ t, Inside (clock t)) ∧
      ∀ t : I, cap j (orientedTime (row.reverseCap j) t) =
        roundRimTraversal H row.base (clock t) := by
  let i := row.label.symm j
  let p := (cap j).comp (orientedTime (row.reverseCap j))
  have label : row.label i = j := row.label.apply_symm_apply j
  have before : row.first i < row.last i := (row.centreBetween i).1.trans (row.centreBetween i).2
  have fresh (t : I) : p t ≠ roundRimTraversal H row.base 0 := by
    have belongs : p t ∈ range (cap (row.label i)) := by
      rw [label]
      exact mem_range_self (orientedTime (row.reverseCap j) t)
    obtain ⟨u,range,read⟩ := row.rangeRead i belongs
    intro atBase
    have uPos : (0 : I) < u := (show (0 : I) < row.first i from (row.firstInside i).1).trans_le range.1
    have uBefore : u < (1 : I) := range.2.trans_lt (show row.last i < (1 : I) from (row.lastInside i).2)
    exact uPos.ne' (roundRimTraversal_injOn_before_end H row.base uBefore (zero_lt_one : (0 : I) < 1)
      (read.trans atBase))
  have firstRead : p 0 = roundRimTraversal H row.base (row.first i) := by
    change cap j (orientedTime (row.reverseCap j) 0) = _
    simpa only [label] using row.firstRead i
  have lastRead : p 1 = roundRimTraversal H row.base (row.last i) := by
    change cap j (orientedTime (row.reverseCap j) 1) = _
    simpa only [label] using row.lastRead i
  obtain ⟨speed,start,_,reads⟩ := exists_roundRimArc_speed H row.base p
    (simple.comp (orientedTime_injective _)) (fun t => onRim _) fresh before firstRead lastRead
  let clock := (middleParameter (row.first i) (row.last i) before.le).comp
    (⟨speed,speed.continuous⟩ : C(I,I))
  have live (t : I) : Inside (clock t) := by
    have controls := middleParameter_bounds (row.first i) (row.last i) before.le (speed t)
    change (0 : I) < clock t ∧ clock t < (1 : I)
    exact ⟨(show (0 : I) < row.first i from (row.firstInside i).1).trans_le controls.1,
      controls.2.trans_lt (show row.last i < (1 : I) from (row.lastInside i).2)⟩
  have mid : clock PlaneDrawing.half = row.labelCentre j := by
    apply roundRimTraversal_simple H row.base (live PlaneDrawing.half) (row.labelCentre_inside j)
    have read : cap j (orientedTime (row.reverseCap j) PlaneDrawing.half) = roundRimTraversal H row.base (clock PlaneDrawing.half) :=
      reads PlaneDrawing.half
    rw [orient_half] at read
    exact read.symm.trans (row.labelCentre_read j)
  exact ⟨clock,(middleParameter_strictMono _ _ before).comp (strictMono_of_intervalHomeomorph speed start),
    mid,live,reads⟩

/-- The sine records the signed raw cap displacement on a
sufficiently short interval about its original midpoint. -/
theorem exists_rawAngularClock_with_local_height (row : NumberedRimCapMeasure H cap) (j : J)
    (simple : Function.Injective (cap j))
    (onRim : ∀ t, cap j t ∈ frontier (homeomorphicClosedDisk H)) :
    ∃ (clock : C(I,I)) (δ : ℝ), 0 < δ ∧ clock PlaneDrawing.half = row.labelCentre j ∧
      (∀ t, cap j t = roundRimTraversal H row.base (clock t)) ∧
      ∀ t : I, |(t : ℝ)-1/2| < δ → t ≠ PlaneDrawing.half →
        0 < Real.sin (2*Real.pi*((clock t : ℝ)-(clock PlaneDrawing.half : ℝ))) *
          signedCoordinate (row.reverseCap j) ((t : ℝ)-1/2) := by
  obtain ⟨ordered,order,mid,_,read⟩ := row.exists_orientedAngularClock j simple onRim
  let rev := row.reverseCap j
  let raw := ordered.comp (orientedTime rev)
  have rawMiddle : raw PlaneDrawing.half = row.labelCentre j := by
    change ordered (orientedTime rev PlaneDrawing.half) = _
    rw [orient_half,mid]
  have rawRead (t : I) : cap j t = roundRimTraversal H row.base (raw t) := by
    have copy := read (orientedTime rev t)
    change cap j (orientedTime rev (orientedTime rev t)) = _ at copy
    rwa [orientedTime_involutive] at copy
  obtain ⟨δ,δPos,near⟩ := Metric.continuousAt_iff.mp raw.continuous.continuousAt (1/2 : ℝ) (by norm_num)
  refine ⟨raw,δ,δPos,rawMiddle,rawRead,?_⟩
  intro t close different
  have nearDomain : dist t PlaneDrawing.half < δ := by
    change |(t : ℝ)-1/2| < δ
    exact close
  have nearImage : |(raw t : ℝ)-(raw PlaneDrawing.half : ℝ)| < 1/2 :=
    near nearDomain
  have bounds := abs_lt.mp nearImage
  let angle := 2*Real.pi*((raw t : ℝ)-(raw PlaneDrawing.half : ℝ))
  have angleBounds : -Real.pi < angle ∧ angle < Real.pi := by
    have piPos := Real.pi_pos
    dsimp only [angle]
    constructor <;> nlinarith [mul_pos piPos (sub_pos.mpr bounds.2),mul_pos piPos (sub_pos.mpr bounds.1)]
  have displacement : ((orientedTime rev t : I) : ℝ)-1/2 =
      signedCoordinate rev ((t : ℝ)-1/2) := by
    cases rev
    · rfl
    · change (1-(t : ℝ))-1/2 = -((t : ℝ)-1/2)
      ring
  have timeOff : orientedTime rev t ≠ PlaneDrawing.half := by
    intro same
    exact different (orientedTime_injective rev (same.trans (orient_half rev).symm))
  have atHalf : raw PlaneDrawing.half = ordered PlaneDrawing.half := by
    change ordered (orientedTime rev PlaneDrawing.half) = _
    rw [orient_half]
  change 0 < Real.sin angle * signedCoordinate rev ((t : ℝ)-1/2)
  rw [← displacement]
  rcases lt_or_gt_of_ne timeOff with prior | following
  · have angleNeg : angle < 0 := by
      have less : (raw t : ℝ) < (ordered PlaneDrawing.half : ℝ) := order prior
      dsimp only [angle]
      rw [atHalf]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr less)
    have timeNeg : ((orientedTime rev t : I) : ℝ)-1/2 < 0 := by
      exact sub_neg.mpr prior
    exact mul_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt angleNeg angleBounds.1) timeNeg
  · have anglePos : 0 < angle := by
      have greater : (ordered PlaneDrawing.half : ℝ) < (raw t : ℝ) := order following
      dsimp only [angle]
      rw [atHalf]
      exact mul_pos (by positivity) (sub_pos.mpr greater)
    have timePos : 0 < ((orientedTime rev t : I) : ℝ)-1/2 := sub_pos.mpr following
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi anglePos angleBounds.2) timePos

end PlanarHom.MultiGraph.NumberedRimCapMeasure
