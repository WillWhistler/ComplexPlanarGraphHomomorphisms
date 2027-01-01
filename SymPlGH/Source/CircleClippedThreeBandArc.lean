module

public import SymPlGH.Source.CircleClippedThreeBandPath
public import PlanarHom.OccurrenceKasteleynRootwardBoundary

/-!
# A simple arc through three clipped bands

A route through three different bands is injective when its
two intermediate disks are distinct and neither end is at an
intermediate disk. At each join the two pieces can meet only
at their shared port. The exterior ends may use the same disk.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping

open PlanarHom PlanarHom.MultiGraph.Kasteleyn PlanarHom.RadialPottsAssemblyGeometry
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
variable {d : PolygonalDrawing G} {D : d.TwoSidedStripData} {positive : Bool}
variable {rays : Dart E → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
    (C : CircleClipping F (ContinuousMap.id unitInterval))

abbrev CircleClippedThreeBandArc.arrived (a : Dart E) : Dart E := (a.1,!a.2)
open CircleClippedThreeBandArc
abbrev CircleClippedThreeBandArc.host (a : Dart E) := (G.dartPair a).1

private theorem bandLane_reversed (a : Dart E) (t : unitInterval) :
    C.bandLane (arrived a) 0 (unitInterval.symm t) = C.bandLane a 0 t := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [bandLane,outgoingParameter]

private theorem band_contact_target (a : Dart E) (v : V)
    (away : host (G := G) a ≠ v) (z : Plane)
    (band : z ∈ Set.range (C.bandLanePath a 0)) (disk : z ∈ C.hostDisk v) :
    z = C.port (arrived a) 0 ∧ host (G := G) (arrived a) = v := by
  obtain ⟨t,rfl⟩ := band
  obtain ⟨finish,atHost⟩ := C.bandLane_contact_external_disk a 0 t v away disk
  exact ⟨finish ▸ (C.bandLanePath a 0).target,atHost⟩

private theorem band_contact_source (a : Dart E) (v : V)
    (away : host (G := G) (arrived a) ≠ v) (z : Plane)
    (band : z ∈ Set.range (C.bandLanePath a 0)) (disk : z ∈ C.hostDisk v) :
    z = C.port a 0 := by
  obtain ⟨t,rfl⟩ := band
  have hit : C.bandLane (arrived a) 0 (unitInterval.symm t) ∈ C.hostDisk v :=
    (C.bandLane_reversed a t).symm ▸ disk
  have finish := (C.bandLane_contact_external_disk (arrived a) 0 (unitInterval.symm t) v away hit).1
  have start : t = 0 := by simpa using congrArg unitInterval.symm finish
  exact start ▸ (C.bandLanePath a 0).source

private theorem band_avoids_disk (a : Dart E) (v : V)
    (away : host (G := G) a ≠ v) (alsoAway : host (G := G) (arrived a) ≠ v)
    (z : Plane) (band : z ∈ Set.range (C.bandLanePath a 0)) (disk : z ∈ C.hostDisk v) : False :=
  alsoAway (C.band_contact_target a v away z band disk).2

private theorem band_apart {a b : Dart E} (separate : a.1 ≠ b.1)
    (z : Plane) (first : z ∈ Set.range (C.bandLanePath a 0))
    (second : z ∈ Set.range (C.bandLanePath b 0)) : False :=
  Set.disjoint_left.mp (C.bandLanes_disjoint (a := a) (b := b) (s := 0) (t := 0) (Or.inl separate)) first second

/-- The three bands and both disk turns are one embedded arc. -/
theorem threeBandPath_injective (a b c : Dart E)
    (first : host (G := G) (arrived a) = host (G := G) b)
    (second : host (G := G) (arrived b) = host (G := G) c)
    (ab : a.1 ≠ b.1) (ac : a.1 ≠ c.1) (bc : b.1 ≠ c.1)
    (disks : host (G := G) b ≠ host (G := G) c)
    (startFirst : host (G := G) a ≠ host (G := G) b)
    (startSecond : host (G := G) a ≠ host (G := G) c)
    (finishFirst : host (G := G) (arrived c) ≠ host (G := G) b)
    (finishSecond : host (G := G) (arrived c) ≠ host (G := G) c) :
    Function.Injective (C.threeBandPath a b c first second) := by
  let A := C.bandLanePath a 0
  let B := C.bandLanePath b 0
  let C' := C.bandLanePath c 0
  let firstPort : HostDart G (host (G := G) b) := ⟨arrived a,first⟩
  let secondPort : HostDart G (host (G := G) b) := ⟨b,rfl⟩
  let thirdPort : HostDart G (host (G := G) c) := ⟨arrived b,second⟩
  let fourthPort : HostDart G (host (G := G) c) := ⟨c,rfl⟩
  let turnFirst := C.diskTurnPath firstPort secondPort
  let turnSecond := C.diskTurnPath thirdPort fourthPort
  have firstDistinct : firstPort ≠ secondPort := fun eq => ab (congrArg (fun p => p.val.1) eq)
  have secondDistinct : thirdPort ≠ fourthPort := fun eq => bc (congrArg (fun p => p.val.1) eq)
  have firstDisk : Set.range turnFirst ⊆ C.hostDisk (host (G := G) b) := by
    rintro _ ⟨t,rfl⟩
    exact C.diskTurnPath_mem_disk firstPort secondPort firstDistinct t
  have secondDisk : Set.range turnSecond ⊆ C.hostDisk (host (G := G) c) := by
    rintro _ ⟨t,rfl⟩
    exact C.diskTurnPath_mem_disk thirdPort fourthPort secondDistinct t
  have tail : Function.Injective (turnSecond.trans C') := by
    apply Polygonal.path_trans_injective
    · exact C.diskTurnPath_injective thirdPort fourthPort secondDistinct
    · exact C.bandLane_injective c 0
    · intro z turn band
      exact C.band_contact_source c _ finishSecond z band (secondDisk turn)
  have middle : Function.Injective (B.trans (turnSecond.trans C')) := by
    apply Polygonal.path_trans_injective
    · exact C.bandLane_injective b 0
    · exact tail
    · intro z band meet
      rw [Path.trans_range] at meet
      rcases meet with turn | finalBand
      · exact (C.band_contact_target b _ disks z band (secondDisk turn)).1
      · exact (C.band_apart bc z band finalBand).elim
  have firstJoin : Function.Injective (turnFirst.trans (B.trans (turnSecond.trans C'))) := by
    apply Polygonal.path_trans_injective
    · exact C.diskTurnPath_injective firstPort secondPort firstDistinct
    · exact middle
    · intro z turn meet
      simp only [Path.trans_range,Set.mem_union] at meet
      rcases meet with band | otherTurn | finalBand
      · exact C.band_contact_source b _ (second.trans_ne disks.symm) z band (firstDisk turn)
      · exact (Set.disjoint_left.mp (C.disks_disjoint _ _ disks) (firstDisk turn) (secondDisk otherTurn)).elim
      · exact (C.band_avoids_disk c _ disks.symm finishFirst z finalBand (firstDisk turn)).elim
  change Function.Injective (A.trans (turnFirst.trans (B.trans (turnSecond.trans C'))))
  apply Polygonal.path_trans_injective
  · exact C.bandLane_injective a 0
  · exact firstJoin
  · intro z band meet
    simp only [Path.trans_range,Set.mem_union] at meet
    rcases meet with turn | midBand | otherTurn | finalBand
    · exact (C.band_contact_target a _ startFirst z band (firstDisk turn)).1
    · exact (C.band_apart ab z band midBand).elim
    · exact (C.band_avoids_disk a _ startSecond (first.trans_ne disks) z band (secondDisk otherTurn)).elim
    · exact (C.band_apart ac z band finalBand).elim

end PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping
