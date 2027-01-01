module

public import SymPlGH.Problem.Swept.SweptCrossingRoster
public import Mathlib.Data.Finset.Sort

/-!
# Measured order and isolation of the named chart crossings

The subdivision puts every old junction at the ends of the
pieces that touch it. Every listed transverse meeting is inside
its own piece, so the crossing acts at only one old address.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart

open Set

variable {ι κ : Type*} {C : Plane ≃ₜ Plane} {first : ι → Set Plane} {second : κ → Set Plane}
    (A : SweptSegmentChart C first) (B : SweptSegmentChart C second)

/-- The only meetings between distinct chart pieces are at their
named subdivision endpoints. -/
def EndpointMeetings : Prop :=
  ∀ a b : A.Address, a ≠ b → ∀ x, x ∈ (A.segmentAt a).support → x ∈ (A.segmentAt b).support →
    x = (A.segmentAt a).start ∨ x = (A.segmentAt a).finish

variable [Fintype ι] [Fintype κ]

/-- A crossing point lies on no other piece of the second family. -/
theorem crossing_off_otherSecondPiece (ends : B.EndpointMeetings)
    {p : A.Address × B.Address} (listed : p ∈ A.crossings B)
    {b : B.Address} (other : b ≠ p.2) :
    A.crossingPoint B listed ∉ C '' (B.segmentAt b).support := by
  rintro ⟨x,onOther,equal⟩
  let h := A.contactAt B listed
  have location : x = h.point := C.injective equal
  rw [location] at onOther
  have endAt := ends p.2 b other.symm h.point h.onSecond onOther
  have live := SweptLinearPiece.interior_ne_end (p := B.segmentAt p.2) h.secondInside
  exact endAt.elim (fun e => live.1 (h.read.symm.trans e)) (fun e => live.2 (h.read.symm.trans e))

/-- A crossing point lies on no other piece of the first family. -/
theorem crossing_off_otherFirstPiece (ends : A.EndpointMeetings)
    {p : A.Address × B.Address} (listed : p ∈ A.crossings B)
    {a : A.Address} (other : a ≠ p.1) :
    A.crossingPoint B listed ∉ C '' (A.segmentAt a).support := by
  rintro ⟨x,onOther,equal⟩
  let h := A.contactAt B listed
  have location : x = h.point := C.injective equal
  rw [location] at onOther
  have endAt := ends p.1 a other.symm h.point h.onFirst onOther
  have live := SweptLinearPiece.interior_ne_end (p := A.segmentAt p.1) h.firstInside
  exact endAt.elim live.1 live.2

/-- Distinct crossings of two routes have distinct crossing points. -/
theorem crossingPoint_injective (ends_a : A.EndpointMeetings) (endsB : B.EndpointMeetings) :
    Function.Injective (fun p : {p : A.Address × B.Address // p ∈ A.crossings B} => A.crossingPoint B p.prop) := by
  intro p q same
  apply Subtype.ext
  apply Prod.ext
  · by_contra other
    exact A.crossing_off_otherFirstPiece B ends_a p.prop (Ne.symm other)
      ⟨(A.contactAt B q.prop).point,(A.contactAt B q.prop).onFirst,same.symm⟩
  · by_contra other
    exact A.crossing_off_otherSecondPiece B endsB p.prop (Ne.symm other)
      ⟨(A.contactAt B q.prop).point,(A.contactAt B q.prop).onSecond,same.symm⟩

end PlanarHom.MultiGraph.SweptSegmentChart
