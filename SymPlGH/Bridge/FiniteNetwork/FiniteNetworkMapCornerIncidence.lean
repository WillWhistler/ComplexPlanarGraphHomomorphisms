module

public import SymPlGH.Core.Finite.FiniteNetworkPairComplex
public import SymPlGH.Source.Map.MapPermutations
public import Mathlib.Tactic

/-!
# Face-corner incidence from a finite closed map

The rotation and pairing tables of an encoded closed map determine the
two flag triangles meeting at each face corner. A separate end map
identifies physical darts with the wire ends of a finite network BLP.
That map is required to respect pairing and occurrence vertices. The
tuple domain and port labels remain in the supplied BLP data.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core SymPlGH.Source

variable {v wires n labels : ℕ}

/-- The exact map-to-BLP identification needed for the flag complex.
The Boolean end coordinate is an arbitrary but fixed orientation of
each physical wire. Its use as a side coordinate is global across
both wire ends. -/
structure FiniteNetworkMapPresentation
    (map : MapCode)
    (D : FiniteNetworkBasicLP v wires n labels) where
  mapWellFormed : map.WellFormed
  wireDart : Fin map.dartCount ≃ Fin wires × Bool
  pairing_wireDart : ∀ dart,
    wireDart (map.pairing dart) =
      ((wireDart dart).1, !(wireDart dart).2)
  rotation_occurrence : ∀ dart,
    D.endOccurrence (wireDart (map.rotation dart)).1
        (wireDart (map.rotation dart)).2 =
      D.endOccurrence (wireDart dart).1 (wireDart dart).2

namespace FiniteNetworkMapPresentation

variable {map : MapCode}
variable {D : FiniteNetworkBasicLP v wires n labels}
variable (P : FiniteNetworkMapPresentation map D)

/-- The actual vertex rotation as a finite permutation. -/
noncomputable def rotation : Equiv.Perm (Fin map.dartCount) :=
  map.rotationPermutation P.mapWellFormed

/-- A flag slot is the corresponding dart together with the Boolean
choice of whether its incident face follows that leg around the
vertex. -/
noncomputable def slotEquiv :
    FiniteNetworkFlagSlot wires ≃ Fin map.dartCount × Bool where
  toFun := fun slot =>
    (P.wireDart.symm (slot.1, slot.2.1),
      decide (slot.2.1 = slot.2.2))
  invFun := fun position =>
    let endCoordinate := P.wireDart position.1
    (endCoordinate.1, endCoordinate.2,
      if position.2 then endCoordinate.2 else !endCoordinate.2)
  left_inv := by
    rintro ⟨wire, endSide, faceSide⟩
    cases endSide <;> cases faceSide <;> simp
  right_inv := by
    rintro ⟨dart, follows⟩
    cases hcoord : P.wireDart dart with
    | mk wire endSide =>
        cases follows <;> cases endSide <;>
          simpa [hcoord] using P.wireDart.symm_apply_apply dart

/-- In corner coordinates, a following slot meets the preceding slot
at the next dart of the same vertex, and conversely. -/
noncomputable def mateCoordinate
    (position : Fin map.dartCount × Bool) :
    Fin map.dartCount × Bool :=
  if position.2 then (P.rotation position.1, false)
  else (P.rotation.symm position.1, true)

/-- The dart naming a face corner: after the current dart for a
following slot, and after the previous dart for a preceding slot. -/
noncomputable def cornerCoordinate
    (position : Fin map.dartCount × Bool) : Fin map.dartCount :=
  if position.2 then position.1 else P.rotation.symm position.1

theorem mateCoordinate_involutive :
    Function.Involutive P.mateCoordinate := by
  rintro ⟨dart, follows⟩
  cases follows <;> simp [mateCoordinate]

theorem cornerCoordinate_mate (position) :
    P.cornerCoordinate (P.mateCoordinate position) =
      P.cornerCoordinate position := by
  rcases position with ⟨dart, follows⟩
  cases follows <;> simp [cornerCoordinate, mateCoordinate]

def occurrenceCoordinate
    (position : Fin map.dartCount × Bool) : Fin v :=
  D.endOccurrence (P.wireDart position.1).1
    (P.wireDart position.1).2

private theorem occurrenceCoordinate_rotation (dart) :
    P.occurrenceCoordinate (P.rotation dart, true) =
      P.occurrenceCoordinate (dart, true) := by
  simpa [occurrenceCoordinate, rotation] using
    P.rotation_occurrence dart

private theorem occurrenceCoordinate_rotation_symm (dart) :
    P.occurrenceCoordinate (P.rotation.symm dart, true) =
      P.occurrenceCoordinate (dart, true) := by
  have h := P.occurrenceCoordinate_rotation
    (P.rotation.symm dart)
  simpa using h.symm

theorem occurrenceCoordinate_mate (position) :
    P.occurrenceCoordinate (P.mateCoordinate position) =
      P.occurrenceCoordinate position := by
  rcases position with ⟨dart, follows⟩
  cases follows
  · exact P.occurrenceCoordinate_rotation_symm dart
  · exact P.occurrenceCoordinate_rotation dart

theorem occurrenceCoordinate_slot (slot) :
    P.occurrenceCoordinate (P.slotEquiv slot) =
      D.endOccurrence slot.1 slot.2.1 := by
  simp [occurrenceCoordinate, slotEquiv]

theorem sign_slot (slot) :
    finiteNetworkFlagSign slot.2.1 slot.2.2 =
      if (P.slotEquiv slot).2 then (1 : ℚ) else -1 := by
  simp [finiteNetworkFlagSign, slotEquiv]

/-- Pairing and rotation induce the complete corner incidence on the
finite BLP flag slots. Corners are named by darts, so no face-orbit
quotient or arbitrary choice of face representatives is required. -/
noncomputable def cornerIncidence :
    FiniteNetworkCornerIncidence D map.dartCount where
  cornerOf := P.cornerCoordinate ∘ P.slotEquiv
  mate := P.slotEquiv.symm ∘ P.mateCoordinate ∘ P.slotEquiv
  mate_involutive := by
    intro slot
    apply P.slotEquiv.injective
    simpa only [Function.comp_apply,
      Equiv.apply_symm_apply] using
      P.mateCoordinate_involutive (P.slotEquiv slot)
  mate_corner := by
    intro slot
    change P.cornerCoordinate
        (P.slotEquiv (P.slotEquiv.symm
          (P.mateCoordinate (P.slotEquiv slot)))) = _
    simpa using P.cornerCoordinate_mate (P.slotEquiv slot)
  mate_occurrence := by
    intro slot
    have h := P.occurrenceCoordinate_mate (P.slotEquiv slot)
    simp only [Function.comp_apply]
    rw [← P.occurrenceCoordinate_slot
      (P.slotEquiv.symm (P.mateCoordinate (P.slotEquiv slot))),
      P.slotEquiv.apply_symm_apply]
    exact h.trans (P.occurrenceCoordinate_slot slot)
  mate_sign := by
    intro slot
    simp only [Function.comp_apply]
    rw [P.sign_slot
      (P.slotEquiv.symm (P.mateCoordinate (P.slotEquiv slot))),
      P.sign_slot slot, P.slotEquiv.apply_symm_apply]
    cases h : (P.slotEquiv slot).2 <;>
      simp [mateCoordinate, h]

end FiniteNetworkMapPresentation

end SymPlGH.Bridge
