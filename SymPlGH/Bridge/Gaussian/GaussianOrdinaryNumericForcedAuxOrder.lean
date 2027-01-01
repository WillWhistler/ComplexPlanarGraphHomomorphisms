module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryOccupiedPortOrder
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalModeFilter

/-!
# Source-paid numeric row filtering and forced-auxiliary order

On either shore, the compiler gives every physical port its numeric
edge mode and places all auxiliary modes above the physical range.
The Boolean filter therefore selects exactly the local occupied
physical positions and retains every auxiliary position, in the
order used by the bordered chart Pfaffian.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian

/-- Numeric mode word of a public row's physical ports on one shore. -/
def ordinaryRowNumericPhysicalWord
    {e : ℕ} (right : Bool) (ports : List (Fin e)) : List ℕ :=
  ports.map fun edge => 2 * edge.val + if right then 1 else 0

/-- The local edge assignment indexed by the same positions as the
numeric physical word. -/
def ordinaryRowNumericLocalAssignment
    {e : ℕ} (right : Bool) (ports : List (Fin e))
    (assignment : Fin e → Fin 2) :
    Fin (ordinaryRowNumericPhysicalWord right ports).length → Fin 2 :=
  fun index => assignment
    (ports.get (Fin.cast (by
      simp [ordinaryRowNumericPhysicalWord] :
      (ordinaryRowNumericPhysicalWord right ports).length =
        ports.length) index))

/-- Filtering a row's exact physical-plus-auxiliary numeric word
agrees with its forced-auxiliary local index map. The only auxiliary
resource is that every auxiliary number lies above `2e`. -/
theorem ordinaryRowNumeric_filter_forcedAux
    {e : ℕ} (right : Bool) (ports : List (Fin e))
    (assignment : Fin e → Fin 2)
    (auxiliary : List ℕ)
    (hauxiliary : ∀ mode ∈ auxiliary, 2 * e ≤ mode) :
    let physical := ordinaryRowNumericPhysicalWord right ports
    let rowLocal := ordinaryRowNumericLocalAssignment
      right ports assignment
    (physical ++ auxiliary).filter
      (ordinaryKeepNumericMode assignment) =
      List.ofFn (fun index : Fin
        ((occupiedBooleanPorts rowLocal).card +
          auxiliary.length) =>
        (physical ++ auxiliary).get
          (Fin.cast (by simp :
            physical.length + auxiliary.length =
              (physical ++ auxiliary).length)
            (forcedAuxModeIndex
              (r := auxiliary.length)
              (occupiedBooleanPorts rowLocal) index))) := by
  intro physical rowLocal
  have hphysical : ∀ index : Fin physical.length,
      ordinaryKeepNumericMode assignment
        (physical.get index) =
          decide (rowLocal index = 1) := by
    intro index
    have hindex :
        physical.get index =
          2 * (ports.get (Fin.cast (by
            simp [physical, ordinaryRowNumericPhysicalWord] :
              physical.length = ports.length) index)).val +
            if right then 1 else 0 := by
      have hport : index.val < ports.length := by
        simpa [physical, ordinaryRowNumericPhysicalWord]
          using index.isLt
      cases right with
      | false =>
          change (ports.map (fun edge => 2 * edge.val))[index.val] =
            2 * (ports[index.val]'hport).val
          simp
      | true =>
          change (ports.map (fun edge => 2 * edge.val + 1))[index.val] =
            2 * (ports[index.val]'hport).val + 1
          simp
    rw [hindex]
    cases right with
    | false =>
        simp [rowLocal, ordinaryRowNumericLocalAssignment,
          ordinaryRowNumericPhysicalWord, Fin.cast]
    | true =>
        simp [rowLocal, ordinaryRowNumericLocalAssignment,
          ordinaryRowNumericPhysicalWord, Fin.cast]
  have haux : ∀ mode ∈ auxiliary,
      ordinaryKeepNumericMode assignment mode = true := by
    intro mode hmode
    have hge := hauxiliary mode hmode
    simp [ordinaryKeepNumericMode, not_lt.mpr hge]
  exact forcedAuxWord_filter_append physical auxiliary
    rowLocal (ordinaryKeepNumericMode assignment)
      hphysical haux

end SymPlGH.Bridge.Gaussian
