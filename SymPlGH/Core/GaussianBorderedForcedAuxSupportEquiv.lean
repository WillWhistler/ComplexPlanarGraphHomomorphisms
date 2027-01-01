module

public import SymPlGH.Core.GaussianBorderedEvenBlock
public import SymPlGH.Core.GaussianBorderedRegularRecovery
public import SymPlGH.Core.GaussianInstanceWireModes
public import SymPlGH.Core.PortOrder
public import SymPlGH.Source.BipartiteDegreeTwoCompression
public import SymPlGH.Bridge.Challenge.ChallengeSystem
public import SymPlGH.Core.GaussianModePermutationSign
public import SymPlGH.Core.GaussianPortMajorLexOrder
public import SymPlGH.Core.GaussianSelectedModeOrder
public import SymPlGH.Core.GaussianRawModeWordPhase
/-!
# Exact local principal-mode equivalence for a bordered chart

The local selected modes are the occupied physical chart modes in
increasing order, followed by every auxiliary mode in increasing
order. The explicit forced-auxiliary index is therefore an
equivalence onto this support. It fixes the local order used by the
bordered occupied matrix, including empty and singular cases.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Membership in the local principal matrix before reindexing. -/
def ForcedAuxOccupied
    {n r : ℕ} (occupied : Finset (Fin n))
    (mode : Fin (n + r)) : Prop :=
  Fin.addCases
    (fun physical => physical ∈ occupied)
    (fun _ => True) mode

/-- The forced auxiliary mode index is occupied. -/
theorem forcedAuxModeIndex_occupied
    {n r : ℕ} (occupied : Finset (Fin n))
    (i : Fin (occupied.card + r)) :
    ForcedAuxOccupied occupied
      (forcedAuxModeIndex occupied i) := by
  cases i using Fin.addCases with
  | left i =>
      simp [ForcedAuxOccupied, forcedAuxModeIndex]
  | right i =>
      simp [ForcedAuxOccupied, forcedAuxModeIndex]

/-- Each locally selected full bordered mode appears exactly once
in the increasing forced-auxiliary principal enumeration. -/
noncomputable def forcedAuxOccupiedEquiv
    {n r : ℕ} (occupied : Finset (Fin n)) :
    Fin (occupied.card + r) ≃
      {mode : Fin (n + r) // ForcedAuxOccupied occupied mode} :=
  Equiv.ofBijective
    (fun i => ⟨forcedAuxModeIndex occupied i,
      forcedAuxModeIndex_occupied occupied i⟩)
    (by
      constructor
      · intro i j h
        apply (forcedAuxModeIndex_strictMono occupied).injective
        exact congrArg Subtype.val h
      · intro ⟨mode, hmode⟩
        cases mode using Fin.addCases with
        | left physical =>
            have hocc : physical ∈ occupied := by
              simpa [ForcedAuxOccupied] using hmode
            let ordinal : Fin occupied.card :=
              (occupied.orderIsoOfFin rfl).symm ⟨physical, hocc⟩
            refine ⟨Fin.castAdd r ordinal, ?_⟩
            apply Subtype.ext
            have h := congrArg Subtype.val
              ((occupied.orderIsoOfFin rfl).apply_symm_apply
                ⟨physical, hocc⟩)
            simpa only [forcedAuxModeIndex, Fin.addCases_left,
              Fin.castAdd_inj, ordinal,
              Finset.coe_orderIsoOfFin_apply] using h
        | right auxiliary =>
            refine ⟨Fin.natAdd occupied.card auxiliary, ?_⟩
            apply Subtype.ext
            simp [forcedAuxModeIndex])

/-- The occupied equivalence sends `i` to the forced auxiliary mode index. -/
@[simp] theorem forcedAuxOccupiedEquiv_val
    {n r : ℕ} (occupied : Finset (Fin n))
    (i : Fin (occupied.card + r)) :
    (forcedAuxOccupiedEquiv occupied i).val =
      forcedAuxModeIndex occupied i := rfl

/-- The forced index of the inverse equivalence recovers the position. -/
@[simp] theorem forcedAuxModeIndex_forcedAuxOccupiedEquiv_symm
    {n r : ℕ} (occupied : Finset (Fin n))
    (position : {mode : Fin (n + r) //
      ForcedAuxOccupied occupied mode}) :
    forcedAuxModeIndex occupied
      ((forcedAuxOccupiedEquiv occupied).symm position) =
      position.val := by
  exact congrArg Subtype.val
    ((forcedAuxOccupiedEquiv occupied).apply_symm_apply position)

end SymPlGH.Core.Gaussian
