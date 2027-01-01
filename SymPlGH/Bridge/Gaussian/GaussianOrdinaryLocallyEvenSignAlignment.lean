module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenPermutationSign
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCorrectedSignAlignment

/-!
# Corrected wire signs on locally even ordinary terms

The costed global phase and selected wire weights equal the sign of
the actual principal permutation even when the local chart entry is
zero. This is the sign identity needed for the complete finite sum.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

variable {P : Presentation 2}

/-- For locally even assignments the corrected sign is the principal sign. -/
theorem ordinaryLocallyEven_correctedSign_eq_principalSign
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask) :
    let haux := ordinaryLocallyEven_auxiliaryCount_even
      tables input assignment heven
    (if (planeInputOrdinaryCorrectedPhaseProgram tables).run input
      then (-1 : P.K) else 1) *
      (∏ edge ∈ mask,
        ordinarySignedWireWeight (K := P.K)
          (ordinaryListVector input.val
            ((planeInputOrdinaryCorrectedMaskProgram tables).run
              input) edge)) =
      (((ordinaryEvenAuxiliaryVertexToPrincipalPerm tables
        input.val input.property.1 assignment haux mask
          hoccupation).sign : ℤ) : P.K) := by
  intro haux
  obtain ⟨baseBits, hbase⟩ :=
    ordinaryLocallyEven_solver_some tables input assignment heven
  rw [ordinaryLocallyEvenPrincipalPerm_sign_eq_publicPhase
    tables input assignment heven mask hoccupation]
  rw [← planeInputOrdinaryCorrectedSign_locallyEven
    tables input baseBits hbase assignment heven
      mask hoccupation]
  rw [ordinarySelectedWireProduct_eq_binaryPhaseSign]
  have hphase (bit : Bool) :
      (if bit then (-1 : P.K) else 1) =
        binaryPhaseSign (K := P.K) (boolFlipBit bit) := by
    cases bit <;> simp
  rw [hphase]
  exact (binaryPhaseSign_add _ _).symm

end SymPlGH.Bridge.Gaussian
