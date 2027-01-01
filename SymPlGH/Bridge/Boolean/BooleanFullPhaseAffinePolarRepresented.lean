module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseAffineUnaryRepresented
public import SymPlGH.Complexity.Structured.BooleanFullPhaseAffinePolar
public import Mathlib.Algebra.Module.Pi

/-!
# Meaning of the physical affine polar cell

When both supplied generators have the packet width, the three
costed phase evaluations implement the quadratic polarization law.
The returned Boolean bit is exactly the pulled-back polar form.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian
open LinearMap (BilinForm)

local instance (priority := high) representedAffinePolarFieldGroup :
    AddCommGroup (ZMod 2) :=
  (inferInstance : Field (ZMod 2)).toDivisionRing.toRing.toAddCommGroup
local instance (priority := high) representedAffinePolarPiAdd (n : ℕ) :
    AddCommMonoid (Fin n → ZMod 2) :=
  Pi.addCommMonoid
local instance (priority := high) representedAffinePolarPiModule (n : ℕ) :
    Module (ZMod 2) (Fin n → ZMod 2) :=
  Pi.Function.module (Fin n) (ZMod 2) (ZMod 2)

private theorem polarBit_evenLift (value : ZMod 2) :
    decide (evenLift value = (2 : ZMod 4)) = boolOfF2 value := by
  fin_cases value <;> decide

/-- Exact polar coefficient computed from the physical full-phase
packet and two full-width generator words. -/
theorem booleanFullPhaseAffinePolarProgram_represented
    {n : ℕ}
    (C : BilinForm (ZMod 2) (Fin n → ZMod 2))
    (Q : BooleanModFourQuadratic C)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j,
      boolToF2 (matrix i j) =
        C (Pi.single i 1) (Pi.single j 1))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (Pi.single i 1))
    (first second : List Bool)
    (hfirst : first.length = n)
    (hsecond : second.length = n) :
    booleanFullPhaseAffinePolarProgram.run
      (((booleanMatrixOfFn matrix, List.ofFn phases), first),
        second) =
      boolOfF2
        (C (booleanWordVector n first)
          (booleanWordVector n second)) := by
  let packet : BooleanFullPhaseBranchInput :=
    (booleanMatrixOfFn matrix, List.ofFn phases)
  have hsum : (boolRowXorPadded first second).length = n := by
    simpa [boolRowXorPadded] using hfirst
  have hsumPhase := booleanFullPhaseAtProgram_represented_list
    C Q matrix phases hmatrix hphases
    (boolRowXorPadded first second) hsum
  have hfirstPhase := booleanFullPhaseAtProgram_represented_list
    C Q matrix phases hmatrix hphases first hfirst
  have hsecondPhase := booleanFullPhaseAtProgram_represented_list
    C Q matrix phases hmatrix hphases second hsecond
  rw [booleanFullPhaseAffinePolarProgram_run]
  change decide
    ((((booleanFullPhaseAtProgram.run
      (packet, boolRowXorPadded first second)).val : ZMod 4) -
      ((booleanFullPhaseAtProgram.run (packet, first)).val : ZMod 4) -
      ((booleanFullPhaseAtProgram.run (packet, second)).val : ZMod 4)) = 2) = _
  rw [hsumPhase, hfirstPhase, hsecondPhase]
  have hvector := booleanWordVector_xor n first second hfirst
  change decide
    ((Q (booleanWordVector n (boolRowXorPadded first second)) -
      Q (booleanWordVector n first) -
      Q (booleanWordVector n second)) = 2) = _
  rw [hvector]
  have hpolar :
      Q (booleanWordVector n first + booleanWordVector n second) -
          Q (booleanWordVector n first) -
            Q (booleanWordVector n second) =
        evenLift
          (C (booleanWordVector n first)
            (booleanWordVector n second)) := by
    rw [Q.polar]
    abel
  rw [hpolar]
  exact polarBit_evenLift _

end SymPlGH.Bridge
