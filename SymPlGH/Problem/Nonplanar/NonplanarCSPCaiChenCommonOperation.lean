module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPMalTsevPaletteFromCertificate
public import SymPlGH.Problem.Nonplanar.NonplanarRowRayPPRelation
public import SymPlGH.Problem.Nonplanar.NonplanarCSPAssignmentRealizable

/-!
# One operation for the base support and all marginal row classes

The frame constructor and Cai–Chen's later row-class witnesses must
use the same Mal'tsev operation. Finite type supplies one operation
for the entire primitive-positive support closure, including the
original generators and phase-Gram row equivalences of every
realizable marginal. This module records that shared resource at the
public checked-CSP interface. It supplies preservation, not a
costed frame for any marginal row class.
-/

@[expose] public section

namespace SymPlGH.Problem

open CSP

variable {d : ℕ}

/-- A common operation preserving the phase-Gram relation also
preserves any class obtained by fixing its second prefix. -/
theorem nonzeroRowRayClass_preserved_of_common
    (P : Statement.Presentation d)
    {n : ℕ}
    (f : (Fin (n + 1) → Fin d) → P.K)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hrelation : PreservesRelation operation
      (NonplanarNonzeroRowRayRelation P f))
    (representative : Fin n → Fin d) :
    PreservesRelation operation
      (fun row : Fin n → Fin d =>
        NonplanarNonzeroRowRayRelation P f
          (Fin.append row representative)) := by
  intro first second third hfirst hsecond hthird
  have h := hrelation
    (Fin.append first representative)
    (Fin.append second representative)
    (Fin.append third representative)
    hfirst hsecond hthird
  have hpointwise :
      (fun i : Fin (n + n) =>
        operation (Fin.append first representative i)
          (Fin.append second representative i)
          (Fin.append third representative i)) =
      Fin.append
        (fun i => operation (first i) (second i)
          (third i)) representative := by
    funext i
    cases i using Fin.addCases with
    | left i => simp
    | right i =>
        simp only [Fin.append_right]
        exact hmalTsev.1 (representative i)
          (representative i)
  simpa only [hpointwise] using h

end SymPlGH.Problem
