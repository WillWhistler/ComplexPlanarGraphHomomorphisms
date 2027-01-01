module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocalPacketProgram
public import SymPlGH.Core.GaussianBorderedForcedAux
public import SymPlGH.Core.GaussianBorderedEvenBlock
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryRowCoefficientBlock

/-!
# Occupied cells of an ordinary bordered chart packet

The finite local record list prints every cell of the full bordered
matrix. Keeping the occupied physical positions and all auxiliary
positions therefore prints the exact matrix of the chart coefficient.
This is the local algebra needed before comparing the globally placed
filtered compiler block with the official row value.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching

variable {P : Presentation 2}

/-- The exact printed local sparse cell at two forced-auxiliary
positions is the occupied bordered chart matrix cell. -/
theorem ordinaryLocalBorderedBlock_forcedAuxCell
    {s : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s)
    (occupied : Finset (Fin s.arity))
    (i j : Fin (occupied.card + chart.auxiliaryCount)) :
    numericSkewCell
      ((forcedAuxModeIndex (r := chart.auxiliaryCount)
          occupied i).val,
       (forcedAuxModeIndex (r := chart.auxiliaryCount)
          occupied j).val)
      (ordinaryLocalBorderedBlock chart) =
    borderedOccupiedQuadratic chart.quadratic chart.linear
      occupied i j := by
  rw [ordinaryLocalBorderedBlock_cell chart]
  exact congrFun (congrFun
    (forcedAuxPrincipalQuadratic_eq_borderedOccupied
      chart.quadratic chart.linear occupied) i) j

end SymPlGH.Bridge.Gaussian
