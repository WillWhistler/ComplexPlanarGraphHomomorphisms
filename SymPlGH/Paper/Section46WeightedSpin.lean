module

public import SymPlGH.Paper.Section46MatchgateCyclesCorollaryMatrices

/-!
# Colouring transfers on the concentric plane graphs
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}

/-- Independent row transitions, before inserting the radial edges. -/
def rowTensor (A : Fin k → Matrix X X ℂ) : Matrix (Fin k → X) (Fin k → X) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

/-- Each pair of consecutive marked vertices is linked by four parallel edges. -/
def radial (M : Matrix X X ℂ) (x : Fin (k+1) → X) : ℂ :=
  ∏ j : Fin k, (M (x j.castSucc) (x j.succ)) ^ 4

/-- Transfer of the colouring model for one sector. The path length includes the
last edge to the next sector. -/
def spinSector (M : Matrix X X ℂ) (steps : Fin (k+1) → ℕ) :
    Matrix (Fin (k+1) → X) (Fin (k+1) → X) ℂ :=
  Matrix.diagonal (radial M) * rowTensor (fun i => M ^ steps i)

end SymPlGH.Paper.MatchgateCycles.Weighted

