module

public import SymPlGH.Problem.SplitPoweredTables

/-!
# Neutral Hadamard powers and the weighted grid value

A power that clears the Hadamard phases and periods leaves one
independent Hadamard colour at each vertex. On the grid, a common
congruence fixes the phases and degree rows while the amplitudes
retain their actual powers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SplitPeriodicTables

variable {layers : ℕ} {L R K : Type*} [CommSemiring K]

/-- The grid with phases and degree rows raised or read at the target
power, and independently supplied amplitudes. -/
def gridValueWithAmplitudes (D : SplitPeriodicTables layers L R K) (target : ℕ)
    (amplitudes : Fin layers → K) (g : GraphCode) (h : g.Valid) : K :=
  weightedEdgeTableValue g h
    (fun _ x y => D.gridPhase x y ^ target * IsingGrid.kernel amplitudes x y)
    (fun v => D.gridLeft.read (target * g.leftDegree v))
    (fun v => D.gridRight.read (target * g.rightDegree v))

/-- The grid part of a uniform edge thickening on the original graph. -/
def poweredWeightedGridValue (D : SplitPeriodicTables layers L R K) (k : ℕ)
    (g : GraphCode) (h : g.Valid) : K :=
  D.gridValueWithAmplitudes k (fun j => D.rho j ^ k) g h

variable [Fintype L] [Fintype R]

end SymPlGH.TwoSorted.SplitPeriodicTables
