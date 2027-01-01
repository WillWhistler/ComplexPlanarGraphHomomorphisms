module

public import SymPlGH.Problem.TwoSorted.TwoSortedTensorValue
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue

/-!
# Powered grid and Hadamard tables on one two-shore graph

In the normalized product value, an edge bundle of length `k` raises
the original entry to power `k` and multiplies the degree read on
each shore by `k`. Neutral grid phases and grid rows then leave the
Ising product kernel at the powered amplitudes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators

namespace IsingGrid

variable {K : Type*} [CommSemiring K] {layers : ℕ}

/-- The product of two-state kernels with diagonal entry one. -/
def kernel (ρ : Fin layers → K) (x y : Fin layers → Fin 2) : K :=
  ∏ j : Fin layers, if x j = y j then 1 else ρ j

/-- The `k`-th power of the layered kernel is the kernel of the `k`-th powers of the weights. -/
theorem kernel_pow (ρ : Fin layers → K) (k : ℕ) (x y : Fin layers → Fin 2) :
    kernel ρ x y ^ k = kernel (fun j => ρ j ^ k) x y := by
  unfold kernel
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : x j = y j <;> simp [h]

end IsingGrid

/-- A shore's literal degree-residue rows with the row at zero normalized
to one for each colour. -/
structure PeriodicShoreTable (C K : Type*) [One K] where
  period : ℕ
  period_pos : 0 < period
  rows : Fin period → C → K
  zero_row : ∀ x, rows ⟨0, period_pos⟩ x = 1

namespace PeriodicShoreTable

variable {C K : Type*} [One K]

/-- Read the row at the residue of the actual degree. -/
def read (T : PeriodicShoreTable C K) (degree : ℕ) : C → K :=
  T.rows ⟨degree % T.period, Nat.mod_lt _ T.period_pos⟩

end PeriodicShoreTable

/-- A block on product colours with a grid phase and an independent
Hadamard table, and a separate periodic row for each factor and shore. -/
structure SplitPeriodicTables (layers : ℕ) (L R K : Type*) [One K] where
  rho : Fin layers → K
  gridPhase : (Fin layers → Fin 2) → (Fin layers → Fin 2) → K
  hadamard : L → R → K
  gridLeft : PeriodicShoreTable (Fin layers → Fin 2) K
  gridRight : PeriodicShoreTable (Fin layers → Fin 2) K
  hadamardLeft : PeriodicShoreTable L K
  hadamardRight : PeriodicShoreTable R K

namespace SplitPeriodicTables

variable {layers : ℕ} {L R K : Type*} [CommSemiring K]

/-- The edge table of the split: the grid phase and Ising kernel on the spins times the Hadamard
    entry on the labels. -/
def edge (D : SplitPeriodicTables layers L R K)
    (x : (Fin layers → Fin 2) × L) (y : (Fin layers → Fin 2) × R) : K :=
  (D.gridPhase x.1 y.1 * IsingGrid.kernel D.rho x.1 y.1) * D.hadamard x.2 y.2

/-- The left vertex weight of a degree: the grid read times the Hadamard read. -/
def leftWeight (D : SplitPeriodicTables layers L R K)
    (degree : ℕ) (x : (Fin layers → Fin 2) × L) : K :=
  D.gridLeft.read degree x.1 * D.hadamardLeft.read degree x.2

/-- The right vertex weight of a degree: the grid read times the Hadamard read. -/
def rightWeight (D : SplitPeriodicTables layers L R K)
    (degree : ℕ) (y : (Fin layers → Fin 2) × R) : K :=
  D.gridRight.read degree y.1 * D.hadamardRight.read degree y.2

variable [Fintype L] [Fintype R]

/-- The powered product value on the original numbered graph. -/
def poweredValue (D : SplitPeriodicTables layers L R K) (k : ℕ)
    (g : GraphCode) (h : g.Valid) : K :=
  weightedEdgeTableValue g h (fun _ x y => D.edge x y ^ k)
    (fun v => D.leftWeight (k * g.leftDegree v))
    (fun v => D.rightWeight (k * g.rightDegree v))

end SplitPeriodicTables

end SymPlGH.TwoSorted
