module

public import SymPlGH.Problem.Planar.PlanarPottsSeriesSubdivideIter
public import SymPlGH.Problem.Planar.PlanarPottsPolynomial

/-!
# Finite all-edge series subdivision of public plane inputs

The state remembers the original numeric dart labels while the map
grows. A list of original edge-representative darts specifies the
subdivisions. The list is grouped by original occurrence, so all `k`
subdivisions of one original edge are consecutive.

This module proves the certified plane output and exact size counts.
Its selected-Potts quotient and encoded TM2 writer are separate.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- A growing public plane map with the original dart numbers retained. -/
structure OriginalSeriesState (n : ℕ) where
  input : PlanarPottsInput
  oldDart : Fin n → Fin input.val.dartCount
  oldDart_val : ∀ dart, (oldDart dart).val = dart.val

namespace OriginalSeriesState

/-- Begin with the identity copy of every original dart. -/
def initial (input : PlanarPottsInput) :
    OriginalSeriesState input.val.dartCount where
  input := input
  oldDart := id
  oldDart_val := by intro dart; rfl

/-- Subdivide the current edge incident to one original dart. -/
def step {n : ℕ} (state : OriginalSeriesState n)
    (site : Fin n) : OriginalSeriesState n where
  input := seriesSubdividePlanarPottsInput state.input (state.oldDart site)
  oldDart := fun dart => pendantOldDart state.input.val (state.oldDart dart)
  oldDart_val := by
    intro dart
    simpa [pendantOldDart] using state.oldDart_val dart

/-- One series subdivision adds two darts. -/
@[simp] theorem step_dartCount {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) :
    (state.step site).input.val.dartCount =
      state.input.val.dartCount + 2 := rfl

/-- One series subdivision step adds a vertex. -/
@[simp] theorem step_vertexCount {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) :
    (state.step site).input.val.vertexCount =
      state.input.val.vertexCount + 1 :=
  seriesSubdivideMapCode_vertexCount state.input.val
    state.input.property.1 (state.oldDart site)

/-- One series subdivision adds one edge. -/
@[simp] theorem step_edgeCount {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) :
    (state.step site).input.val.edgeCount =
      state.input.val.edgeCount + 1 :=
  seriesSubdivideMapCode_edgeCount state.input.val (state.oldDart site)

/-- A series subdivision keeps the number of faces. -/
@[simp] theorem step_faceCount {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) :
    (state.step site).input.val.faceCount =
      state.input.val.faceCount :=
  seriesSubdivideMapCode_faceCount state.input.val
    state.input.property.1 (state.oldDart site)

/-- Process the original dart labels in their specified order. -/
def run {n : ℕ} : List (Fin n) →
    OriginalSeriesState n → OriginalSeriesState n
  | [], state => state
  | site :: rest, state => run rest (state.step site)

/-- Running no subdivisions leaves the state unchanged. -/
@[simp] theorem run_nil {n : ℕ} (state : OriginalSeriesState n) :
    run [] state = state := rfl

/-- Running a site list subdivides at the head and then the rest. -/
@[simp] theorem run_cons {n : ℕ} (state : OriginalSeriesState n)
    (site : Fin n) (rest : List (Fin n)) :
    run (site :: rest) state = run rest (state.step site) := rfl

/-- A run of subdivisions adds two darts per site. -/
theorem run_dartCount {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n)) :
    (run sites state).input.val.dartCount =
      state.input.val.dartCount + 2 * sites.length := by
  induction sites generalizing state with
  | nil => simp
  | cons site rest ih =>
      rw [run_cons, ih, step_dartCount]
      simp only [List.length_cons]
      omega

end OriginalSeriesState

end SymPlGH.Problem
