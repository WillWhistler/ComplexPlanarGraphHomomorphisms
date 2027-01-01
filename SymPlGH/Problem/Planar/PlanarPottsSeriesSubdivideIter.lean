module

public import SymPlGH.Problem.Planar.PlanarPottsSeriesSubdivideOrbits

/-!
# Finite same-dart series subdivision

The state retains the distinguished old dart as the public numbered
map grows. Each step uses the proved one-edge plane constructor.
This is the reusable inner loop of the all-edge series writer; it
does not serialize the public code or compare Potts values.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- A certified plane input with a dart retained for subsequent
subdivisions of its current paired edge. -/
structure MarkedSeriesInput where
  input : PlanarPottsInput
  site : Fin input.val.dartCount

namespace MarkedSeriesInput

/-- Subdivide at the retained old dart and retain its numeric copy. -/
def step (state : MarkedSeriesInput) : MarkedSeriesInput where
  input := seriesSubdividePlanarPottsInput state.input state.site
  site := pendantOldDart state.input.val state.site

/-- One marked series step adds two darts. -/
@[simp] theorem step_dartCount (state : MarkedSeriesInput) :
    state.step.input.val.dartCount =
      state.input.val.dartCount + 2 := rfl

/-- A step keeps the site number. -/
@[simp] theorem step_site_val (state : MarkedSeriesInput) :
    state.step.site.val = state.site.val := by
  simp [step, pendantOldDart]

/-- One series subdivision step adds one vertex. -/
@[simp] theorem step_vertexCount (state : MarkedSeriesInput) :
    state.step.input.val.vertexCount =
      state.input.val.vertexCount + 1 := by
  exact seriesSubdivideMapCode_vertexCount state.input.val
    state.input.property.1 state.site

/-- One marked series step adds one edge. -/
@[simp] theorem step_edgeCount (state : MarkedSeriesInput) :
    state.step.input.val.edgeCount =
      state.input.val.edgeCount + 1 := by
  exact seriesSubdivideMapCode_edgeCount state.input.val state.site

/-- A marked series step keeps the number of faces. -/
@[simp] theorem step_faceCount (state : MarkedSeriesInput) :
    state.step.input.val.faceCount =
      state.input.val.faceCount := by
  exact seriesSubdivideMapCode_faceCount state.input.val
    state.input.property.1 state.site

/-- Apply the one-edge plane constructor a concrete finite number of
times to the same retained old dart. -/
def iterate : ℕ → MarkedSeriesInput → MarkedSeriesInput
  | 0, state => state
  | k + 1, state => (iterate k state).step

/-- Iterating zero times leaves the state unchanged. -/
@[simp] theorem iterate_zero (state : MarkedSeriesInput) :
    iterate 0 state = state := rfl

/-- Iterating `k + 1` times is iterating `k` times and then one step. -/
@[simp] theorem iterate_succ (state : MarkedSeriesInput) (k : ℕ) :
    iterate (k + 1) state = (iterate k state).step := rfl

/-- `k` marked series steps add `2k` darts. -/
theorem iterate_dartCount (state : MarkedSeriesInput) (k : ℕ) :
    (iterate k state).input.val.dartCount =
      state.input.val.dartCount + 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iterate_succ, step_dartCount, ih]
      omega

end MarkedSeriesInput

end SymPlGH.Problem
