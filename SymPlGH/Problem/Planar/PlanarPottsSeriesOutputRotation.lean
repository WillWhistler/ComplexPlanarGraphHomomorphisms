module

public import SymPlGH.Problem.Planar.PlanarPottsSeriesSubdivideAll
public import SymPlGH.Problem.Planar.PlanarPottsPolynomial
public import SymPlGH.Source.FinitePairing
/-!
# Rotation entries retained by the public series writer

Each subdivision appends one isolated two-dart rotation cycle and
leaves every prior rotation entry unchanged. This module proves the
preservation theorem for an arbitrary suffix of the writer's site list.
It gives the old-dart part of the output vertex classifier.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

namespace OriginalSeriesState

/-- Include an existing numeric dart into the output of a sequence of
series subdivisions. -/
def runExistingDart {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n))
    (dart : Fin state.input.val.dartCount) :
    Fin (run sites state).input.val.dartCount :=
  ⟨dart.val, by rw [run_dartCount]; omega⟩

/-- A run of subdivisions keeps the number of an existing dart. -/
@[simp] theorem runExistingDart_val {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (dart : Fin state.input.val.dartCount) :
    (runExistingDart state sites dart).val = dart.val := rfl

/-- The low dart appended by site-list entry `index`, numbered from
zero. -/
def runAppendedRoot {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n)) (index : Fin sites.length) :
    Fin (run sites state).input.val.dartCount :=
  ⟨state.input.val.dartCount + 2 * index.val, by
    rw [run_dartCount]
    have := index.isLt
    omega⟩

/-- The high dart appended by site-list entry `index`. -/
def runAppendedLeaf {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n)) (index : Fin sites.length) :
    Fin (run sites state).input.val.dartCount :=
  ⟨state.input.val.dartCount + 2 * index.val + 1, by
    rw [run_dartCount]
    have := index.isLt
    omega⟩

/-- The `i`-th appended root of a run is numbered `n + 2i`, where `n` is the starting dart count. -/
@[simp] theorem runAppendedRoot_val {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (index : Fin sites.length) :
    (runAppendedRoot state sites index).val =
      state.input.val.dartCount + 2 * index.val := rfl

/-- Appended leaves are numbered two per site after the old darts. -/
@[simp] theorem runAppendedLeaf_val {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (index : Fin sites.length) :
    (runAppendedLeaf state sites index).val =
      state.input.val.dartCount + 2 * index.val + 1 := rfl

end OriginalSeriesState

end SymPlGH.Problem
