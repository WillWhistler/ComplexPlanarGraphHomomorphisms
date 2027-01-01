module

public import SymPlGH.Problem.Planar.PlanarPottsSeriesOutputRotation

/-!
# Pairing at the active end of a series-subdivided edge

The site retained by a same-dart subdivision is always paired to the
low dart of the newest appended block. These equations are the first
part of the final all-edge pairing table; statements for the other
path edges need the non-interference proof for later site groups.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

namespace MarkedSeriesInput

/-- Numeric inclusion of a dart from the initial map through a
same-site iteration. -/
def iterateOldDart (state : MarkedSeriesInput) (k : ℕ)
    (dart : Fin state.input.val.dartCount) :
    Fin (iterate k state).input.val.dartCount :=
  ⟨dart.val, by rw [iterate_dartCount]; omega⟩

/-- Old darts keep their numbers. -/
@[simp] theorem iterateOldDart_val (state : MarkedSeriesInput)
    (k : ℕ) (dart : Fin state.input.val.dartCount) :
    (iterateOldDart state k dart).val = dart.val := rfl

/-- The first high dart, retained through all later same-site
subdivisions. -/
def iterateFirstLeaf (state : MarkedSeriesInput) (k : ℕ) :
    Fin (iterate (k + 1) state).input.val.dartCount :=
  ⟨state.input.val.dartCount + 1, by
    rw [iterate_dartCount]
    omega⟩

/-- The first leaf is numbered after the old darts. -/
@[simp] theorem iterateFirstLeaf_val (state : MarkedSeriesInput)
    (k : ℕ) :
    (iterateFirstLeaf state k).val =
      state.input.val.dartCount + 1 := rfl

/-- Iterating first `first` and then `last` subdivisions is the same
same-site writer run as iterating their sum. -/
theorem iterate_add (state : MarkedSeriesInput)
    (first last : ℕ) :
    iterate (first + last) state =
      iterate last (iterate first state) := by
  induction last with
  | zero => simp
  | succ last ih =>
    rw [Nat.add_succ, iterate_succ, ih, iterate_succ]

/-- The low dart of block `index` in a same-site series run. -/
def iterateBlockRoot (state : MarkedSeriesInput)
    (k : ℕ) (index : Fin k) :
    Fin (iterate k state).input.val.dartCount :=
  ⟨state.input.val.dartCount + 2 * index.val, by
    rw [iterate_dartCount]
    have := index.isLt
    omega⟩

/-- The high dart of block `index` in a same-site series run. -/
def iterateBlockLeaf (state : MarkedSeriesInput)
    (k : ℕ) (index : Fin k) :
    Fin (iterate k state).input.val.dartCount :=
  ⟨state.input.val.dartCount + 2 * index.val + 1, by
    rw [iterate_dartCount]
    have := index.isLt
    omega⟩

/-- The `i`-th block root after iterated subdivision is numbered `n + 2i`, where `n` is the
    original dart count. -/
@[simp] theorem iterateBlockRoot_val (state : MarkedSeriesInput)
    (k : ℕ) (index : Fin k) :
    (iterateBlockRoot state k index).val =
      state.input.val.dartCount + 2 * index.val := rfl

/-- Block leaves are numbered two per block after the old darts. -/
@[simp] theorem iterateBlockLeaf_val (state : MarkedSeriesInput)
    (k : ℕ) (index : Fin k) :
    (iterateBlockLeaf state k index).val =
      state.input.val.dartCount + 2 * index.val + 1 := rfl

end MarkedSeriesInput

end SymPlGH.Problem
