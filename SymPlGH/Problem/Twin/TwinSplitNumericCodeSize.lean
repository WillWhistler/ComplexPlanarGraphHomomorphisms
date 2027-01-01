module

public import SymPlGH.Problem.Twin.TwinSplitNumericCodeProgram

/-!
# Occurrence counts for the numeric twin-splitting code

The four physical edge families retain their multiplicities. These counts
identify the exact list boundaries used when matching the printed code
with the typed incidence construction.
-/

@[expose] public section

namespace SymPlGH.GHStatement

private theorem length_flatMap_const {α β : Type}
    (xs : List α) (f : α → List β) (n : ℕ)
    (h : ∀ a ∈ xs, (f a).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, (f x).length = n := by
      intro x hx
      exact h x (by simp [hx])
    simp [List.flatMap_cons, ha, ih ht, Nat.add_mul, Nat.add_comm]

/-- There are `m` original edges. -/
@[simp] theorem twinNumericOriginalEdges_length
    (m : ℕ) (package : TwinMomentPackage) :
    (twinNumericOriginalEdges m package).length = m := by
  simp [twinNumericOriginalEdges]

/-- There are `m` times twice the number of even degrees path edges. -/
@[simp] theorem twinNumericPackagePaths_length
    (m : ℕ) (package : TwinMomentPackage) :
    (twinNumericPackagePaths m package).length =
      m * (2 * package.evenDegrees.length) := by
  unfold twinNumericPackagePaths
  calc
    _ = (List.range m).length * (2 * package.evenDegrees.length) := by
      apply length_flatMap_const
      intro edge hedge
      calc
        _ = ([false, true] : List Bool).length * package.evenDegrees.length := by
          apply length_flatMap_const
          intro side hside
          simp
        _ = 2 * package.evenDegrees.length := by simp
    _ = m * (2 * package.evenDegrees.length) := by simp

/-- There are `m` times twice the loop template length loop edges. -/
@[simp] theorem twinNumericPackageLoops_length
    (m : ℕ) (package : TwinMomentPackage) :
    (twinNumericPackageLoops m package).length =
      m * (2 * (twinNumericLoopTemplate package).length) := by
  unfold twinNumericPackageLoops
  calc
    _ = (List.range m).length *
        (2 * (twinNumericLoopTemplate package).length) := by
      apply length_flatMap_const
      intro edge hedge
      calc
        _ = ([false, true] : List Bool).length *
            (twinNumericLoopTemplate package).length := by
          apply length_flatMap_const
          intro side hside
          simp
        _ = 2 * (twinNumericLoopTemplate package).length := by simp
    _ = m * (2 * (twinNumericLoopTemplate package).length) := by simp

/-- The number of twin numeric vertex paths is the sum of the row lengths minus one. -/
@[simp] theorem twinNumericVertexPaths_length
    (package : TwinMomentPackage)
    (rows : PlanarHom.FisherContourOrder.Rows) :
    (twinNumericVertexPaths package rows).length =
      (rows.map (fun row => row.length - 1)).sum := by
  simp [twinNumericVertexPaths, List.length_flatMap]

end SymPlGH.GHStatement
