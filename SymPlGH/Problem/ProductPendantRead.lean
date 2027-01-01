module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Transferring a mark along a rooted Hadamard pendant

A Gram path forces the clone to use the root colour. A second path
with arbitrary split of a neutral period transfers the prescribed
degree residue to the clone. Both middle vertices have the full
edge period as degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

section Values

variable {K X Y : Type*} [Field K] [Fintype Y]

/-- A two-edge path with the two edge multiplicities shown. -/
def bundledPathTable (A : X → Y → K) (front back : ℕ) (i j : X) : K :=
  ∑ u : Y, A i u ^ front * A j u ^ back

/-- A neutral split makes a path constant on the diagonal. -/
theorem bundledPathTable_diag (A : X → Y → K)
    {period front back : ℕ} (periodic : ∀ i u, A i u ^ period = 1)
    (total : front + back = period) (i : X) :
    bundledPathTable A front back i i = (Fintype.card Y : K) := by
  simp only [bundledPathTable, ← pow_add, total, periodic, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

variable [Fintype X]

end Values

section Degrees

/-- The flexible path uses this many edges at the original root.
The Gram path uses one more, so the transfer is positive. -/
def transferMultiplicity (g residue : ℕ) : ℕ :=
  g - residue - 1

/-- The clone sees the mark's grade and the original root gains its
additive inverse. The two path junctions both have neutral degree. -/
theorem markedHadamardPendant_degrees {g residue period : ℕ}
    (legal : residue < g) (positive : 0 < period) (divides : g ∣ period) :
    let front := transferMultiplicity g residue
    let back := period - front
    front + back = period ∧
    (period - 1 + back) % g = residue ∧
    (1 + front + residue) % g = 0 ∧ period % g = 0 := by
  dsimp
  have gradePositive : 0 < g := by omega
  have bound := Nat.le_of_dvd positive divides
  have splitTotal : transferMultiplicity g residue + (period - transferMultiplicity g residue) =
      period := Nat.add_sub_of_le (by unfold transferMultiplicity; omega)
  have transferTotal : 1 + transferMultiplicity g residue + residue = g := by
    unfold transferMultiplicity
    omega
  have neutral : 2 * period ≡ 0 [MOD g] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right divides 2)
  have clone : (period - 1 + (period - transferMultiplicity g residue)) ≡ residue [MOD g] := by
    apply Nat.ModEq.add_right_cancel' (1 + transferMultiplicity g residue)
    have total : period - 1 + (period - transferMultiplicity g residue) +
        (1 + transferMultiplicity g residue) = 2 * period := by omega
    rw [total, show residue + (1 + transferMultiplicity g residue) = g by omega]
    simpa only [Nat.ModEq, Nat.mod_self, Nat.zero_mod] using neutral
  exact ⟨splitTotal, (show _ % g = residue % g from clone).trans
    (Nat.mod_eq_of_lt legal), by rw [transferTotal, Nat.mod_self],
    Nat.mod_eq_zero_of_dvd divides⟩

/-- Retaining the first mark at the old vertex and attaching all
remaining marks preserves legality of the original mark word. -/
theorem markedHadamardPendents_rootGrade {g degree first : ℕ}
    (firstLegal : first < g) (rest : List ℕ) (legal : ∀ r ∈ rest, r < g)
    (wordGrade : (first + rest.sum) % g = degree % g) :
    (degree + (rest.map fun r => 1 + transferMultiplicity g r).sum) % g = first := by
  let transfer (marks : List ℕ) := (marks.map fun r => 1 + transferMultiplicity g r).sum
  have neutral (marks : List ℕ) (small : ∀ r ∈ marks, r < g) :
      marks.sum + transfer marks ≡ 0 [MOD g] := by
    induction marks with
    | nil => simp [transfer, Nat.ModEq]
    | cons r marks ih =>
        have step : r + (1 + transferMultiplicity g r) = g := by
          have bound := small r (by simp)
          unfold transferMultiplicity
          omega
        have stepNeutral : r + (1 + transferMultiplicity g r) ≡ 0 [MOD g] := by
          simp [step, Nat.ModEq]
        have body := ih (fun r hr => small r (by simp [hr]))
        simpa [transfer, List.sum_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          stepNeutral.add body
  have start : degree ≡ first + rest.sum [MOD g] := wordGrade.symm
  have finish : degree + transfer rest ≡ first [MOD g] := by
    apply (start.add_right (transfer rest)).trans
    rw [Nat.add_assoc]
    simpa only [Nat.add_zero] using (neutral rest legal).add_left first
  exact (show _ % g = first % g from finish).trans (Nat.mod_eq_of_lt firstLegal)

end Degrees

end SymPlGH.TwoSorted
