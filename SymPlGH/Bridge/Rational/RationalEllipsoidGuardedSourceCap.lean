module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SymPlGH.Complexity.Structured.RationalDyadicSqrtArgumentProgram
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.Real.Sqrt
public import SymPlGH.Complexity.Structured.RationalDyadicSqrtProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidCentralStepProgram
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import SymPlGH.Complexity.Structured.RationalMatrixRankOneProgram
public import SymPlGH.Complexity.Structured.RationalDyadicFloorProgram
public import SymPlGH.Complexity.Structured.RationalDyadicMatrixFloorProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidGuardedStepProgram
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Size
public import SymPlGH.Complexity.Structured.RationalEllipsoidOuterPrecisionProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidScheduledStepProgram
public import Mathlib.Data.Nat.Factorial.Basic
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Statement.RationalHeight
public import SymPlGH.Complexity.Structured.RationalEllipsoidGuardedFoldProgram
public import Mathlib.Tactic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.ConditionallyCompleteLattice.Group
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldStateSize

/-!
# Input-paid cap for guarded rational ellipsoid folds

The framed input pays for the dimension and every supplied cut row.
The geometric state-word budget and completion-marker list therefore
fit one fixed monomial in the complete public source size.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalEllipsoidGuardedSourceCap.QL := listBitEncoding ratBitEncoding
open RationalEllipsoidGuardedSourceCap
abbrev RationalEllipsoidGuardedSourceCap.QLL := listBitEncoding QL
abbrev RationalEllipsoidGuardedSourceCap.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidGuardedSourceCap.Shape := prodBitEncoding QL QLL
abbrev RationalEllipsoidGuardedSourceCap.State := prodBitEncoding Shape UL
abbrev RationalEllipsoidGuardedSourceCap.Source := inputEncoding State QL

/-- A coarse monomial controls the complete state-word budget plus
the physical completion-marker list. -/
theorem rationalEllipsoidStateBitBudget_with_markers_le_monomial
    (n k L : ℕ) (hn : n ≤ L) (hk : k ≤ L)
    (hL : 1 ≤ L) :
    rationalEllipsoidStateBitBudget n k +
        2 * (k + 1) ≤ 65536 * L ^ 4 := by
  let D := 64 * (n + k + 2) ^ 2
  let R := 2 * (n * (D + 1) + 1)
  have hwidth : n + k + 2 ≤ 4 * L := by
    omega
  have hD : D ≤ 1024 * L ^ 2 := by
    dsimp [D]
    calc
      64 * (n + k + 2) ^ 2 ≤
          64 * (4 * L) ^ 2 := by
        gcongr
      _ = 1024 * L ^ 2 := by ring
  have hL3 : L ≤ L ^ 3 := by
    nlinarith [one_le_pow₀ hL (n := 2),
      mul_nonneg (Nat.zero_le L)
        (show 0 ≤ L ^ 2 - 1 by omega)]
  have hL3pos : 1 ≤ L ^ 3 :=
    one_le_pow₀ hL
  have hR : R ≤ 4096 * L ^ 3 := by
    dsimp [R]
    calc
      2 * (n * (D + 1) + 1) ≤
          2 * (L * (1024 * L ^ 2 + 1) + 1) := by
        gcongr
      _ ≤ 4096 * L ^ 3 := by
        nlinarith [hL3, hL3pos]
  have hL3to4 : L ^ 3 ≤ L ^ 4 := by
    gcongr
    omega
  have hLto4 : L ≤ L ^ 4 := by
    nlinarith [hL3, hL3to4]
  have hL4pos : 1 ≤ L ^ 4 :=
    one_le_pow₀ hL
  have hfinal :
      2 * R + 1 +
          2 * (n * (R + 1) + 1) +
            2 * (k + 1) ≤
        65536 * L ^ 4 := by
    calc
      2 * R + 1 +
          2 * (n * (R + 1) + 1) +
            2 * (k + 1) ≤
        2 * (4096 * L ^ 3) + 1 +
          2 * (L * (4096 * L ^ 3 + 1) + 1) +
            2 * (L + 1) := by
          gcongr
      _ ≤ 65536 * L ^ 4 := by
        nlinarith [hL3to4, hLto4, hL4pos]
  simpa only [rationalEllipsoidStateBitBudget,
    D, R] using hfinal

/-- A complete framed unit-marker list uses two bits per marker
and one final two-bit token. -/
theorem ellipsoid_unit_marker_size
    (markers : List Unit) :
    UL.size markers = 2 * (markers.length + 1) := by
  induction markers with
  | nil =>
      rfl
  | cons marker tail ih =>
      simp only [listBitEncoding_size,
        listEncodingTokenCount, unitBitEncoding_size,
        List.length_cons] at ih ⊢
      omega

end SymPlGH.Bridge
