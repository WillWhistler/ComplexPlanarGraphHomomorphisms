module

public import SymPlGH.Problem.Paid.PaidQuotientWidthMoments
public import SymPlGH.Problem.Paid.PaidQuotientLiteralDiamond
public import SymPlGH.Problem.Native.NativePumpSelection
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import SymPlGH.Problem.Native.NativeNeutralDiamondCaps
public import SymPlGH.Core.Matrix.MatrixClassAverageRange
public import SymPlGH.Problem.OppositeDiamondSupportBound
public import SymPlGH.Problem.OppositeDiamondTwinBound
public import SymPlGH.Problem.NonnegativeTensorTwinQuotient
public import SymPlGH.Problem.InvertibleTwinPullback
public import SymPlGH.Problem.OppositeDiamondSupportDualTwins
public import SymPlGH.Problem.SaturatedDiamondFourCycle

@[expose] public section

attribute [local simp] Function.swap

/-!
# Largest support ratio and rank for jointly paid quotient pumps

All candidates use the same original public oracle. The rule compares
both original shores and allows the selected chord to be effectively
adjoinable. The competing diamond uses that chord in its actual
placed roster, including every old companion.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant Matrix SymPlGH.Core
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q}
variable {tag : Fin 2}

/-- Count occupied entries at the given quotient colour. -/
def supportWidth (Q : D.PaidQuotientPump tag) (a : Fin q) : ℕ :=
  Nat.card {j // Q.real_table a j ≠ 0}

/-- Count equal rows at that same quotient colour. -/
def twinWidth (Q : D.PaidQuotientPump tag) (a : Fin q) : ℕ :=
  Nat.card {j // Q.real_table a = Q.real_table j}

/-- The exact ratio used before comparing ranks. -/
def ratio (Q : D.PaidQuotientPump tag) (a : Fin q) : ℚ :=
  (Q.supportWidth a : ℚ) / Q.twinWidth a

local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
