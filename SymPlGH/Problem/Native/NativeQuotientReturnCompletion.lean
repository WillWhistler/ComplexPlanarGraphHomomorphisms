module

public import SymPlGH.Problem.Native.NativeSchurPumpOddHardness
public import SymPlGH.Problem.Native.NativeQuotientClasses
public import SymPlGH.Problem.Paid.PaidNeutralQuotientParity
public import SymPlGH.Problem.Paid.PaidQuotientDiamond
public import SymPlGH.Problem.Paid.PaidReturnSeries
public import SymPlGH.Problem.Paid.PaidOppositeDiamond
public import SymPlGH.Problem.Paid.PaidReturnScale
public import SymPlGH.Problem.Source.SourceDomainAliasBatch

/-!
# Full-diagonal completion on the opposite quotient shore

A paid spectral return on the quotient can have zero rows. Taking a
series power and an opposite diamond gives a paid spectral return with
positive diagonal at every quotient colour. The construction retains
all previous placed labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity.MixedCode PlanarHom.HomogeneousSourceOrientation
open PlanarHom.Complexity (numberFieldEncoding)
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "Dom" => crossDomains l r

/-- A real nonnegative spectral return on the intrinsic quotient with
exact field values and joint payment in the original palette. -/
structure PaidQuotientPump (tag : Fin 2) where
  ambientTable : Matrix (Fin (l+r)) (Fin (l+r)) F.K
  payment : D.PaidNativeSchurBinary tag tag ambientTable
  table : Matrix (Fin q) (Fin q) F.K
  pullback : ∀ a b : Dom tag, ambientTable a.val b.val =
    table (D.quotientClass a.val) (D.quotientClass b.val)
  real_table : Matrix (Fin q) (Fin q) ℝ
  read : ∀ i j, F.complexEmbedding (table i j) = (real_table i j : ℂ)
  nonnegative : ∀ i j, 0 ≤ real_table i j
  psd : real_table.PosSemidef
  spectral : ∃ x y, 0 < psd.isHermitian.eigenvalues x ∧ 0 < psd.isHermitian.eigenvalues y ∧
    psd.isHermitian.eigenvalues x ≠ psd.isHermitian.eigenvalues y

end SymPlGH.TwoSorted.TwinPhaseCompletionData
