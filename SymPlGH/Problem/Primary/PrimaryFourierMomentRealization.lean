module

public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Galois.Basic
public import SymPlGH.Core.Finite.FinitePositiveRationalDenominator
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinMeasure
public import SymPlGH.Problem.Ordered.OrderedMomentSplitWeights
public import SymPlGH.Problem.GridCoreInvertibility

/-!
# Realizing the Fourier moments by physical twin phases

Each computed multiplicity is the exact number of physical copies
of its root phase. The class coordinate stays fixed, and the
symmetric interaction is the ordinary public bipartite block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r n : ℕ}

/-- A physical colour records its class, its root exponent and the
copy within the specified multiplicity. -/
abbrev PhaseCopy {c n : ℕ} (count : Fin c → Fin n → ℕ) :=
  Σ i : Fin c, Σ j : Fin n, Fin (count i j)

def phaseCopyNumber {c : ℕ} (count : Fin c → Fin n → ℕ) :
    Fin (Fintype.card (PhaseCopy count)) ≃ PhaseCopy count :=
  (Fintype.equivFin _).symm

variable (kernel : Fin l → Fin r → F.K)
  (left : Fin l → Fin n → ℕ) (right : Fin r → Fin n → ℕ)
  (ζ : F.K) (primitive : IsPrimitiveRoot ζ n) (positive : 0 < n) (coupon : ℕ)

/-- Build the unmarked public member using only the fixed roots
and their literal physical multiplicities. -/
def phaseCountCompletionData :
    TwinPhaseCompletionData F (Fintype.card (PhaseCopy left)) (Fintype.card (PhaseCopy right)) l r where
  leftClass x := (phaseCopyNumber left x).1
  rightClass x := (phaseCopyNumber right x).1
  core := kernel
  leftPhase x := ζ ^ (phaseCopyNumber left x).2.1.val
  rightPhase x := ζ ^ (phaseCopyNumber right x).2.1.val
  period := n
  period_pos := positive
  leftPhase_pow x := by rw [pow_right_comm,primitive.pow_eq_one,one_pow]
  rightPhase_pow x := by rw [pow_right_comm,primitive.pow_eq_one,one_pow]
  couponExponent := coupon

local notation "S" => phaseCountCompletionData kernel left right ζ primitive positive coupon

variable {q p l₀ r₀ : ℕ} (D : TwinPhaseCompletionData F l₀ r₀ q q)
    (retained : Fin p → Fin p → F.K) (L R : Fin p → Fin n → ℕ)

end SymPlGH.TwoSorted
