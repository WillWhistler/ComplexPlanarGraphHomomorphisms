module

public import SymPlGH.Core.OldCarrierTwoRailPassage
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Support of the transported marked atom

The trace of a product of two old-carrier projections is
the squared Hilbert–Schmidt norm of their product. This
makes the transported vacuum nonnegative and controls
every matrix coefficient on any zero entry of that vacuum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix ComplexOrder

section Trace

variable {D : Type*} [Fintype D]

/-- The trace of a product of projections is nonnegative and vanishes only when the product does. -/
theorem projectionProduct_trace_nonneg_and_zero (P Q : Matrix D D ℂ)
    (pHerm : P.IsHermitian) (pIdem : IsIdempotentElem P)
    (qHerm : Q.IsHermitian) (qIdem : IsIdempotentElem Q) :
    0 ≤ (Q * P).trace ∧ ((Q * P).trace = 0 ↔ Q * P = 0) := by
  have gram : ((Q * P)ᴴ * (Q * P)).trace = (Q * P).trace := by
    calc
      _ = (P * (Q * Q) * P).trace := by
        rw [Matrix.conjTranspose_mul, pHerm.eq, qHerm.eq]
        simp only [Matrix.mul_assoc]
      _ = (Q * P).trace := by
        rw [qIdem.eq, Matrix.trace_mul_comm (P*Q) P, ← Matrix.mul_assoc P P Q, pIdem.eq,
          Matrix.trace_mul_comm P Q]
  rw [← gram]
  exact ⟨(Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg,
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff⟩

end Trace

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D] [Nonempty D]

/-- Zero vacuum entries kill each contributing projector
product on the support of the original marked atom. -/
theorem transported_vacuum_support
    (h : I → I → Matrix D D ℂ)
    (hermitian : ∀ z i, (h z i).IsHermitian)
    (idempotent : ∀ z i, IsIdempotentElem (h z i))
    (M N : Matrix I I ℂ) (source : ∀ i j, 0 ≤ M i j)
    (image : ∀ z w, (∑ i, ∑ j, M i j • (h w j * h z i)) = N z w • (1 : Matrix D D ℂ)) :
    (∀ z w, 0 ≤ N z w) ∧
      (∀ z w i j, N z w = 0 → M i j ≠ 0 → h w j * h z i = 0) := by
  let d : ℂ := Fintype.card D
  have dLive : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have invNonneg : 0 ≤ d⁻¹ := by
    change (0 : ℂ) ≤ (Fintype.card D : ℂ)⁻¹
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  have trace (z w : I) :
      ∑ i, ∑ j, M i j * (h w j * h z i).trace = N z w * d := by
    simpa only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, d]
      using congrArg Matrix.trace (image z w)
  have gram (z w i j : I) := projectionProduct_trace_nonneg_and_zero
    (h z i) (h w j) (hermitian z i) (idempotent z i) (hermitian w j) (idempotent w j)
  have nonneg (z w i j : I) : 0 ≤ M i j * (h w j * h z i).trace :=
    mul_nonneg (source i j) (gram z w i j).1
  constructor
  · intro z w
    have value : 0 ≤ ∑ i, ∑ j, M i j * (h w j * h z i).trace :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => nonneg z w i j))
    rw [trace z w] at value
    have scaled := mul_nonneg value invNonneg
    rwa [mul_assoc, mul_inv_cancel₀ dLive, mul_one] at scaled
  · intro z w i j zero supported
    have total := trace z w
    rw [zero, zero_mul] at total
    have row := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => nonneg z w i j))).mp total i (Finset.mem_univ i)
    have term := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => nonneg z w i j)).mp row j (Finset.mem_univ j)
    exact (gram z w i j).2.mp ((mul_eq_zero.mp term).resolve_left supported)

omit [Nonempty D] in
/-- If the cable's projector products vanish on the occupied
source entries, all Kraus columns of the twirl vanish at this
output entry. -/
theorem mixedProbeKrausSpan_zero_at {Z : Type*}
    (A : Matrix (I × D) (D × I) ℂ) (U : Matrix (I × I) Z ℂ) (M : Matrix I I ℂ)
    (source : ∀ v ∈ krausColumnSpan U, ∀ i j, M i j = 0 → v (i,j) = 0)
    (z w : I)
    (products : ∀ i j, M i j ≠ 0 →
      oldCarrierPassageBlock A w j * oldCarrierPassageBlock A z i = 0) :
    ∀ v ∈ krausColumnSpan (mixedProbeFactor A (oppositeProbePassage A) U), v (z,w) = 0 := by
  let vanished : Submodule ℂ ((I × I) → ℂ) := LinearMap.ker (LinearMap.proj (z,w))
  have span : krausColumnSpan (mixedProbeFactor A (oppositeProbePassage A) U) ≤ vanished := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k,x,y⟩,rfl⟩
    let X := adjacentKraus U k
    change mixedProbeBlock A (oppositeProbePassage A) x y X z w = 0
    change ChannelProjection.entries (mixedProbeBlock A (oppositeProbePassage A) x y X) (z,w) = 0
    rw [← mixedProbePassage_mulVec_single A (oppositeProbePassage A) x y X z w]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, oldCarrierTwoRail_apply, mul_ite, mul_zero]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases present : M i j = 0
    · have occupied : ChannelProjection.entries X ∈ krausColumnSpan U :=
        Submodule.subset_span (Set.mem_range_self k)
      rw [source _ occupied i j present]
      simp
    · rw [products i j present]
      simp
  exact fun v hv => span hv

end SymPlGH.CopyPartition
