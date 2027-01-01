module

public import SymPlGH.Core.MixedProbeChannelAnchors
public import SymPlGH.Core.MixedProbeCableUnitary

/-!
# The physical passage and its turned rail

An old word carries a passage natural for the physical COPY.
Taking the genuine transpose on the second rail makes the
transport channel a unitary sandwich. Both unit flips use the
uniform vector of the physical host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix

variable {I D : Type*} (A : Matrix (I × D) (D × I) ℂ)

/-- Fix the physical output and input and retain the whole old
carrier as the matrix coordinate. -/
def oldCarrierPassageBlock (out inp : I) : Matrix D D ℂ :=
  fun k j => A (out,k) (j,inp)

/-- Hermiticity is on the carrier block fixed by the physical
labels. The adjoints of the other block system are supplied by
the turned rail. -/
theorem oppositeProbe_companion
    (selfAdjoint : ∀ out inp, (oldCarrierPassageBlock A out inp).IsHermitian)
    (k i : D) : (passageBlock (oppositeProbePassage A) k i)ᴴ = passageBlock A k i := by
  ext p s
  exact congrFun (congrFun (selfAdjoint p s).eq k) i

variable [Fintype I] [DecidableEq I] [DecidableEq D]

/-- Turning both the order and direction of the rail preserves the
two unitary identities. -/
theorem oppositeProbePassage_unitary [Fintype D] (iso : Aᴴ*A = 1) (coiso : A*Aᴴ = 1) :
    (oppositeProbePassage A)ᴴ * oppositeProbePassage A = 1 ∧
    oppositeProbePassage A * (oppositeProbePassage A)ᴴ = 1 := by
  apply reindexPassage_unitary (Equiv.prodComm I D) (Equiv.prodComm D I) Aᵀ
  · rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      coiso, Matrix.transpose_one]
  · rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      iso, Matrix.transpose_one]

local notation "η" => (1 : I → ℂ)

omit [DecidableEq I] in
/-- Row resolution of the old-carrier blocks gives the original
physical unit flip for each pair of carrier indices. -/
theorem oldCarrierPassage_hostUnit
    (rows : ∀ p, ∑ s, oldCarrierPassageBlock A p s = 1) (k i : D) :
    passageBlock A k i *ᵥ η = if k = i then η else 0 := by
  funext p
  have read := congrFun (congrFun (rows p) k) i
  simp only [Matrix.sum_apply, oldCarrierPassageBlock, Matrix.one_apply] at read
  by_cases same : k = i <;> simpa [same, passageBlock, Matrix.mulVec, dotProduct] using read

omit [DecidableEq I] in
/-- Column resolution gives the same physical unit flip for the
turned rail. No vector of the old carrier is required. -/
theorem oldCarrierPassage_turnedHostUnit
    (columns : ∀ s, ∑ p, oldCarrierPassageBlock A p s = 1) (k i : D) :
    passageBlock (oppositeProbePassage A) k i *ᵥ η = if k = i then η else 0 := by
  funext s
  have read := congrFun (congrFun (columns s) i) k
  simp only [Matrix.sum_apply, oldCarrierPassageBlock, Matrix.one_apply] at read
  by_cases same : k = i
  · subst i
    simpa [passageBlock, oppositeProbePassage, Matrix.mulVec, dotProduct] using read
  · simpa [same, Ne.symm same, passageBlock, oppositeProbePassage, Matrix.mulVec, dotProduct] using read

omit [Fintype I] [DecidableEq I] [DecidableEq D] in
/-- The two-rail coefficient is the ordered product of the two
physical block reads on the whole old carrier. -/
theorem oldCarrierTwoRail_apply [Fintype D] (α β : D) (z w i j : I) :
    mixedProbePassage A (oppositeProbePassage A) ((z,w),β) (α,(i,j)) =
      (oldCarrierPassageBlock A w j * oldCarrierPassageBlock A z i) β α := by
  rw [mixedProbePassage_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end SymPlGH.CopyPartition
