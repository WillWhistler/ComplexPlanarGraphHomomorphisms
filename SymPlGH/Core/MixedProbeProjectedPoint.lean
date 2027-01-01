module

public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks
public import SymPlGH.Core.SupportedCarrierWordPassage

/-!
# The point on a supported two-rail host

The rank-one point on the matrix host is the outer product of the
two rail states. Each rail uses its own physical passage. Projection
to an occupied chart retains the literal point flip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {I D Y : Type*} [Fintype I] [Fintype D] [DecidableEq D]

/-- A transparent matrix can also be read from its intertwining
of the two independent rail arrays. -/
theorem mixedProbePassage_intertwiningPoint [DecidableEq I]
    (A B : Matrix (I × D) (D × I) ℂ) (F : Matrix I I ℂ)
    (blocks : CheckerboardBlockProjections B)
    (rel : ∀ k i, passageBlock A k i * F = F * passageBlock B k i) (j i : D) :
    passageBlock (mixedProbePassage A B) j i *ᵥ entries F = if j = i then entries F else 0 := by
  rw [mixedProbePassage_block_mulVec, mixedProbeBlock_apply]
  simp only [rel, Matrix.mul_assoc, blocks.rowProduct]
  by_cases same : j = i
  · subst j
    simp only [ite_true, ← Matrix.mul_sum, blocks.columnSum, Matrix.mul_one]
  · simp [same, Ne.symm same]
    rfl

variable {X : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- The block read fixes the literal point through a whole letter
with its original letter labels. -/
theorem probePassage_flip_point
    (R : Matrix (Y × D) (D × Y) ℂ) (point : Y → ℂ)
    (fixes : ∀ j i, passageBlock R j i *ᵥ point = if j = i then point else 0)
    (x : D → ℂ) :
    R *ᵥ (fun p => x p.1 * point p.2) = fun p => point p.1 * x p.2 := by
  funext ⟨y,j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have inner (i : D) :
      (∑ z : Y, R (y,j) (i,z) * (x i * point z)) =
        x i * (passageBlock R j i *ᵥ point) y := by
    simp only [Matrix.mulVec, dotProduct, passageBlock, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [inner, fixes]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i _ off
    simp [Ne.symm off]
  · simp

omit [DecidableEq D] in
/-- The sum of the probe rows fixes its uniform unit, with the
host state at the original output address. -/
theorem probePassage_flip_uniformUnit
    (R : Matrix (Y × D) (D × Y) ℂ)
    (rowSum : ∀ j, ∑ i, passageBlock R j i = 1)
    (w : Y → ℂ) :
    R *ᵥ (fun p => (1 : ℂ) * w p.2) = fun p => w p.1 * 1 := by
  funext ⟨y,j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, one_mul, mul_one]
  rw [Finset.sum_comm]
  have read (z : Y) : (∑ i, R (y,j) (i,z)) = (1 : Matrix Y Y ℂ) y z := by
    simpa only [Matrix.sum_apply, passageBlock] using congrFun (congrFun (rowSum j) y) z
  simp only [← Finset.sum_mul, read, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ off
    simp [Ne.symm off]
  · simp

end SymPlGH.CopyPartition
