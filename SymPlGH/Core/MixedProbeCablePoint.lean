module

public import SymPlGH.Core.MixedProbeAtomCarry

/-!
# The transparent matrix identity and the probe unit

For a probe and its genuine dual the two-site cable passes the
ordinary matrix identity. The probe's uniform unit passes every
matrix. The two statements have different support conditions
when one restricts the matrix host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I D : Type*} [Fintype I] [Fintype D]
  (A B : Matrix (I×D) (D×I) ℂ)

/-- Read a literal two-site cable through one matrix block. -/
theorem mixedProbePassage_block_mulVec (i j : D) (X : Matrix I I ℂ) :
    passageBlock (mixedProbePassage A B) j i *ᵥ entries X = entries (mixedProbeBlock A B i j X) := by
  classical
  funext ⟨u,v⟩
  have read := mixedProbePassage_mulVec_single A B i j X u v
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,mul_ite,mul_zero] at read
  rw [Finset.sum_eq_single i] at read
  · simpa only [ite_true,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,passageBlock] using read
  · intro k _ off
    simp [off]
  · simp

variable [DecidableEq I] [DecidableEq D]

/-- The column relation follows from the original passage being
an isometry with Hermitian blocks. -/
theorem passageBlock_columnResolution (iso : Aᴴ*A = 1)
    (herm : ∀ k i, (passageBlock A k i).IsHermitian) (i j : D) :
    (∑ k, passageBlock A k i * passageBlock A k j) = if i = j then 1 else 0 := by
  ext u v
  have read := congrFun (congrFun iso (i,u)) (j,v)
  have swap (a : I) (k : D) : star (A (a,k) (i,u)) = A (u,k) (i,a) :=
    congrFun (congrFun (herm k i) u) a
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,swap,Matrix.one_apply,Prod.mk.injEq] at read
  rw [Finset.sum_comm] at read
  by_cases h : i = j
  · subst j
    simpa only [Matrix.sum_apply,Matrix.mul_apply,passageBlock,true_and,ite_true,Matrix.one_apply] using read
  · simp only [h,false_and,ite_false] at read
    simpa only [Matrix.sum_apply,Matrix.mul_apply,passageBlock,h,ite_false,Matrix.zero_apply] using read

/-- The ambient identity is the transparent point in the
five-rail argument for the cable of one unitary passage. -/
theorem mixedProbePassage_transparentIdentity (iso : Aᴴ*A = 1)
    (herm : ∀ k i, (passageBlock A k i).IsHermitian) (i j : D) :
    passageBlock (mixedProbePassage A A) j i *ᵥ entries (1 : Matrix I I ℂ) =
      if j = i then entries (1 : Matrix I I ℂ) else 0 := by
  rw [mixedProbePassage_block_mulVec,mixedProbeBlock_apply]
  simp only [Matrix.mul_one,passageBlock_columnResolution A iso herm]
  by_cases h : i = j
  · subst j
    simp
  · simp only [h,Ne.symm h,ite_false]
    rfl

/-- The row sums of a unitary COPY passage give column sums by
the column resolution. -/
theorem passageBlock_columnUnit (iso : Aᴴ*A = 1)
    (herm : ∀ k i, (passageBlock A k i).IsHermitian)
    (rowUnit : ∀ k, ∑ i, passageBlock A k i = 1) (i : D) :
    (∑ k, passageBlock A k i) = 1 := by
  calc
    _ = ∑ k, passageBlock A k i * (∑ j, passageBlock A k j) := by
      simp only [rowUnit,Matrix.mul_one]
    _ = ∑ j, ∑ k, passageBlock A k i * passageBlock A k j := by
      simp only [Matrix.mul_sum]
      exact Finset.sum_comm
    _ = _ := by simp [passageBlock_columnResolution A iso herm]

omit [DecidableEq D] in
/-- The uniform code unit passes any vector on the ambient
two-site host. Its restriction needs no supported identity
vector on the host itself. -/
theorem mixedProbePassage_probeUnit
    (aUnit : ∀ k, ∑ i, passageBlock A k i = 1)
    (bUnit : ∀ j, ∑ k, passageBlock B k j = 1) (j : D) :
    (∑ i, passageBlock (mixedProbePassage A B) j i) = 1 := by
  apply Matrix.mulVec_injective
  funext v
  let X : Matrix I I ℂ := Matrix.of fun a b => v (a,b)
  change (∑ i, passageBlock (mixedProbePassage A B) j i) *ᵥ entries X = 1 *ᵥ entries X
  have read : (∑ i, mixedProbeBlock A B i j X) = X := by
    simp only [mixedProbeBlock_apply]
    rw [Finset.sum_comm]
    simp only [← Matrix.sum_mul,aUnit,Matrix.one_mul,← Matrix.mul_sum,bUnit,Matrix.mul_one]
  rw [Matrix.sum_mulVec,Matrix.one_mulVec]
  simp only [mixedProbePassage_block_mulVec]
  calc
    _ = entries (∑ i, mixedProbeBlock A B i j X) := by
      funext ⟨u,w⟩
      simp only [entries,Finset.sum_apply,Matrix.sum_apply]
    _ = _ := congrArg entries read

end SymPlGH.CopyPartition
