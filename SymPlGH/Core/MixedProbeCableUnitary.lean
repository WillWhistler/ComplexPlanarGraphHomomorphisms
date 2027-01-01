module

public import SymPlGH.Core.MixedProbeCableSpan
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# Unitarity and coefficients of the mixed probe cable

The left leg uses the original passage. The right leg uses its
transpose in the reversed order of the two physical sites.
Their two successive placements are unitary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I D : Type*} (A B : Matrix (I×D) (D×I) ℂ)

/-- The second leg is the turned probe in its reversed port order. -/
def oppositeProbePassage : Matrix (I×D) (D×I) ℂ :=
  Bᵀ.submatrix (Equiv.prodComm I D) (Equiv.prodComm D I)

variable [Fintype D]

/-- Position the two signed passages on the two constituent
matrix sites with the probe originally to their left. -/
def mixedProbePassage : Matrix ((I×I)×D) (D×(I×I)) ℂ :=
  (successiveCablePassage Aᴴ (oppositeProbePassage B)ᴴ)ᴴ

/-- The entries of the mixed probe passage are sums of products of entries of the blocks of the two
    passages. -/
theorem mixedProbePassage_apply (i j : D) (a b u v : I) :
    mixedProbePassage A B ((u,v),j) (i,(a,b)) =
      ∑ k, passageBlock A k i u a * passageBlock B k j b v := by
  simp only [mixedProbePassage,Matrix.conjTranspose_apply,successiveCablePassage,
    Matrix.mul_apply,star_sum,star_mul,passageBlock,star_star,oppositeProbePassage,
    Matrix.submatrix_apply,Matrix.transpose_apply,Equiv.prodComm_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype I] [DecidableEq I] [DecidableEq D]

/-- Both unitary equations survive the two ordered placements. -/
theorem mixedProbePassage_unitary
    (aIso : Aᴴ*A = 1) (aCoiso : A*Aᴴ = 1)
    (bIso : Bᴴ*B = 1) (bCoiso : B*Bᴴ = 1) :
    (mixedProbePassage A B)ᴴ * mixedProbePassage A B = 1 ∧
      mixedProbePassage A B * (mixedProbePassage A B)ᴴ = 1 := by
  have b1 : (Bᵀ)ᴴ*Bᵀ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul,
      bCoiso,Matrix.transpose_one]
  have b2 : Bᵀ*(Bᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul,
      bIso,Matrix.transpose_one]
  obtain ⟨tIso,tCoiso⟩ := reindexPassage_unitary (Equiv.prodComm I D) (Equiv.prodComm D I) Bᵀ b1 b2
  have c := successiveCablePassage_unitary Aᴴ (oppositeProbePassage B)ᴴ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using aCoiso)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using aIso)
    (by simpa only [Matrix.conjTranspose_conjTranspose,oppositeProbePassage] using tCoiso)
    (by simpa only [Matrix.conjTranspose_conjTranspose,oppositeProbePassage] using tIso)
  simpa only [mixedProbePassage,Matrix.conjTranspose_conjTranspose] using And.intro c.2 c.1

omit [DecidableEq I] in
/-- A single probe label acts on its occupied host slot by the
mixed Kraus coefficient at each target probe label. -/
theorem mixedProbePassage_mulVec_single (i j : D) (X : Matrix I I ℂ) (u v : I) :
    (mixedProbePassage A B *ᵥ (fun p => if p.1 = i then entries X p.2 else 0)) ((u,v),j) =
      entries (mixedProbeBlock A B i j X) (u,v) := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,mixedProbePassage_apply,mul_ite,mul_zero,
    mixedProbeBlock_apply,entries,Matrix.sum_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    calc
      _ = ∑ a, ∑ b, ∑ k, (passageBlock A k i u a * passageBlock B k j b v) * X a b := rfl
      _ = ∑ k, ∑ b, ∑ a, (passageBlock A k i u a * passageBlock B k j b v) * X a b := by
        calc
          _ = ∑ a, ∑ k, ∑ b, (passageBlock A k i u a * passageBlock B k j b v) * X a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ a, ∑ b, (passageBlock A k i u a * passageBlock B k j b v) * X a b := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro a _
        simp only [mul_assoc,mul_comm (passageBlock B k j b v) (X a b)]
  · intro k _ off
    simp [off]
  · simp

end SymPlGH.CopyPartition
