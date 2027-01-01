module

public import SymPlGH.Core.TransparentReaderCompletion
public import SymPlGH.Core.Native.NativeOppositePassageTraceMate

/-!
# The transparent completion uses the inverse current's cable
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open SymPlGH.NativeOwner
open scoped Matrix

variable {I Z M : Type} [Fintype I] [Fintype Z] [Fintype M] [DecidableEq M]

omit [Fintype I] [Fintype M] [DecidableEq M] in
private theorem equalSourceCable_block_hermitian
    (T : Matrix (I × Z) (Z × I) ℂ)
    (hermitian : ∀ a b, (passageBlock T a b).IsHermitian) (a b : Z) :
    (passageBlock (mixedProbePassage T T) a b).IsHermitian := by
  change (passageBlock (mixedProbePassage T T) a b)ᴴ = _
  ext ⟨u,v⟩ ⟨x,y⟩
  change star (mixedProbePassage T T ((x,y),a) (b,(u,v))) =
    mixedProbePassage T T ((u,v),a) (b,(x,y))
  rw [mixedProbePassage_apply,mixedProbePassage_apply,star_sum]
  apply Finset.sum_congr rfl
  intro k _
  have turn (d : Z) (j i : I) : star (passageBlock T k d j i) = passageBlock T k d i j :=
    congrArg (fun M : Matrix I I ℂ => M i j) (hermitian k d).eq
  rw [star_mul,turn,turn,mul_comm]

/-- The equal-source cable on the raw inverse chart is the
literal mate of the same cable on the forward bank chart. -/
theorem inverseChart_restrict_equalSourceCable
    (T : Matrix (I × Z) (Z × I) ℂ) (hermitian : ∀ a b, (passageBlock T a b).IsHermitian)
    (J : Matrix (I × I) M ℂ) :
    let K := (J.map (starRingEnd ℂ)).submatrix Prod.swap id
    let B := mixedProbePassage T T
    filledReaderPassageMate (restrictProbePassage J B) = restrictProbePassage K B := by
  intro K B
  have left : K.map (starRingEnd ℂ) * (1 : Matrix M M ℂ) = J.submatrix Prod.swap id := by
    rw [Matrix.mul_one]
    ext p a
    exact star_star _
  have right : J.map (starRingEnd ℂ) * (1 : Matrix M M ℂ).transpose = K.submatrix Prod.swap id := by
    rw [Matrix.transpose_one,Matrix.mul_one]
    ext p a
    cases p
    rfl
  ext ⟨m,y⟩ ⟨x,a⟩
  have read := oppositePassage_traceMate J K 1 T hermitian left right m a
  change (∑ n : M, (1 : Matrix M M ℂ) n a • passageBlock (restrictProbePassage K B)ᴴ n m) =
    ∑ b : M, (1 : Matrix M M ℂ) m b • returningBlock (restrictProbePassage J B) b a at read
  simp only [Matrix.one_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at read
  have raw := congrArg (fun M : Matrix Z Z ℂ => M x y) read
  change star (restrictProbePassage K B (m,y) (x,a)) = restrictProbePassage J B (m,x) (y,a) at raw
  have self : (passageBlock (restrictProbePassage J B) x y).IsHermitian := by
    rw [restrictProbePassage_block]
    change (Jᴴ * passageBlock B x y * J)ᴴ = _
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      (equalSourceCable_block_hermitian T hermitian x y).eq,Matrix.mul_assoc]
  have mate : star (restrictProbePassage J B (m,x) (y,a)) = restrictProbePassage J B (a,x) (y,m) :=
    congrArg (fun M : Matrix _ _ ℂ => M a m) self.eq
  have result := congrArg star raw
  rw [star_star,mate] at result
  exact result.symm

end SymPlGH.CopyPartition
