module

public import SymPlGH.Core.Native.NativeOccupiedEvaluationMate
public import SymPlGH.Core.MixedProbeCableUnitary
public import SymPlGH.Core.ProbeHalfBraidRangeChart

/-!
# Trace mates across the same original opposite source

Turning the matrix strand interchanges the two source rails.
At equal source units the turned cable is therefore the same
fixed cable on the selected inverse chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open CopyPartition
open scoped Matrix

variable {C H A M : Type} [Fintype C] [Fintype H] [Fintype A] [Fintype M]

omit [Fintype C] in
private theorem mixedBlock_turns (T : Matrix (C × H) (H × C) ℂ)
    (herm : ∀ j i, (passageBlock T j i).IsHermitian) (y x : H) :
    (passageBlock (mixedProbePassage T T) x y).map (starRingEnd ℂ) =
      (passageBlock (mixedProbePassage T T) y x).submatrix Prod.swap Prod.swap := by
  ext ⟨u,v⟩ ⟨a,b⟩
  change star (mixedProbePassage T T ((u,v),x) (y,(a,b))) =
    mixedProbePassage T T ((v,u),y) (x,(b,a))
  rw [mixedProbePassage_apply,mixedProbePassage_apply,star_sum]
  apply Finset.sum_congr rfl
  intro k _
  have turn (i : H) (s t : C) : star (passageBlock T k i s t) = passageBlock T k i t s :=
    congrArg (fun D : Matrix C C ℂ => D t s) (herm k i).eq
  rw [star_mul,turn,turn,mul_comm]

omit [Fintype A] [Fintype M] in
private theorem product_turns (J : Matrix (C × C) A ℂ) (K : Matrix (C × C) M ℂ)
    (B : Matrix (C × C) (C × C) ℂ) :
    K.transpose * B.submatrix Prod.swap Prod.swap * J.submatrix Prod.swap id =
      (K.submatrix Prod.swap id).transpose * B * J := by
  let e := Equiv.prodComm C C
  let U := (K.submatrix e id).transpose
  have turn : U.submatrix id e = K.transpose := by
    ext p ⟨i,j⟩
    rfl
  change K.transpose * B.submatrix e e * J.submatrix e id = U * B * J
  rw [← turn,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

/-- The restriction on the inverse chart of an equal-source cable
gives its actual returned mate on the original chart. -/
theorem oppositePassage_traceMate [DecidableEq A] [DecidableEq M]
    (J : Matrix (C × C) A ℂ) (K : Matrix (C × C) M ℂ) (S : Matrix M A ℂ)
    (T : Matrix (C × H) (H × C) ℂ)
    (herm : ∀ j i, (passageBlock T j i).IsHermitian)
    (left : K.map (starRingEnd ℂ) * S = J.submatrix Prod.swap id)
    (right : J.map (starRingEnd ℂ) * S.transpose = K.submatrix Prod.swap id)
    (m : M) (a : A) :
    let B := mixedProbePassage T T
    (∑ n : M, S n a • passageBlock (restrictProbePassage K B)ᴴ n m) =
      ∑ b : A, S m b • returningBlock (restrictProbePassage J B) b a := by
  intro B
  ext y x
  let U := passageBlock B x y
  let V := passageBlock B y x
  let G := starRingEnd ℂ
  have forward : (Kᴴ * U * K).map G * S = K.transpose * (V.submatrix Prod.swap Prod.swap) *
      J.submatrix Prod.swap id := by
    have trans : Kᴴ.map G = K.transpose := by
      ext p q
      simp only [Matrix.map_apply,Matrix.conjTranspose_apply,G,starRingEnd_apply,star_star,
        Matrix.transpose_apply]
    rw [Matrix.map_mul,Matrix.map_mul,trans,Matrix.mul_assoc (K.transpose * U.map G),
      left,mixedBlock_turns T herm y x]
  have backwards : S * (Jᴴ * V * J) = (K.submatrix Prod.swap id).transpose * V * J := by
    have trans := congrArg Matrix.transpose right
    rw [Matrix.transpose_mul,Matrix.transpose_transpose] at trans
    change S * Jᴴ = _ at trans
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc S,trans]
  have readForward :
      (∑ n : M, S n a • passageBlock (restrictProbePassage K B)ᴴ n m) y x =
        ((Kᴴ * U * K).map G * S) m a := by
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,passageBlock,
      Matrix.conjTranspose_apply,restrictProbePassage,Matrix.of_apply,Matrix.mul_apply,
      Matrix.map_apply,G,starRingEnd_apply,U]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have readBackward :
      (∑ b : A, S m b • returningBlock (restrictProbePassage J B) b a) y x =
        (S * (Jᴴ * V * J)) m a := by
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,returningBlock,
      restrictProbePassage,Matrix.of_apply,Matrix.mul_apply,V]
  rw [readForward,readBackward,forward,backwards,product_turns J K V]

end SymPlGH.NativeOwner
