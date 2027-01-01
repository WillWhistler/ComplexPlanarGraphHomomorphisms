module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderConjugationSquare
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages

/-!
# Concatenating checkerboard source paths

Move the source crossing through the first carrier and then
through the second. The same intermediate source occurs in
both equations, on the common ordered probe word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {U X Y : Type*} [Fintype U]

private theorem successiveCarrierPassage_sourceBlocks
    (S T V : Matrix U U ℂ)
    (A A' : Matrix (X × U) (U × X) ℂ) (B B' : Matrix (Y × U) (U × Y) ℂ)
    (first : ∀ u v, (∑ p, S p v • passageBlock A u p) =
      ∑ p, T u p • passageBlock A' p v)
    (second : ∀ u v, (∑ p, T p v • passageBlock B u p) =
      ∑ p, V u p • passageBlock B' p v)
    (u v : U) :
    (∑ p, S p v • passageBlock (successiveCarrierPassage A B) u p) =
      ∑ p, V u p • passageBlock (successiveCarrierPassage A' B') p v := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  let a (r s : U) := A (x,r) (s,x')
  let a' (r s : U) := A' (x,r) (s,x')
  let b (r s : U) := B (y,r) (s,y')
  let b' (r s : U) := B' (y,r) (s,y')
  have firstRead (r : U) : (∑ s, S s v * a r s) = ∑ s, T r s * a' s v := by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock] using
      congrFun (congrFun (first r v) x) x'
  have secondRead (s : U) : (∑ r, T r s * b u r) = ∑ r, V u r * b' r s := by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock] using
      congrFun (congrFun (second u s) y) y'
  calc
    _ = ∑ s, ∑ r, S s v * (a r s * b u r) := by
      simp only [passageBlock_successiveCarrierPassage, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, Matrix.kronecker_apply, passageBlock, a, b]
    _ = ∑ r, (∑ s, S s v * a r s) * b u r := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ r, (∑ s, T r s * a' s v) * b u r := by simp only [firstRead]
    _ = ∑ s, a' s v * (∑ r, T r s * b u r) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, a' s v * (∑ r, V u r * b' r s) := by simp only [secondRead]
    _ = _ := by
      simp only [passageBlock_successiveCarrierPassage, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, Matrix.kronecker_apply, passageBlock]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {C : Type*} [Fintype C] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Two packets with matching intermediate sources have the
source cube on their ordered product. -/
theorem checkerboardSourceCube_successive
    (S T V : Matrix (C × C) (C × C) ℂ)
    (L R : Matrix (X × C) (C × X) ℂ)
    (L' R' : Matrix (Y × C) (C × Y) ℂ)
    (left : successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage R L)
    (right : successiveCablePassage L' R' * (T ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ V) * successiveCablePassage R' L') :
    successiveCablePassage (successiveCarrierPassage L L') (successiveCarrierPassage R R') *
      (S ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ V) *
        successiveCablePassage (successiveCarrierPassage R R') (successiveCarrierPassage L L') := by
  have transport := successiveCarrierPassage_sourceBlocks S T V
    (successiveCablePassage L R) (successiveCablePassage R L)
    (successiveCablePassage L' R') (successiveCablePassage R' L')
    (fun u v => (checkerboardSourceCube_iff_blocks L R S T).mp left u.1 u.2 v.1 v.2)
    (fun u v => (checkerboardSourceCube_iff_blocks L' R' T V).mp right u.1 u.2 v.1 v.2)
  rw [successiveCarrierPassage_successiveCablePassage L R L' R',
    successiveCarrierPassage_successiveCablePassage R L R' L'] at transport
  exact (checkerboardSourceCube_iff_blocks _ _ S V).mpr fun b z y x => transport (b,z) (y,x)

variable {I M N : Type} [Fintype I] [DecidableEq I]
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]

/-- Passing the same shore through an ordered pair of packets
retains the projection laws on the joint carrier. -/
theorem CheckerboardBlockProjections.successiveCarrier
    {A : Matrix (M × I) (I × M) ℂ} {B : Matrix (N × I) (I × N) ℂ}
    (left : CheckerboardBlockProjections A) (right : CheckerboardBlockProjections B) :
    CheckerboardBlockProjections (successiveCarrierPassage A B) := by
  have unitary := successiveCarrierPassage_unitary A B
    left.unitary.1 left.unitary.2 right.unitary.1 right.unitary.2
  refine checkerboardBlockProjections_of_unitary_blocks _ unitary.1 unitary.2 ?_ ?_
  · intro j i
    rw [passageBlock_successiveCarrierPassage]
    change (∑ k, passageBlock A k i ⊗ₖ passageBlock B j k)ᴴ =
      ∑ k, passageBlock A k i ⊗ₖ passageBlock B j k
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker,
      (left.hermitian _ _).eq, (right.hermitian _ _).eq]
  · intro j i
    show passageBlock (successiveCarrierPassage A B) j i * passageBlock (successiveCarrierPassage A B) j i =
      passageBlock (successiveCarrierPassage A B) j i
    simp only [passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum,
      ← Matrix.mul_kronecker_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · rw [(left.idempotent k i).eq, (right.idempotent j k).eq]
    · intro m _ different
      rw [left.columnProduct, ite_eq_right different, Matrix.zero_kronecker]
    · simp

end SymPlGH.CopyPartition
