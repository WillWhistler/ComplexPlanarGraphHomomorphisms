module

public import SymPlGH.Core.Native.NativeFilledReaderAnchors
public import SymPlGH.Core.MixedProbeCableUnitary
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# Fill a source cube with a transparent state
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {I O X : Type} [Fintype I] [Fintype O] [Fintype X]
  [DecidableEq I] [DecidableEq O] [DecidableEq X]
  (left : Matrix (X × I) (I × X) ℂ) (right : Matrix (X × O) (O × X) ℂ)
  (s : Matrix (I × O) (O × I) ℂ) (ψ : X → ℂ)

/-- The reader is the original filled response in ordinary
matrix row-column order. -/
def filledReaderMap : Matrix (O × O) X ℂ := Matrix.of fun p u => filledReaderKraus right ψ u p.1 p.2

/-- The genuine bend exchanges the two physical shore indices
and transposes the carrier coefficient without conjugating it. -/
def filledReaderPassageMate : Matrix (X × I) (I × X) ℂ :=
  fun p q => left (q.2,q.1) (p.2,p.1)

omit [DecidableEq O] in
/-- Filling the old cube deletes its transparent crossing
and leaves the same old response on the opposite shore. -/
theorem filledSourceCube_coefficients
    (cube : MatrixPassNatural (successiveCablePassage right left) (successiveCablePassage left right) s)
    (transparent : ∀ z x, passageBlock left z x *ᵥ ψ = if z = x then ψ else 0)
    (z x : I) (w y : O) (u : X) :
    (∑ p : I × O, (passageBlock left z p.1 *ᵥ (passageBlock right w p.2 *ᵥ ψ)) u * s p (y,x)) =
      ∑ v : O, s (z,w) (v,x) * (passageBlock right v y *ᵥ ψ) u := by
  have equation := (matrixPassNatural_iff_block _ _ _).1 cube (z,w) (y,x)
  have row := congrFun (congrArg (· *ᵥ ψ) equation) u
  have outBlock (p : I × O) : passageBlock (successiveCablePassage left right) (z,w) p =
      passageBlock left z p.1 * passageBlock right w p.2 := rfl
  have inBlock (p : O × I) : passageBlock (successiveCablePassage right left) p (y,x) =
      passageBlock right p.1 y * passageBlock left p.2 x := rfl
  simp only [outBlock,inBlock,Matrix.sum_mulVec,Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at row
  change (∑ p : I × O, s p (y,x) * (passageBlock left z p.1 *ᵥ (passageBlock right w p.2 *ᵥ ψ)) u) =
    ∑ p : O × I, s (z,w) p * (passageBlock right p.1 y *ᵥ (passageBlock left p.2 x *ᵥ ψ)) u at row
  simp only [Fintype.sum_prod_type] at row
  have delete (v : O) (j : I) : s (z,w) (v,j) * (passageBlock right v y *ᵥ (passageBlock left j x *ᵥ ψ)) u =
      if j = x then s (z,w) (v,x) * (passageBlock right v y *ᵥ ψ) u else 0 := by
    rw [transparent]
    by_cases same : j = x
    · subst j
      simp only [ite_true]
    · rw [ite_eq_right same,ite_eq_right same,Matrix.mulVec_zero,Pi.zero_apply,mul_zero]
  simp only [delete,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at row
  simpa only [Fintype.sum_prod_type,mul_comm] using row

/-- On the two original matrix rails, the transparent state's
reader intertwines the old genuine mate and the cable of the
same named crossing. The inverse source blocks are Hermitian. -/
theorem filledReader_natural_of_transparentSourceCube
    (cube : MatrixPassNatural (successiveCablePassage right left) (successiveCablePassage left right) s)
    (transparent : ∀ z x, passageBlock left z x *ᵥ ψ = if z = x then ψ else 0)
    (inverse : s * sᴴ = 1) (hermitian : ∀ a b, (passageBlock sᴴ a b).IsHermitian) :
    let F := filledReaderMap right ψ
    let Id := (1 : Matrix I I ℂ)
    mixedProbePassage sᴴ sᴴ * (Id ⊗ₖ F) = (F ⊗ₖ Id) * filledReaderPassageMate left := by
  intro F Id
  rw [matrixCarrierNaturality_iff_block]
  intro f z
  ext ⟨w,c⟩ u
  let A (p : I × O) := (passageBlock left z p.1 *ᵥ (passageBlock right w p.2 *ᵥ ψ)) u
  let B (p : O × I) := ∑ v : O, s (z,w) (v,p.2) * (passageBlock right v p.1 *ᵥ ψ) u
  have filled : A ᵥ* s = B := by
    funext ⟨y,x⟩
    exact filledSourceCube_coefficients left right s ψ cube transparent z x w y u
  have reversed : B ᵥ* sᴴ = A := by
    rw [← filled,Matrix.vecMul_vecMul,inverse,Matrix.vecMul_one]
  have cable (v y : O) : passageBlock (mixedProbePassage sᴴ sᴴ) f z (w,c) (v,y) =
      ∑ x : I, star (s (f,c) (y,x)) * s (z,w) (v,x) := by
    change mixedProbePassage sᴴ sᴴ ((w,c),f) (z,(v,y)) = _
    rw [mixedProbePassage_apply]
    apply Finset.sum_congr rfl
    intro x _
    have self := congrArg (fun M : Matrix O O ℂ => M v w) (hermitian x z).eq
    simp only [Matrix.conjTranspose_apply,passageBlock,star_star] at self
    change star (s (z,v) (w,x)) * star (s (f,c) (y,x)) = _
    rw [self,star_star,mul_comm]
  calc
    _ = (B ᵥ* sᴴ) (f,c) := by
      simp only [Matrix.mul_apply,Fintype.sum_prod_type,cable,F,filledReaderMap,Matrix.of_apply,filledReaderKraus,
        Matrix.vecMul,dotProduct,Matrix.conjTranspose_apply,B,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = A (f,c) := congrFun reversed (f,c)
    _ = _ := by
      simp only [A,Matrix.mulVec,dotProduct,Matrix.mul_apply,F,filledReaderMap,Matrix.of_apply,
        filledReaderKraus,passageBlock,filledReaderPassageMate,mul_comm]

end SymPlGH.CopyPartition
