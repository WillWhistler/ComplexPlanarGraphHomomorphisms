module

public import SymPlGH.Core.Checkerboard.CheckerboardSourceCrossingBlocks
public import SymPlGH.Core.MixedProbeCableUnitary

/-!
# The identity state and the anchor of a mixed source packet

The two-site counit reads a matrix against the two uniform
vectors. The separate unit laws of the two source crossings
give its diagonal read through the mixed passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

/-- The two ordinary uniform counits in host coordinates. -/
def checkerboardHostCounit : Matrix Unit (I × I) ℂ := Matrix.of fun _ _ => 1

/-- The normalized two-unit evaluation on the same chart. -/
def checkerboardCodeAnchor (J : Matrix (I × I) X ℂ) : Matrix Unit X ℂ :=
  (Fintype.card I : ℂ)⁻¹ • (checkerboardHostCounit (I := I) * J)

variable [Nonempty I]

private theorem sourceCrossing_rowSum {H : Matrix I I ℂ} (hadamard : H.IsHadamard) (k i x : I) :
    (∑ b, passageBlock (checkerboardSourceCrossing H) k i x b) = if k = i then 1 else 0 := by
  have entry := congrFun (checkerboardSourceCrossing_hostUnit hadamard k i) x
  simpa only [Matrix.mulVec_apply,dotProduct,Matrix.row,Pi.one_apply,mul_one,ite_apply,Pi.zero_apply] using entry

private theorem sourceCrossing_columnSum {H : Matrix I I ℂ} (hadamard : H.IsHadamard) (k i b : I) :
    (∑ x, passageBlock (checkerboardSourceCrossing H) k i x b) = if k = i then 1 else 0 := by
  have block (x : I) : star (passageBlock (checkerboardSourceCrossing H) k i b x) =
      passageBlock (checkerboardSourceCrossing H) k i x b :=
    congrArg (fun A : Matrix I I ℂ => A x b) (checkerboardSourceCrossing_block_hermitian H k i)
  have read := congrArg star (sourceCrossing_rowSum hadamard k i b)
  simp only [star_sum,block] at read
  by_cases same : k = i <;> simpa only [same,ite_true,ite_false,star_one,star_zero] using read

/-- The anchor is transparent under a mixed passage of any two
Hadamard source crossings. -/
theorem checkerboardHostCounit_mixedPassage {H₀ H₁ : Matrix I I ℂ}
    (h₀ : H₀.IsHadamard) (h₁ : H₁.IsHadamard) (z y : I) :
    checkerboardHostCounit (I := I) *
      passageBlock (mixedProbePassage (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁)) z y =
      if z = y then checkerboardHostCounit (I := I) else 0 := by
  ext ⟨⟩ ⟨i,j⟩
  let L := passageBlock (checkerboardSourceCrossing H₀)
  let R := passageBlock (checkerboardSourceCrossing H₁)
  let term (a b k : I) := L k y a i * R k z j b
  calc
    _ = ∑ a, ∑ b, ∑ k, term a b k := by
      change (∑ p : I × I, (1 : ℂ) *
        mixedProbePassage (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁) (p,z) (y,i,j)) = _
      simp only [Fintype.sum_prod_type,one_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        mixedProbePassage_apply (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁) y z i j a b
    _ = ∑ a, ∑ k, ∑ b, term a b k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ b, term a b k := Finset.sum_comm
    _ = ∑ k, (∑ a, L k y a i) * (∑ b, R k z j b) := by
      simp only [Finset.sum_mul,Finset.mul_sum,term]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [L,R,sourceCrossing_columnSum h₀,sourceCrossing_rowSum h₁]
      rw [Finset.sum_eq_single y]
      · by_cases same : z = y
        · subst z
          simp [checkerboardHostCounit]
        · simp [same,Ne.symm same]
      · intro k _ off
        simp [off]
      · simp

/-- Reading the ambient mixed passage on the supported chart
preserves the same diagonal anchor. -/
theorem checkerboardCodeAnchor_mixedPassage {H₀ H₁ : Matrix I I ℂ}
    (h₀ : H₀.IsHadamard) (h₁ : H₁.IsHadamard) (J : Matrix (I × I) X ℂ)
    (L : Matrix (X × I) (I × X) ℂ)
    (lift : ∀ z y, J * passageBlock L z y =
      passageBlock (mixedProbePassage (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁)) z y * J)
    (z y : I) :
    checkerboardCodeAnchor J * passageBlock L z y = if z = y then checkerboardCodeAnchor J else 0 := by
  rw [checkerboardCodeAnchor,Matrix.smul_mul,Matrix.mul_assoc,lift,← Matrix.mul_assoc,
    checkerboardHostCounit_mixedPassage h₀ h₁]
  by_cases same : z = y <;> simp [same]

end SymPlGH.CopyPartition
