module

public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder

/-!
# The calibrated overlap of the powered source cube

One orthogonality contraction comes from the columns at the
first source. The second comes from the rows at the second
source. The intermediate power is the entrywise quotient of
the two original sources.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C : Type*} [Fintype C]

local notation "n" => (Fintype.card C : ℂ)

/-- Close the two powered Hadamard contractions in their original
source order. -/
theorem powered_source_cube_contraction
    (A B D : Matrix C C ℂ)
    (aHadamard : A.IsHadamard) (bHadamard : B.IsHadamard)
    (quotient : ∀ i j, A i j = D i j * B i j)
    (unit : ∀ i j, star (D i j) * D i j = 1) (k l : C) :
    (∑ z, ∑ w, ∑ j, ∑ i, star (A z w) * A z j * star (B k j) *
      star (D i j) * A i w * star (B i l)) = n^2 * star (B k l) := by
  let term (z : C) (p : C × (C × C)) :=
    (star (A z p.1) * A z p.2.1) *
      (star (B k p.2.1) * star (D p.2.2 p.2.1) * A p.2.2 p.1 * star (B p.2.2 l))
  let rest (w j i : C) := star (B k j) * star (D i j) * A i w * star (B i l)
  have closePower (w i : C) : rest w w i = star (B k w) * B i w * star (B i l) := by
    dsimp only [rest]
    rw [quotient i w]
    calc
      _ = (star (D i w) * D i w) * (star (B k w) * B i w * star (B i l)) := by ring
      _ = _ := by rw [unit, one_mul]
  calc
    _ = ∑ z : C, ∑ p : C × (C × C), term z p := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [term]
      ring
    _ = ∑ p : C × (C × C), ∑ z : C, term z p := Finset.sum_comm
    _ = ∑ w, ∑ j, ∑ i, (Aᴴ * A) w j * rest w j i := by
      simp only [Fintype.sum_prod_type, term, rest, ← Finset.sum_mul, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    _ = ∑ w, ∑ i, n * rest w w i := by
      rw [aHadamard.conjTranspose_mul]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_eq_single w]
      · simp only [ite_true]
      · intro j _ off
        simp [Ne.symm off]
      · simp
    _ = n * ∑ w, ∑ i, star (B k w) * B i w * star (B i l) := by
      simp only [Finset.mul_sum, closePower]
    _ = n * ∑ i, (B * Bᴴ) i k * star (B i l) := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      rw [Matrix.conjTranspose_apply, mul_comm (B i w)]
    _ = _ := by
      rw [bHadamard.mul_conjTranspose]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pow_two, mul_assoc]

/-- The unnormalized overlap between the two verification frames of
the powered carrier. Its outer factors are the original row and
column coordinates at the chosen test positions. -/
def poweredSourceCubeOverlap (A B D : Matrix C C ℂ) (f c z k w l : C) : ℂ :=
  (star (A z c) * B k c) *
    (∑ j, ∑ i, star (D i j) * A z j * star (B k j) * A i w * star (B i l)) *
    star (A f w * star (B f l))

/-- The literal source crossing calibrates the overlap of the two
power frames. The two remaining normalizations are the square of
the original strand size and the tested entry of the power. -/
theorem poweredSourceCubeOverlap_calibrated
    (A B D : Matrix C C ℂ)
    (aHadamard : A.IsHadamard) (bHadamard : B.IsHadamard)
    (quotient : ∀ i j, A i j = D i j * B i j)
    (unit : ∀ i j, star (D i j) * D i j = 1) (f c k l : C) :
    (∑ z, ∑ w, checkerboardSourceCrossing A (f,c) (w,z) * poweredSourceCubeOverlap A B D f c z k w l) =
      n^2 * star (D f c) * checkerboardSourceCrossing B (f,c) (l,k) := by
  let scale := n⁻¹ * star (A f c) * B k c * B f l
  have factor (z w : C) :
      checkerboardSourceCrossing A (f,c) (w,z) * poweredSourceCubeOverlap A B D f c z k w l =
        scale * ∑ j, ∑ i, star (A z w) * A z j * star (B k j) *
          star (D i j) * A i w * star (B i l) := by
    simp only [checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply,
      star_mul, star_star, poweredSourceCubeOverlap, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    have az : star (A z c) * A z c = 1 := (Unitary.mem_iff.mp (aHadamard.apply_mem z c)).1
    have af : star (A f w) * A f w = 1 := (Unitary.mem_iff.mp (aHadamard.apply_mem f w)).1
    calc
      _ = (star (A z c) * A z c) * (star (A f w) * A f w) *
          (scale * (star (A z w) * A z j * star (B k j) * star (D i j) * A i w * star (B i l))) := by
        dsimp only [scale]
        ring
      _ = _ := by rw [az, af, one_mul, one_mul]
  simp only [factor, ← Finset.mul_sum, powered_source_cube_contraction A B D aHadamard bHadamard quotient unit]
  simp only [scale, checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply, star_mul, star_star,
    quotient f c]
  ring

end SymPlGH.CopyPartition
