module

public import SymPlGH.Problem.Balanced.BalancedMaskedCorrelations

/-!
# The class Gram of the balanced cube

The two free balanced contractions cancel a unit column on
their shared row. The sums of the range Grams are therefore
one common symmetric array of squared correlations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem sum_adjointHadamard_inner (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (u v : I → ℂ) :
    (∑ j, star ((Hᴴ *ᵥ u) j) * (Hᴴ *ᵥ v) j) =
      (Fintype.card I : ℂ) * ∑ x, star (u x) * v x := by
  change star (Hᴴ *ᵥ u) ⬝ᵥ Hᴴ *ᵥ v = _
  rw [star_mulVec,Matrix.conjTranspose_conjTranspose,dotProduct_mulVec,vecMul_vecMul,
    hadamard.mul_conjTranspose,Matrix.vecMul_smul,Matrix.vecMul_one,smul_dotProduct,smul_eq_mul]
  rfl

private def normalizedAdjointRead (H : Matrix I I ℂ) (f : I → ℂ) (b : I) : ℂ :=
  (Fintype.card I : ℂ)⁻¹ * (Hᴴ *ᵥ f) b

private theorem normalizedAdjointRead_pair (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (live : (Fintype.card I : ℂ) ≠ 0) (u v phase : I → ℂ)
    (unit : ∀ x, phase x * star (phase x) = 1) :
    (∑ b, star (normalizedAdjointRead H (fun x => u x * phase x) b) *
          normalizedAdjointRead H (fun x => v x * phase x) b) =
      (Fintype.card I : ℂ)⁻¹ * ∑ x, star (u x) * v x := by
  let q : ℂ := Fintype.card I
  let U := Hᴴ *ᵥ (fun x => u x * phase x)
  let V := Hᴴ *ᵥ (fun x => v x * phase x)
  have pair (b : I) : star (normalizedAdjointRead H (fun x => u x * phase x) b) *
        normalizedAdjointRead H (fun x => v x * phase x) b =
      (q⁻¹ * q⁻¹) * (star (U b) * V b) := by
    simp only [normalizedAdjointRead,star_mul,star_inv₀,star_natCast]
    change star (U b) * q⁻¹ * (q⁻¹ * V b) = _
    ring
  simp only [pair,← Finset.mul_sum]
  dsimp only [U,V]
  rw [sum_adjointHadamard_inner H hadamard]
  have eliminate (x : I) : star (u x * phase x) * (v x * phase x) = star (u x) * v x := by
    rw [star_mul]
    calc
      _ = (star (u x) * v x) * (phase x * star (phase x)) := by ring
      _ = _ := by rw [unit,mul_one]
  simp only [eliminate]
  change q⁻¹ * q⁻¹ * (q * _) = q⁻¹ * _
  calc
    _ = q⁻¹ * (q⁻¹ * q) * ∑ x, star (u x) * v x := by ring
    _ = _ := by rw [inv_mul_cancel₀ live,mul_one]

omit [DecidableEq I] in
private theorem balancedCorrelation_eq_adjointRead (H : Matrix I I ℂ) (a s k b : I) :
    balancedCorrelation H a s k b =
      normalizedAdjointRead H (fun x => (H x a * H x s) * star (H x k)) b := by
  simp only [balancedCorrelation,normalizedAdjointRead,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply]
  refine congrArg ((Fintype.card I : ℂ)⁻¹ * ·) ?_
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Summing the rightmost balanced column cancels the common
third column by Hadamard orthogonality. -/
theorem sum_lastBalancedCorrelation_pair (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (i s j t k : I) :
    (∑ b, star (balancedCorrelation H i s k b) * balancedCorrelation H j t k b) =
      balancedCorrelation H j t i s := by
  have live : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have unit (x : I) : star (H x k) * star (star (H x k)) = 1 := by
    rw [star_star,mul_comm,Unitary.mul_star_self_of_mem (hadamard.apply_mem x k)]
  simp_rw [balancedCorrelation_eq_adjointRead H i s k,balancedCorrelation_eq_adjointRead H j t k]
  rw [normalizedAdjointRead_pair H hadamard live _ _ _ unit]
  unfold balancedCorrelation
  refine congrArg ((Fintype.card I : ℂ)⁻¹ * ·) ?_
  apply Finset.sum_congr rfl
  intro x _
  simp only [star_mul]
  ring

private theorem sum_sharedFirstBalancedCorrelation_pair (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (k s i t j : I) :
    (∑ b, balancedCorrelation H k s i b * star (balancedCorrelation H k t j b)) =
      balancedCorrelation H s j i t := by
  have live : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  let u (x : I) := H x t * star (H x j)
  let v (x : I) := H x s * star (H x i)
  have read (d e b : I) : balancedCorrelation H k d e b =
      normalizedAdjointRead H (fun x => (H x d * star (H x e)) * H x k) b := by
    rw [balancedCorrelation_eq_adjointRead]
    congr 1
    funext x
    ring
  simp_rw [read s i,read t j,mul_comm
    (normalizedAdjointRead H (fun x => H x s * star (H x i) * H x k) _)]
  change (∑ b, star (normalizedAdjointRead H (fun x => u x * H x k) b) *
    normalizedAdjointRead H (fun x => v x * H x k) b) = _
  rw [normalizedAdjointRead_pair H hadamard live u v (fun x => H x k)
    (fun x => Unitary.mul_star_self_of_mem (hadamard.apply_mem x k))]
  unfold balancedCorrelation
  refine congrArg ((Fintype.card I : ℂ)⁻¹ * ·) ?_
  apply Finset.sum_congr rfl
  intro x _
  simp only [u,v,star_mul,star_star]
  ring

/-- The other negative slot has the adjoint contraction, using
the symmetry of the two negative slots. -/
theorem sum_thirdBalancedCorrelation_pair (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (i s j t a : I) :
    (∑ k, balancedCorrelation H i s k a * star (balancedCorrelation H j t k a)) =
      balancedCorrelation H i s j t := by
  simpa only [← balancedCorrelation_swapNegative H i s,← balancedCorrelation_swapNegative H j t,
    mul_comm] using sum_lastBalancedCorrelation_pair H hadamard j t i s a

/-- The class Gram at the literal mask scale. -/
def balancedClassCorrelation (H : Matrix I I ℂ) (S : Finset I) : Matrix I I ℂ :=
  Matrix.of fun i j => ∑ s : S, ∑ t : S,
    balancedCorrelation H i s.val j t.val * star (balancedCorrelation H i s.val j t.val)

private theorem sum_four_exchange {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  let e : A × B × C × D ≃ C × D × B × A :=
    { toFun := fun (a,b,c,d) => (c,d,b,a)
      invFun := fun (c,d,b,a) => (a,b,c,d)
      left_inv _ := rfl
      right_inv _ := rfl }
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
    (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p => f p.2.2.2 p.2.2.1 p.1 p.2.1)
    (fun _ => rfl)

/-- For each reference column, adding the range Grams over all
second reference columns gives the same class Gram. -/
theorem sum_maskedCorrelation_rangeGram (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (a : I) : (∑ b, maskedCorrelation H S a b * (maskedCorrelation H S a b)ᴴ) =
      balancedClassCorrelation H S := by
  ext i j
  let f (s t : S) (k : I) := balancedCorrelation H i s.val k a * star (balancedCorrelation H j t.val k a)
  let g (s t : S) (k b : I) := star (balancedCorrelation H i s.val k b) * balancedCorrelation H j t.val k b
  calc
    _ = ∑ b : I, ∑ k : I, ∑ s : S, ∑ t : S, f s t k * g s t k b := by
      simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,maskedCorrelation,Matrix.of_apply,
        star_sum,star_mul,star_star]
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))))
      simp only [f,g]
      ring
    _ = ∑ s : S, ∑ t : S, ∑ k : I, ∑ b : I, f s t k * g s t k b := sum_four_exchange _
    _ = ∑ s : S, ∑ t : S, ∑ k : I, f s t k * balancedCorrelation H j t.val i s.val := by
      simp only [← Finset.mul_sum,g,sum_lastBalancedCorrelation_pair H hadamard]
    _ = _ := by
      simp only [← Finset.sum_mul,f,sum_thirdBalancedCorrelation_pair H hadamard]
      simp only [balancedClassCorrelation,Matrix.of_apply,balancedCorrelation_conjugate]

/-- The source Grams of the same family sum to the identical
class correlation, with the roles of the two masked indices
interchanged. -/
theorem sum_maskedCorrelation_sourceGram (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (a : I) : (∑ b, (maskedCorrelation H S a b)ᴴ * maskedCorrelation H S a b) =
      balancedClassCorrelation H S := by
  ext i j
  let f (s t : S) (k : I) := star (balancedCorrelation H k s.val i a) * balancedCorrelation H k t.val j a
  let g (s t : S) (k b : I) := balancedCorrelation H k s.val i b * star (balancedCorrelation H k t.val j b)
  have inner (s t : S) : (∑ k, f s t k) = balancedCorrelation H i t.val j s.val := by
    simp only [f,balancedCorrelation_conjugate]
    calc
      _ = ∑ k, balancedCorrelation H a i s.val k * star (balancedCorrelation H a j t.val k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [balancedCorrelation_conjugate,balancedCorrelation_swapPositive H i a k s.val,
          balancedCorrelation_swapNegative H a i k s.val]
        congr 1
        exact (balancedCorrelation_swapPositive H k t.val j a).trans
          (balancedCorrelation_swapNegative H t.val k j a)
      _ = _ := by rw [sum_sharedFirstBalancedCorrelation_pair H hadamard,
        balancedCorrelation_swapNegative H i t.val s.val j]
  calc
    _ = ∑ b : I, ∑ k : I, ∑ s : S, ∑ t : S, f s t k * g s t k b := by
      simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,maskedCorrelation,Matrix.of_apply,
        star_sum,star_mul,star_star]
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))))
      simp only [f,g]
      ring
    _ = ∑ s : S, ∑ t : S, ∑ k : I, ∑ b : I, f s t k * g s t k b := sum_four_exchange _
    _ = ∑ s : S, ∑ t : S, ∑ k : I, f s t k * balancedCorrelation H s.val j i t.val := by
      simp only [← Finset.mul_sum,g,sum_sharedFirstBalancedCorrelation_pair H hadamard]
    _ = _ := by
      simp only [← Finset.sum_mul,inner,balancedClassCorrelation,Matrix.of_apply,
        balancedCorrelation_conjugate]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      rw [balancedCorrelation_swapPositive H s.val j i t.val]

end SymPlGH.TwoSorted
