module

public import SymPlGH.Problem.StarIntertwiningCubes
public import SymPlGH.Problem.UniversalStarUnitary

/-!
# Second star readout and diagonal intertwiners

Expanding the two controlled Gram factors groups the off-diagonal
entries into sums of squared moduli of mixed star products.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Matrix Classical

variable {q : ℕ}
variable (H : Matrix (Fin q) (Fin q) ℂ)

/-- The double star with the two outside colours fixed. -/
def controlledDoubleStar (a b : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  fun c h => universalStar H b h c * conj (universalStar H a h c)

/-- The second power of the controlled Gram, summed over both controls. -/
def secondStarReadout : Matrix (Fin q) (Fin q) ℂ :=
  ∑ a, ∑ b, (controlledDoubleStar H a b * (controlledDoubleStar H a b)ᴴ) ^ 2

def mixedStarDiagonal (h k d : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal (fun b => universalStar H b h d * conj (universalStar H b k d))

/-- The mixed product tested by the second readout. -/
def mixedStarProduct (h k d : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  (universalStarSlice H h)ᴴ * mixedStarDiagonal H h k d * universalStarSlice H k

private def mixedStarTerm (h k d c e a : Fin q) : ℂ :=
  conj (universalStar H a h c) * universalStar H a h d *
    conj (universalStar H a k d) * universalStar H a k e

private theorem mixedStarProduct_apply (h k d c e : Fin q) :
    mixedStarProduct H h k d c e = ∑ a, mixedStarTerm H h k d c e a := by
  unfold mixedStarProduct mixedStarDiagonal
  rw [Matrix.mul_apply]
  simp only [mixedStarTerm, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    universalStarSlice, Complex.star_def, mul_assoc]

/-- Each entry of the second readout is a sum of the squared moduli
of the corresponding entries of the mixed products. -/
theorem secondStarReadout_eq_sum_norm_sq (c e : Fin q) :
    secondStarReadout H c e =
      ∑ d, ∑ h, ∑ k, (‖mixedStarProduct H h k d c e‖ : ℂ) ^ 2 := by
  let term (d h k a b : Fin q) :=
    mixedStarTerm H h k d c e a * conj (mixedStarTerm H h k d c e b)
  have power (a b : Fin q) :
      ((controlledDoubleStar H a b * (controlledDoubleStar H a b)ᴴ) ^ 2) c e =
        ∑ d, ∑ h, ∑ k, term d h k a b := by
    simp only [pow_two, Matrix.mul_apply, Matrix.conjTranspose_apply, controlledDoubleStar, Complex.star_def,
      map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun k _ => ?_))
    simp only [term, mixedStarTerm, map_mul, starRingEnd_self_apply]
    ring
  have reordered :
      (∑ a : Fin q, ∑ b : Fin q, ∑ d : Fin q, ∑ h : Fin q, ∑ k : Fin q, term d h k a b) =
        ∑ d : Fin q, ∑ h : Fin q, ∑ k : Fin q, ∑ a : Fin q, ∑ b : Fin q, term d h k a b := by
    let C := Fin q × Fin q × Fin q × Fin q × Fin q
    let move : C ≃ C :=
      ⟨fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2, t.1, t.2.1),
        fun t => (t.2.2.2.1, t.2.2.2.2, t.1, t.2.1, t.2.2.1),
        fun _ => rfl, fun _ => rfl⟩
    simpa only [C, Fintype.sum_prod_type] using
      Fintype.sum_equiv move (fun t => term t.2.2.1 t.2.2.2.1 t.2.2.2.2 t.1 t.2.1)
        (fun t => term t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) (fun _ => rfl)
  simp only [secondStarReadout, Matrix.sum_apply, power]
  rw [reordered]
  refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun k _ => ?_)))
  rw [← Complex.mul_conj', mixedStarProduct_apply, map_sum, Finset.sum_mul]
  simp only [term, Finset.mul_sum]

/-- Diagonality of the exact second readout gives the entry
intertwiners used to construct the flat cube cover. -/
theorem starIntertwining_of_diagonal_secondStarReadout (hadamard : H.IsHadamard)
    (diagonal : ∀ c e, c ≠ e → secondStarReadout H c e = 0) : StarIntertwining H := by
  intro h k d e
  let product := mixedStarProduct H h k d
  have off (a b : Fin q) (different : a ≠ b) : product a b = 0 := by
    have zero := diagonal a b different
    rw [secondStarReadout_eq_sum_norm_sq] at zero
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum] at zero
    have sumZero := Complex.ofReal_injective (zero.trans Complex.ofReal_zero.symm)
    have nonneg (d' h' k' : Fin q) : 0 ≤ ‖mixedStarProduct H h' k' d' a b‖ ^ 2 := sq_nonneg _
    have z₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun d' _ =>
      Finset.sum_nonneg (fun h' _ => Finset.sum_nonneg (fun k' _ => nonneg d' h' k')))).mp sumZero d (Finset.mem_univ _)
    have z₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun h' _ =>
      Finset.sum_nonneg (fun k' _ => nonneg d h' k'))).mp z₁ h (Finset.mem_univ _)
    have z₃ := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ => nonneg d h k')).mp z₂ k (Finset.mem_univ _)
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero z₃)
  have diag : product = Matrix.diagonal (fun a => product a a) := by
    ext a b
    by_cases eq : a = b
    · subst b
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ eq, off a b eq]
  have inter : universalStarSlice H h * product = mixedStarDiagonal H h k d * universalStarSlice H k := by
    calc
      _ = ((universalStarSlice H h) * (universalStarSlice H h)ᴴ) *
          mixedStarDiagonal H h k d * universalStarSlice H k := by
        simp only [product, mixedStarProduct, Matrix.mul_assoc]
      _ = _ := by rw [universalStarSlice_mul_conjTranspose H hadamard h, Matrix.one_mul]
  refine ⟨product e e, fun a => ?_⟩
  rw [diag] at inter
  have value := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M a e) inter
  rw [Matrix.mul_diagonal, mixedStarDiagonal, Matrix.diagonal_mul] at value
  exact value.symm.trans (mul_comm _ _)

end SymPlGH.TwoSorted
