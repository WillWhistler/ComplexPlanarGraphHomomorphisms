module

public import SymPlGH.Problem.ChargedClassWordChart

/-!
# Exact coefficients of a charged class fan

The phase of the reversed input projector cancels the product
of outgoing phases at the private shared vertex. Only its class
multiplicity remains, giving the normalization of the diagonal
inclusion into the word of class carriers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open scoped Matrix Classical

variable {C A : Type*} [Fintype C] [Fintype A] [DecidableEq A]

omit [Fintype C] in
private theorem classDecoder_gram_column (label : C → A) (weight : C → ℂ) (y x : C) :
    (classDecoder label weight * (classDecoder label weight)ᴴ) y x =
      classDecoder label weight y (label x) * star (classDecoder label weight x (label x)) := by
  rw [classDecoder_gram_apply]
  by_cases same : label y = label x <;> simp [classDecoder,same]

private theorem sum_classCoefficient_of_uniform
    (label : C → A) (width : ℕ)
    (uniform : ∀ x : C, (Finset.univ.filter fun y => label y = label x).card = width)
    (n : ℕ) (J : Matrix C A ℂ) (weight : C → ℂ) (out : Fin (n+1) → C) (input : C) :
    (∑ x : C, repeatedClassInclusion J (n+1) out (label x) *
      star (classDecoder label weight input (label x))) =
    (width : ℂ) * (repeatedClassInclusion J (n+1) * (classDecoder label weight)ᴴ) out input := by
  let L := repeatedClassInclusion J (n+1)
  let v := L out (label input) * star (weight input)
  have read : (L * (classDecoder label weight)ᴴ) out input = v := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (label input)]
    · simp only [v,Matrix.conjTranspose_apply,classDecoder,ite_true]
    · intro a _ other
      simp [Matrix.conjTranspose_apply,classDecoder,Ne.symm other]
    · simp
  rw [read]
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun y : C => label y = label input), v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases same : label x = label input
      · simp [same,v,L,classDecoder]
      · simp [same,Ne.symm same,classDecoder]
    _ = _ := by rw [Finset.sum_const,uniform,nsmul_eq_mul]

/-- The exact centred fan on projectors reads a nonzero scalar
multiple of the isometric inclusion of the occupied class in the
positive word, provided the phase norm and width normalization
hold. The input power is the full output length. -/
theorem chargedClassFan_read
    (label : C → A) (phase : C → ℂ) (width : ℕ)
    (uniform : ∀ x : C, (Finset.univ.filter fun y => label y = label x).card = width)
    (d : ℂ) (real : star d = d) (normalized : d^2 * (width : ℂ) = 1)
    (unit : ∀ x, phase x * star (phase x) = 1)
    (n : ℕ) (out : Fin (n+1) → C) (input : C) :
    let J := classDecoder label (fun x => d * phase x)
    let K := classDecoder label (fun x => d * phase x^(n+1))
    (∑ x : C, star ((K*Kᴴ) input x) * ∏ i, (J*Jᴴ) (out i) x) =
      d^n * (repeatedClassInclusion J (n+1) * Kᴴ) out input := by
  dsimp only
  let J := classDecoder label (fun x => d * phase x)
  let K := classDecoder label (fun x => d * phase x^(n+1))
  let L := repeatedClassInclusion J (n+1)
  have localPhase (x : C) : K x (label x) * (star (J x (label x)))^(n+1) = d^(n+2) := by
    simp only [K,J,classDecoder,ite_true,star_mul,real]
    calc
      _ = d^(n+2) * (phase x * star (phase x))^(n+1) := by
        rw [mul_pow,mul_pow,pow_succ d (n+1)]
        ring
      _ = _ := by rw [unit,one_pow,mul_one]
  have term (x : C) : star ((K*Kᴴ) input x) * (∏ i, (J*Jᴴ) (out i) x) =
      d^(n+2) * (L out (label x) * star (K input (label x))) := by
    simp only [J,K,classDecoder_gram_column,star_mul,star_star,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    change (K x (label x) * star (K input (label x))) *
      (L out (label x) * (star (J x (label x)))^(n+1)) = _
    calc
      _ = (K x (label x) * (star (J x (label x)))^(n+1)) *
          (L out (label x) * star (K input (label x))) := by ac_rfl
      _ = _ := by rw [localPhase]
  change (∑ x : C, star ((K*Kᴴ) input x) * ∏ i, (J*Jᴴ) (out i) x) = d^n * (L*Kᴴ) out input
  simp_rw [term]
  rw [← Finset.mul_sum,sum_classCoefficient_of_uniform label width uniform n J _ out input,
    ← mul_assoc,pow_add,mul_assoc (d^n),normalized,mul_one]

end SymPlGH.Envelope
