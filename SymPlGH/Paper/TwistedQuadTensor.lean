module

public import SymPlGH.Paper.TwistedQuadRepresentation

/-!
# `Q_g` is not a tensor product of small or quadratic factors

Suppose the colours of `Q_g` are identified with the tuples of a product `∏ᵢ Sᵢ`, and
`Q_g = ⨂ᵢ Mᵢ` under this identification. No entry of `Q_g` vanishes; fixing every coordinate but
the `i`-th shows that `Mᵢ` is a scalar times a `±1` matrix `(-1)^(fᵢ)`, and then the exponent of
`Q_g` is `∑ᵢ fᵢ` up to a constant. If every factor has order two (where every function of two bits
has degree at most two) or is a scalar multiple of a `±1` matrix with a quadratic representation,
every sum of two rows of each `fᵢ` is affine in the coordinates of its factor, and so every sum of
two rows of `Q_g` is affine in the joint coordinates. For a monomial of degree at least four in
`g` this is excluded by the dimension count.
-/

@[expose] public section

namespace SymPlGH.Paper

open Finset Matrix TwistedQuad

/-- A complex matrix is **a scalar multiple of a `±1` matrix with a quadratic representation**:
after labelling its rows and columns by one bijection with `𝔽₂^m`, its entry at `(s, s')` is
`t (-1)^p(s, s')` for a scalar `t` and a polynomial `p` of degree at most two in the `2m`
coordinates. -/
def HasScaledQuadraticRep {S : Type} [Fintype S] (M : Matrix S S ℂ) : Prop :=
  ∃ (m : ℕ) (σ : S ≃ (Fin m → ZMod 2)) (t : ℂ) (p : (Fin m ⊕ Fin m → ZMod 2) → ZMod 2),
    IsQuadraticPoly p ∧ ∀ s s', M s s' = t * (-1) ^ (p (Sum.elim (σ s) (σ s'))).val

namespace TwistedQuad

theorem bitSign_cast_mul (a b : ZMod 2) :
    ((bitSign a : ℤ) : ℂ) * (bitSign b : ℤ) = ((bitSign (a + b) : ℤ) : ℂ) := by
  rw [bitSign_add]; push_cast; rfl

theorem bitSign_cast_mul_self (a : ZMod 2) : ((bitSign a : ℤ) : ℂ) * (bitSign a : ℤ) = 1 := by
  rw [bitSign_cast_mul, CharTwo.add_self_eq_zero, bitSign_zero]; simp

theorem bitSign_cast_injective : Function.Injective fun z : ZMod 2 => ((bitSign z : ℤ) : ℂ) :=
  Int.cast_injective.comp bitSign_injective

/-- Two pairs of signs with the same ratio `λ` have the same sum of exponents. -/
theorem add_eq_of_sign_eq_mul {u₁ u₂ v₁ v₂ : ZMod 2} {c : ℂ}
    (h₁ : ((bitSign u₁ : ℤ) : ℂ) = c * (bitSign v₁ : ℤ))
    (h₂ : ((bitSign u₂ : ℤ) : ℂ) = c * (bitSign v₂ : ℤ)) : u₁ + u₂ = v₁ + v₂ := by
  have hc : c * c = 1 := by
    have e := bitSign_cast_mul_self u₁
    rw [h₁] at e
    have e' := bitSign_cast_mul_self v₁
    linear_combination e - c * c * e'
  apply bitSign_cast_injective
  simp only
  rw [← bitSign_cast_mul, ← bitSign_cast_mul, h₁, h₂]
  linear_combination ((bitSign v₁ : ℤ) * (bitSign v₂ : ℤ) : ℂ) * hc

/-- Every function of one bit is affine. -/
theorem affine_of_one_bit (h : (Fin 1 → ZMod 2) → ZMod 2) :
    ∃ c α, ∀ v, h v = c + α ⬝ᵥ v := by
  refine ⟨h 0, fun _ => h (fun _ => 1) + h 0, fun v => ?_⟩
  have hv : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rcases zmod2_cases (v 0) with h0 | h1
  · rw [hv, h0]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, sum_singleton, mul_zero,
      add_zero]
    rfl
  · rw [hv, h1]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, sum_singleton, mul_one]
    ring_nf
    reduce_mod_char

end TwistedQuad

/-- **No tensor decomposition at degree four or more.** If some monomial of `g` has degree at least
four, `Q_g` is not a tensor product `⨂ᵢ Mᵢ`, under any identification of its colours with a
product `∏ᵢ Sᵢ`, of complex matrices each of order two or a scalar multiple of a `±1` matrix with a
quadratic representation. -/
theorem twistedQuad_not_tensor {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2}
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) :
    ¬ ∃ (n : ℕ) (S : Fin n → Type) (_ : ∀ i, Fintype (S i)) (M : ∀ i, Matrix (S i) (S i) ℂ)
      (e : Col r ≃ ∀ i, S i), (∀ i, Fintype.card (S i) = 2 ∨ HasScaledQuadraticRep (M i)) ∧
        ∀ x y, ((twistedQuad r g x y : ℤ) : ℂ) = ∏ i, M i (e x i) (e y i) := by
  classical
  rintro ⟨n, S, _, M, e, hM, hQ⟩
  have hQ' : ∀ x y, ((bitSign (entryExp g x y) : ℤ) : ℂ) = ∏ i, M i (e x i) (e y i) := hQ
  -- every factor is a scalar times a sign
  let β : ∀ i, S i := e 0
  let pt : ∀ i, S i → Col r := fun i s => e.symm (Function.update β i s)
  let f : ∀ i, S i → S i → ZMod 2 := fun i s s' => entryExp g (pt i s) (pt i s')
  let K : Fin n → ℂ := fun i => ∏ j ∈ univ.erase i, M j (β j) (β j)
  have hupd : ∀ i (s s' : S i), ∏ j, M j (Function.update β i s j) (Function.update β i s' j) =
      M i s s' * K i := by
    intro i s s'
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
  have hfac : ∀ i (s s' : S i), ((bitSign (f i s s') : ℤ) : ℂ) = M i s s' * K i := by
    intro i s s'
    rw [hQ', ← hupd]
    simp only [pt, Equiv.apply_symm_apply]
  have hK : ∀ i, K i ≠ 0 := by
    intro i hi
    have h := hfac i (β i) (β i)
    rw [hi, mul_zero] at h
    have := bitSign_cast_mul_self (f i (β i) (β i))
    rw [h, zero_mul] at this
    exact zero_ne_one this
  -- the exponent of `Q_g` is the sum of the exponents of the factors, up to a constant
  have hsplit : ∀ x y, ((bitSign (entryExp g x y) : ℤ) : ℂ) =
      (∏ i, (K i)⁻¹) * ((bitSign (∑ i, f i (e x i) (e y i)) : ℤ) : ℂ) := by
    intro x y
    rw [hQ', bitSign_sum, Int.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [hfac, mul_comm (M i _ _), ← mul_assoc, inv_mul_cancel₀ (hK i), one_mul]
  have hrow : ∀ x x' y, entryExp g x y + entryExp g x' y =
      ∑ i, (f i (e x i) (e y i) + f i (e x' i) (e y i)) := by
    intro x x' y
    rw [sum_add_distrib]
    exact add_eq_of_sign_eq_mul (hsplit x y) (hsplit x' y)
  -- every factor has affine sums of two rows in suitable coordinates
  have hloc : ∀ i, ∃ (m : ℕ) (σ : S i ≃ (Fin m → ZMod 2)), ∀ s s' : S i, ∃ c α,
      ∀ v, f i s (σ.symm v) + f i s' (σ.symm v) = c + α ⬝ᵥ v := by
    intro i
    rcases hM i with h2 | ⟨m, σ, t, p, hp, hMp⟩
    · have hc : Fintype.card (S i) = Fintype.card (Fin 1 → ZMod 2) := by simp [h2]
      refine ⟨1, Fintype.equivOfCardEq hc, fun s s' => affine_of_one_bit _⟩
    · refine ⟨m, σ, fun s s' => ?_⟩
      obtain ⟨c, α, hcα⟩ := TwistedQuad.IsQuadraticPoly.rowSum_affine hp (σ s) (σ s')
      refine ⟨c, α, fun v => ?_⟩
      rw [← hcα]
      have hsg : ∀ s₀ y₀ : S i, ((bitSign (f i s₀ y₀) : ℤ) : ℂ) =
          (K i * t) * ((bitSign (p (Sum.elim (σ s₀) (σ y₀))) : ℤ) : ℂ) := by
        intro s₀ y₀
        rw [hfac, hMp]
        simp only [bitSign]
        push_cast
        ring
      have := add_eq_of_sign_eq_mul (hsg s (σ.symm v)) (hsg s' (σ.symm v))
      rwa [Equiv.apply_symm_apply] at this
  choose m σ hσ using hloc
  -- the joint coordinates
  let ρ' : ((Σ i, Fin (m i)) → ZMod 2) ≃ Col r :=
    ((Equiv.piCurry fun _ _ => ZMod 2).trans (Equiv.piCongrRight fun i => (σ i).symm)).trans e.symm
  refine not_rowSums_affine hdeg ρ' fun x x' => ?_
  choose c α hcα using fun i => hσ i (e x i) (e x' i)
  refine ⟨∑ i, c i, fun k => α k.1 k.2, fun v => ?_⟩
  rw [hrow]
  have hy : ∀ i, e (ρ' v) i = (σ i).symm (fun k => v ⟨i, k⟩) := by
    intro i
    simp only [ρ', Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.piCongrRight_apply]
    rfl
  simp only [hy, hcα, sum_add_distrib]
  congr 1
  simp only [dotProduct, Fintype.sum_sigma]

end SymPlGH.Paper
