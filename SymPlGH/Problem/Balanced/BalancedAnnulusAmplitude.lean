module

public import SymPlGH.Problem.Balanced.BalancedMaskedCorrelations
public import SymPlGH.Core.MaskedHadamardAnnulus

/-!
# Read the adjoint annulus on the alternating star

Reindex the cyclic sector factors to sum the four row colours
independently. Each local sum is a single balanced correlation
with the sign of its radial leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I]

private def localColumn (H : Matrix I I ℂ) (i : Fin 4) (s h k x : I) : ℂ :=
  (H x s * star (H x h)) * alternatingEntry i (H x k)

def localAmplitude (H : Matrix I I ℂ) (i : Fin 4) (s h k a : I) : ℂ :=
  if Even i.val then star (balancedCorrelation H s k h a) else balancedCorrelation H h k s a

omit [Fintype I] in
private theorem annulusColumn_eq_localProduct (H : Matrix I I ℂ) (S : Finset I)
    (a s : Fin 4 → I) (k : Fin 4 → S) :
    maskedAnnulusColumns H S a (s,k) = ∏ i, localColumn H i (s i) (s (i-1)) (k i).val (a i) := by
  have shift : (∏ i : Fin 4, star (H (a (i+1)) (s i))) =
      ∏ i : Fin 4, star (H (a i) (s (i-1))) := by
    apply Fintype.prod_equiv (Equiv.addRight (1 : Fin 4))
    intro i
    change star (H (a (i+1)) (s i)) = star (H (a (i+1)) (s ((i+1)-1)))
    simp
  simp only [maskedAnnulusColumns,localColumn,annulusSector,annulusRadial,Finset.prod_mul_distrib,shift]

private theorem localAmplitude_sum (H : Matrix I I ℂ) (i : Fin 4) (s h k a : I) :
    (∑ x, star (localColumn H i s h k x) * alternatingEntry i (H x a)) =
      (Fintype.card I : ℂ) * localAmplitude H i s h k a := by
  have live : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨s⟩).ne'
  by_cases parity : Even i.val
  · simp only [localColumn,localAmplitude,alternatingEntry,parity,ite_true,balancedCorrelation,
      star_mul,star_inv₀,star_natCast,star_sum,star_star]
    rw [mul_comm (∑ x, _),← mul_assoc,mul_inv_cancel₀ live,one_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  · simp only [localColumn,localAmplitude,alternatingEntry,parity,ite_false,balancedCorrelation,
      star_mul,star_star,← mul_assoc,mul_inv_cancel₀ live,one_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring

/-- At each fixed set of sector and mask colours the adjoint
star read is a sum of products of four normalized correlations. -/
theorem annulusAdjointStar_apply (H : Matrix I I ℂ) (S : Finset I) (s : Fin 4 → I) (k : Fin 4 → S) :
    ((maskedAnnulusColumns H S)ᴴ *ᵥ alternatingFourStar H) (s,k) =
      (Fintype.card I : ℂ)^4 *
        ∑ a : I, ∏ i, localAmplitude H i (s i) (s (i-1)) (k i).val a := by
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,annulusColumn_eq_localProduct,
    alternatingFourStar,star_prod,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.prod_mul_distrib]
  calc
    _ = ∑ a : I, ∏ i : Fin 4, ∑ x : I,
        star (localColumn H i (s i) (s (i-1)) (k i).val x) * alternatingEntry i (H x a) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Fintype.prod_sum (fun i x =>
        star (localColumn H i (s i) (s (i-1)) (k i).val x) * alternatingEntry i (H x a))).symm
    _ = _ := by
      simp only [localAmplitude_sum,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin]

private def cycleTerm (N : Matrix I I ℂ) (s : Fin 4 → I) : ℂ :=
  ∏ i, if Even (i : Fin 4).val then N (s i) (s (i-1)) else star (N (s (i-1)) (s i))

private theorem localAmplitude_pair_sum (H : Matrix I I ℂ) (S : Finset I)
    (i : Fin 4) (s h a b : I) :
    (∑ k : S, star (localAmplitude H i s h k.val a) * localAmplitude H i s h k.val b) =
      if Even i.val then maskedCorrelation H S a b s h else star (maskedCorrelation H S a b h s) := by
  by_cases parity : Even i.val
  · simp only [parity,ite_true,localAmplitude,star_star,maskedCorrelation,Matrix.of_apply]
  · simp only [parity,ite_false,localAmplitude,maskedCorrelation,Matrix.of_apply,star_sum,star_mul,star_star]
    apply Finset.sum_congr rfl
    intro k _
    ring

private theorem sum_pairedAmplitudes (H : Matrix I I ℂ) (S : Finset I) (s : Fin 4 → I) :
    (∑ k : Fin 4 → S, star (∑ a : I, ∏ i, localAmplitude H i (s i) (s (i-1)) (k i).val a) *
        (∑ b : I, ∏ i, localAmplitude H i (s i) (s (i-1)) (k i).val b)) =
      ∑ a : I, ∑ b : I, cycleTerm (maskedCorrelation H S a b) s := by
  simp_rw [star_sum,star_prod,Finset.sum_mul,Finset.mul_sum,← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let term (i : Fin 4) (k : S) := star (localAmplitude H i (s i) (s (i-1)) k.val a) *
    localAmplitude H i (s i) (s (i-1)) k.val b
  refine (Fintype.prod_sum term).symm.trans ?_
  simp only [term,localAmplitude_pair_sum,cycleTerm]

private def cycleIndices : (Fin 4 → I) ≃ I × I × I × I where
  toFun s := (s 0,s 2,s 3,s 1)
  invFun p := ![p.1,p.2.2.2,p.2.1,p.2.2.1]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

private theorem cycleTerm_eq_trace [DecidableEq I] (N : Matrix I I ℂ) :
    (∑ s : Fin 4 → I, cycleTerm N s) = ((N * Nᴴ)^2).trace := by
  let summand (p : I × I × I × I) :=
    (N p.1 p.2.2.1 * star (N p.2.1 p.2.2.1)) * (N p.2.1 p.2.2.2 * star (N p.1 p.2.2.2))
  calc
    _ = ∑ p, summand p := by
      apply Fintype.sum_equiv cycleIndices
      intro s
      change cycleTerm N s = summand (s 0,s 2,s 3,s 1)
      simp [cycleTerm,summand,Fin.prod_univ_four,
        show (0 : Fin 4) - 1 = 3 by decide,show (2 : Fin 4) - 1 = 1 by decide,
        show (3 : Fin 4) - 1 = 2 by decide,show ¬ Even (3 : ℕ) by decide]
      ring
    _ = _ := by
      simp only [Fintype.sum_prod_type,summand,pow_two,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
        Matrix.conjTranspose_apply,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

/-- The entire annulus energy is the sum of the fourth spectral
moments of the masked correlation family, with its fixed
Hadamard-order scale. -/
theorem annulusStarEnergy_eq_cubeTraces [DecidableEq I] (H : Matrix I I ℂ) (S : Finset I) :
    star (alternatingFourStar H) ⬝ᵥ maskedAnnulusGram H S *ᵥ alternatingFourStar H =
      (Fintype.card I : ℂ)^8 * ∑ a : I, ∑ b : I,
        ((maskedCorrelation H S a b * (maskedCorrelation H S a b)ᴴ)^2).trace := by
  let F := maskedAnnulusColumns H S
  let t := alternatingFourStar H
  have toAdjoint : star t ᵥ* F = star (Fᴴ *ᵥ t) := by
    rw [star_mulVec,Matrix.conjTranspose_conjTranspose]
  change star t ⬝ᵥ (F * Fᴴ) *ᵥ t = _
  rw [← mulVec_mulVec,dotProduct_mulVec,toAdjoint]
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  change (∑ s : Fin 4 → I, ∑ k : Fin 4 → S, star ((Fᴴ *ᵥ t) (s,k)) * ((Fᴴ *ᵥ t) (s,k))) = _
  have scale (x y : ℂ) :
      star ((Fintype.card I : ℂ)^4 * x) * ((Fintype.card I : ℂ)^4 * y) =
        (Fintype.card I : ℂ)^8 * (star x * y) := by
    simp only [star_mul,star_pow,star_natCast]
    ring
  dsimp only [F,t]
  simp_rw [annulusAdjointStar_apply,scale,← Finset.mul_sum,sum_pairedAmplitudes]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => cycleTerm_eq_trace _)

end SymPlGH.TwoSorted
