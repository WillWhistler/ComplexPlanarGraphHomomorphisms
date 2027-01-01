module

public import SymPlGH.Problem.OppositeDiamond
public import SymPlGH.Problem.OppositeDiamondTwinBound
public import SymPlGH.Problem.HadamardRestrictedCorrelation

/-!
# Support width of an opposite diamond

The kernel of a return with invertible twin quotient is the
kernel of summing the coordinates in each twin class. A
nonzero correlation on any twin class therefore gives a
nonzero diamond entry. Hadamard orthogonality and the bound
on each restricted correlation give the support width estimate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped BigOperators Matrix Classical

variable {C : Type} [Fintype C] [DecidableEq C]
variable {B : Type} [Fintype B] [DecidableEq B]

omit [Fintype C] [DecidableEq C] in
private theorem inverse_twinQuotient_row_iff
    (Q : Matrix B B ℝ) (invertible : IsUnit Q) (part : C → B)
    (onto : Function.Surjective part) (a b : C) :
    Q (part a) ∘ part = Q (part b) ∘ part ↔ part a = part b := by
  refine ⟨fun same => ?_, fun equal => by rw [equal]⟩
  have independent := Matrix.linearIndependent_rows_of_isUnit invertible
  apply independent.injective
  funext c
  obtain ⟨y,rfl⟩ := onto c
  exact congrFun same y

omit [DecidableEq C] in
/-- Applying a matrix pulled back along a class map to a vector equals applying the original matrix
    to the class sums of the vector. -/
theorem complex_twinQuotient_cap
    (Q : Matrix B B ℝ) (part : C → B) (w : C → ℂ) (a : C) :
    ((Q.submatrix part part).map Complex.ofRealHom *ᵥ w) a =
      (Q.map Complex.ofRealHom *ᵥ (fun b => ∑ x ∈ Finset.univ.filter (fun x => part x = b), w x)) (part a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply]
  let f (j : C) := Complex.ofRealHom (Q (part a) (part j)) * w j
  have fibres := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (g := part) (fun x _ => Finset.mem_univ (part x)) f
  rw [← fibres]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have read : part x = b := (Finset.mem_filter.mp hx).2
  simp only [f, read]

/-- A zero diamond entry makes the relevant Hadamard correlation
vanish separately in every twin fibre. -/
theorem restrictedColumnCorrelation_eq_zero_of_diamond_zero
    (H : Matrix C C ℂ) (S : Matrix C C ℝ) (positive : S.PosSemidef)
    (Q : Matrix B B ℝ) (invertible : IsUnit Q) (part : C → B)
    (onto : Function.Surjective part) (pullback : S = Q.submatrix part part)
    (i j : C) (zero : realOppositeDiamond H S i j = 0) (b : B) :
    (∑ a ∈ Finset.univ.filter (fun a => part a = b), star (H a i) * H a j) = 0 := by
  let w (a : C) := star (H a i) * H a j
  let W (b : B) := ∑ a ∈ Finset.univ.filter (fun a => part a = b), w a
  have vanishes := (realOppositeDiamond_eq_zero_iff_mulVec H S positive i j).mp zero
  have quotient : Q.map Complex.ofRealHom *ᵥ W = 0 := by
    funext x
    obtain ⟨a,rfl⟩ := onto x
    rw [← complex_twinQuotient_cap Q part w a, ← pullback]
    exact congrFun vanishes a
  have unit : IsUnit (Q.map Complex.ofRealHom) := invertible.map Complex.ofRealHom.mapMatrix
  have zeroW : W = 0 := Matrix.mulVec_injective_iff_isUnit.mpr unit (by simpa only [Matrix.mulVec_zero] using quotient)
  exact congrFun zeroW b

private theorem normSq_restrictedColumnCorrelation_le
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (T : Finset C) (i j : C) :
    Complex.normSq (∑ a ∈ T, star (H a i) * H a j) ≤ (T.card : ℝ) * T.card := by
  have unit (a i : C) : ‖H a i‖ = 1 := by
    have eq := Unitary.mul_star_self_of_mem (hadamard.apply_mem a i)
    change H a i * (starRingEnd ℂ) (H a i) = 1 at eq
    rw [Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq] at eq
    nlinarith [norm_nonneg (H a i)]
  have bound : ‖∑ a ∈ T, star (H a i) * H a j‖ ≤ (T.card : ℝ) := calc
    _ ≤ ∑ a ∈ T, ‖star (H a i) * H a j‖ := norm_sum_le _ _
    _ = _ := by
      simp only [norm_mul, norm_star, unit, mul_one, Finset.sum_const, nsmul_one]
  rw [Complex.normSq_eq_norm_sq, ← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) bound 2

private theorem ambientCard_le_diamondSupportWidth_mul_of_correlation
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (S : Matrix C C ℝ)
    (T : Finset C) (live : T.Nonempty) (i : C)
    (correlation : ∀ j, realOppositeDiamond H S i j = 0 →
      ∑ b ∈ T, star (H b i) * H b j = 0) :
    Fintype.card C ≤ Nat.card {j // realOppositeDiamond H S i j ≠ 0} * T.card := by
  let F := Finset.univ.filter fun j => realOppositeDiamond H S i j ≠ 0
  let f (j : C) := Complex.normSq (∑ b ∈ T, star (H b i) * H b j)
  have t_pos : 0 < T.card := Finset.card_pos.mpr live
  have energy : (∑ j, f j) = (Fintype.card C : ℝ) * T.card := by
    simpa only [f, Matrix.conjTranspose_apply, star_star] using
      sum_normSq_restrictedHadamardRowCorrelation Hᴴ hadamard.conjTranspose T i
  have supported : (∑ j ∈ F, f j) = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ outside
    have zero : realOppositeDiamond H S i j = 0 := by
      by_contra differing
      exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,differing⟩)
    unfold f
    rw [correlation j zero, Complex.normSq_zero]
  have bound : (Fintype.card C : ℝ) * T.card ≤ (F.card : ℝ) * T.card * T.card := calc
    _ = ∑ j ∈ F, f j := (supported.trans energy).symm
    _ ≤ ∑ _ ∈ F, (T.card : ℝ) * T.card :=
      Finset.sum_le_sum (fun j _ => normSq_restrictedColumnCorrelation_le H hadamard T i j)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have lower : (Fintype.card C : ℝ) ≤ (F.card : ℝ) * T.card :=
    le_of_mul_le_mul_right bound (by exact_mod_cast t_pos)
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact_mod_cast lower

/-- The ambient dimension is bounded by the number of nonzero
entries of a diamond row times the size of any chord twin class. -/
theorem ambientCard_le_diamondSupportWidth_mul_twinWidth
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (S : Matrix C C ℝ) (positive : S.PosSemidef)
    (Q : Matrix B B ℝ) (invertible : IsUnit Q) (part : C → B)
    (onto : Function.Surjective part) (pullback : S = Q.submatrix part part) (a i : C) :
    Fintype.card C ≤ Nat.card {j // realOppositeDiamond H S i j ≠ 0} * Nat.card {b // S a = S b} := by
  let T := Finset.univ.filter fun b => part b = part a
  have live : T.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have bound := ambientCard_le_diamondSupportWidth_mul_of_correlation H hadamard S T live i
    (fun j zero => restrictedColumnCorrelation_eq_zero_of_diamond_zero H S positive Q invertible part onto
      pullback i j zero (part a))
  have twins : {b // S a = S b} ≃ {b // part b = part a} := by
    apply Equiv.subtypeEquiv (Equiv.refl C)
    intro b
    rw [pullback]
    exact (inverse_twinQuotient_row_iff Q invertible part onto a b).trans eq_comm
  rw [Nat.card_congr twins]
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,T] using bound

end SymPlGH.TwoSorted
