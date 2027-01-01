module

public import SymPlGH.Problem.OppositeDiamondTwinPhase

/-!
# The double diamond as an operator on entries

Index the ordered matrix entries by pairs of colours. The two
opposite diamonds give an explicit real, nonnegative Gram kernel
on this carrier, normalized by the cube of the Hadamard order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix BigOperators ComplexOrder MatrixOrder

variable {C : Type} [Fintype C] [DecidableEq C]

private def diamondEntryMatrix (H : Matrix C C ℂ) : Matrix (C × C) (C × C) ℂ :=
  fun a c => diamondColumnPhase H c.1 c.2 a.1 * star (diamondColumnPhase H c.1 c.2 a.2)

def fourRowCorrelation (H : Matrix C C ℂ) (a b : C × C) (j : C) : ℂ :=
  H a.1 j * star (H a.2 j) * star (H b.1 j) * H b.2 j

/-- The normalized real operator on ordered pairs of entries.
Each coefficient is an explicit squared four-row correlation. -/
def doubleDiamondPinching (H : Matrix C C ℂ) : Matrix (C × C) (C × C) ℝ :=
  fun a b => ((Fintype.card C : ℝ)^3)⁻¹ * Complex.normSq (∑ j, fourRowCorrelation H a b j)

omit [DecidableEq C] in
/-- The double diamond pinching has nonnegative entries. -/
theorem doubleDiamondPinching_nonnegative (H : Matrix C C ℂ) (a b : C × C) :
    0 ≤ doubleDiamondPinching H a b := by
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) (Complex.normSq_nonneg _)

omit [DecidableEq C] in
private theorem doubleDiamondPinching_complexGram (H : Matrix C C ℂ) :
    (doubleDiamondPinching H).map Complex.ofRealHom =
      (((Fintype.card C : ℂ)^3)⁻¹ : ℂ) • (diamondEntryMatrix H * (diamondEntryMatrix H)ᴴ) := by
  ext a b
  simp only [doubleDiamondPinching,Matrix.map_apply,map_mul,map_inv₀,map_pow,map_natCast,
    Matrix.smul_apply,smul_eq_mul]
  congr 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  change _ = ∑ i, ∑ j, diamondEntryMatrix H a (i,j) * star (diamondEntryMatrix H b (i,j))
  calc
    Complex.ofRealHom (Complex.normSq (∑ j, fourRowCorrelation H a b j)) =
        (∑ j, fourRowCorrelation H a b j) * star (∑ j, fourRowCorrelation H a b j) :=
      (Complex.mul_conj _).symm
    _ = ∑ i, ∑ j, fourRowCorrelation H a b i * star (fourRowCorrelation H a b j) := by
      rw [star_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [diamondEntryMatrix,fourRowCorrelation,diamondColumnPhase,star_mul,star_star]
      ring

private theorem oppositeDiamond_eq_complexification (H : Matrix C C ℂ) (S : Matrix C C ℝ)
    (positive : S.PosSemidef) (j l : C) :
    oppositeDiamond H S j l = ((realOppositeDiamond H S j l : ℝ) : ℂ) := by
  apply Complex.eq_re_of_ofReal_le (r := 0)
  rw [Complex.ofReal_zero]
  exact oppositeDiamond_entry_nonnegative H S positive j l

private theorem diamondEntryMatrix_adjoint_mulVec (H : Matrix C C ℂ) (S : Matrix C C ℝ)
    (positive : S.PosSemidef) :
    (diamondEntryMatrix H)ᴴ *ᵥ (fun p => ((S p.1 p.2 : ℝ) : ℂ)) =
      fun p => ((realOppositeDiamond H S p.1 p.2 : ℝ) : ℂ) := by
  funext p
  rw [← oppositeDiamond_eq_complexification H S positive]
  have real : star (oppositeDiamond H S p.1 p.2) = oppositeDiamond H S p.1 p.2 := by
    rw [oppositeDiamond_eq_complexification H S positive,Complex.star_def,Complex.conj_ofReal]
  rw [← real,oppositeDiamond_apply]
  simp only [Matrix.mulVec, dotProduct,Fintype.sum_prod_type,Matrix.conjTranspose_apply,star_sum,
    diamondEntryMatrix,diamondColumnPhase,star_mul,Complex.star_def,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [DecidableEq C] in
private theorem diamondEntryMatrix_mulVec (H : Matrix C C ℂ) (S : Matrix C C ℝ) :
    diamondEntryMatrix H *ᵥ (fun p => ((S p.1 p.2 : ℝ) : ℂ)) =
      fun p => oppositeDiamond Hᵀ S p.1 p.2 := by
  funext p
  rw [oppositeDiamond_apply]
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,diamondEntryMatrix,diamondColumnPhase,
    Matrix.transpose_apply,star_mul,star_star]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- On a positive nonnegative return, the normalized entry
operator reads the two literal opposite-shore diamonds. -/
theorem doubleDiamondPinching_mulVec (H : Matrix C C ℂ) (S : Matrix C C ℝ)
    (positive : S.PosSemidef) (nonnegative : ∀ a b, 0 ≤ S a b) :
    doubleDiamondPinching H *ᵥ (fun p => S p.1 p.2) =
      ((Fintype.card C : ℝ)^3)⁻¹ • (fun p => realOppositeDiamond Hᵀ (realOppositeDiamond H S) p.1 p.2) := by
  funext p
  apply Complex.ofReal_injective
  change Complex.ofRealHom ((doubleDiamondPinching H *ᵥ (fun p => S p.1 p.2)) p) = _
  rw [RingHom.map_mulVec,doubleDiamondPinching_complexGram,Matrix.smul_mulVec,← Matrix.mulVec_mulVec]
  change ((((Fintype.card C : ℂ)^3)⁻¹ : ℂ) • (diamondEntryMatrix H *ᵥ
    ((diamondEntryMatrix H)ᴴ *ᵥ (fun a => (S a.1 a.2 : ℂ))))) p =
      Complex.ofRealHom (((Fintype.card C : ℝ)^3)⁻¹ * realOppositeDiamond Hᵀ (realOppositeDiamond H S) p.1 p.2)
  rw [diamondEntryMatrix_adjoint_mulVec H S positive,
    diamondEntryMatrix_mulVec H (realOppositeDiamond H S),Pi.smul_apply,smul_eq_mul,
    oppositeDiamond_eq_complexification Hᵀ _ (realOppositeDiamond_posSemidef H S positive nonnegative)]
  simp only [map_mul,map_inv₀,map_pow,map_natCast]
  rfl

/-- A real matrix whose complexification is positive semidefinite is positive semidefinite. -/
theorem realPosSemidef_of_complexification {I : Type*} [Fintype I] (T : Matrix I I ℝ)
    (complexPSD : (T.map Complex.ofRealHom).PosSemidef) : T.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro a b
    apply Complex.ofReal_injective
    have paired := complexPSD.isHermitian.apply a b
    change star (T b a : ℂ) = (T a b : ℂ) at paired
    rw [Complex.star_def,Complex.conj_ofReal] at paired
    exact paired
  · intro x
    have lifted := complexPSD.dotProduct_mulVec_nonneg (fun p => (x p : ℂ))
    rw [star_trivial]
    apply Complex.zero_le_real.mp
    change 0 ≤ Complex.ofRealHom (x ⬝ᵥ (T *ᵥ x))
    rw [RingHom.map_dotProduct]
    have mapped : Complex.ofRealHom ∘ (T *ᵥ x) = T.map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ x) :=
      funext (RingHom.map_mulVec Complex.ofRealHom T x)
    rw [mapped]
    have conjugate : star (fun p => (x p : ℂ)) = fun p => (x p : ℂ) :=
      funext fun _ => Complex.conj_ofReal _
    rw [conjugate] at lifted
    exact lifted

omit [DecidableEq C] in
private theorem diamondNormalization_complex_nonneg : 0 ≤ (((Fintype.card C : ℂ)^3)⁻¹ : ℂ) := by
  have nonnegative : 0 ≤ (((Fintype.card C : ℝ)^3)⁻¹ : ℝ) := by positivity
  simpa only [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast] using
    Complex.zero_le_real.mpr nonnegative

omit [DecidableEq C] in
/-- The Gram factorization is positive on the complex entry space. -/
theorem doubleDiamondPinching_complexPosSemidef (H : Matrix C C ℂ) :
    ((doubleDiamondPinching H).map Complex.ofRealHom).PosSemidef := by
  rw [doubleDiamondPinching_complexGram]
  exact (Matrix.posSemidef_self_mul_conjTranspose (diamondEntryMatrix H)).smul
    (diamondNormalization_complex_nonneg (C := C))

omit [DecidableEq C] in
/-- Positivity on the entry space follows from the same Gram
factorization that identifies the normalization. -/
theorem doubleDiamondPinching_posSemidef (H : Matrix C C ℂ) :
    (doubleDiamondPinching H).PosSemidef :=
  realPosSemidef_of_complexification _ (doubleDiamondPinching_complexPosSemidef H)

/-- One application of the normalized entry operator, read as a
table on the original colour carrier. -/
def doubleDiamondStep (H : Matrix C C ℂ) (S : Matrix C C ℝ) : Matrix C C ℝ :=
  fun i j => (doubleDiamondPinching H *ᵥ fun p => S p.1 p.2) (i,j)

end SymPlGH.TwoSorted
