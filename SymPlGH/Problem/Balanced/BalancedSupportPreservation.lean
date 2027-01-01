module

public import SymPlGH.Problem.Balanced.BalancedClassCensus

/-!
# Column ratios on a balanced support

The class correlation attains the mask size precisely when
multiplication by the column ratio sends every masked column
into the mask span. The argument uses the complete Hadamard
basis and the omitted nonnegative coefficient mass.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

private def classColourEnergy (H : Matrix I I ℂ) (i j s t : I) : ℝ :=
  ‖balancedCorrelation H i s j t‖^2

omit [DecidableEq I] in
private theorem classColourEnergy_nonneg (H : Matrix I I ℂ) (i j s t : I) :
    0 ≤ classColourEnergy H i j s t := sq_nonneg _

private theorem classColourEnergy_rowSum (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (i j s : I) :
    ∑ t, classColourEnergy H i j s t = 1 := by
  apply Complex.ofReal_injective
  have row := sum_lastBalancedCorrelation_pair H hadamard i s i s j
  rw [balancedCorrelation_sameFirst H hadamard,Matrix.one_apply,ite_eq_left rfl] at row
  simp only [Complex.ofReal_sum,Complex.ofReal_one,classColourEnergy,Complex.ofReal_pow]
  refine (Finset.sum_congr rfl fun t _ => ?_).trans row
  rw [mul_comm]
  exact (Complex.mul_conj' _).symm

/-- Saturating the class Gram leaves no coefficient outside the
mask when the column ratio acts on any of its columns. -/
theorem balancedClassCorrelation_eq_card_iff (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (i j : I) :
    balancedClassCorrelation H S i j = (S.card : ℂ) ↔
      ∀ s ∈ S, ∀ t ∉ S, balancedCorrelation H i s j t = 0 := by
  let w := classColourEnergy H i j
  have decode : ((∑ s : S, ∑ t ∈ S, w s.val t : ℝ) : ℂ) = balancedClassCorrelation H S i j := by
    unfold balancedClassCorrelation
    simp only [Complex.ofReal_sum,Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_attach S (fun t => ((w s.val t : ℝ) : ℂ))]
    apply Finset.sum_congr rfl
    intro t _
    exact (Complex.ofReal_pow _ _).trans (Complex.mul_conj' _).symm
  have mass : (∑ s : S, ∑ t ∈ Finset.univ \ S, w s.val t) + (∑ s : S, ∑ t ∈ S, w s.val t) = S.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ s : S, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_sdiff (Finset.subset_univ S),classColourEnergy_rowSum H hadamard]
      _ = _ := by simp
  have gap_nonneg (s : S) : 0 ≤ ∑ t ∈ Finset.univ \ S, w s.val t :=
    Finset.sum_nonneg fun t _ => classColourEnergy_nonneg H i j s.val t
  constructor
  · intro h s active t off
    have partialSum : (∑ s : S, ∑ t ∈ S, w s.val t) = (S.card : ℝ) :=
      Complex.ofReal_injective (decode.trans (h.trans (Complex.ofReal_natCast _).symm))
    have gap : (∑ s : S, ∑ t ∈ Finset.univ \ S, w s.val t) = 0 := by
      rw [partialSum] at mass
      exact add_right_cancel (mass.trans (zero_add _).symm)
    have row := Finset.sum_eq_zero_iff_of_nonneg (fun s _ => gap_nonneg s) |>.mp gap ⟨s,active⟩ (Finset.mem_univ _)
    have entry := Finset.sum_eq_zero_iff_of_nonneg (fun t _ => classColourEnergy_nonneg H i j s t)
      |>.mp row t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,off⟩)
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp entry)
  · intro h
    have gap : (∑ s : S, ∑ t ∈ Finset.univ \ S, w s.val t) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      apply Finset.sum_eq_zero
      intro t off
      have z := h s.val s.property t (Finset.mem_sdiff.mp off).2
      simp [w,classColourEnergy,z]
    rw [gap,zero_add] at mass
    rw [← decode,mass,Complex.ofReal_natCast]

private def hadamardCoefficients (H : Matrix I I ℂ) (f : I → ℂ) : I → ℂ :=
  (Fintype.card I : ℂ)⁻¹ • (Hᴴ *ᵥ f)

private theorem build_hadamardCoefficients (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (live : (Fintype.card I : ℂ) ≠ 0) (f : I → ℂ) :
    H *ᵥ hadamardCoefficients H f = f := by
  rw [hadamardCoefficients,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hadamard.mul_conjTranspose,
    Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,inv_mul_cancel₀ live,one_smul]

private theorem read_hadamardCoefficients (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (live : (Fintype.card I : ℂ) ≠ 0) (f : I → ℂ) :
    hadamardCoefficients H (H *ᵥ f) = f := by
  rw [hadamardCoefficients,Matrix.mulVec_mulVec,hadamard.conjTranspose_mul,
    Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,inv_mul_cancel₀ live,one_smul]

private def columnProduct (H : Matrix I I ℂ) (i j s : I) (x : I) : ℂ :=
  H x i * star (H x j) * H x s

omit [DecidableEq I] in
private theorem columnProduct_coefficients (H : Matrix I I ℂ) (i j s t : I) :
    hadamardCoefficients H (columnProduct H i j s) t = balancedCorrelation H i s j t := by
  simp only [hadamardCoefficients,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Matrix.conjTranspose_apply,columnProduct,balancedCorrelation]
  refine congrArg ((Fintype.card I : ℂ)⁻¹ * ·) ?_
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The class criterion stated as a literal expansion in the
original masked columns. No choice of a new basis is made. -/
theorem balancedClassCorrelation_eq_card_iff_columnProduct (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (i j : I) :
    balancedClassCorrelation H S i j = (S.card : ℂ) ↔
      ∀ s : S, ∃ c : S → ℂ, ∀ x, (∑ t : S, H x t.val * c t) =
        H x i * star (H x j) * H x s.val := by
  let q : ℂ := Fintype.card I
  have live : q ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [balancedClassCorrelation_eq_card_iff H hadamard]
  constructor
  · intro off s
    let f := columnProduct H i j s.val
    refine ⟨fun t => hadamardCoefficients H f t.val,fun x => ?_⟩
    have read := congrFun (build_hadamardCoefficients H hadamard live f) x
    change (∑ t : I, H x t * hadamardCoefficients H f t) = _ at read
    change (∑ t : S, H x t.val * hadamardCoefficients H f t.val) = f x
    rw [← read]
    have onSupport : (∑ t : S, H x t.val * hadamardCoefficients H f t.val) =
      ∑ t ∈ S, H x t * hadamardCoefficients H f t :=
      Finset.sum_attach S (fun t => H x t * hadamardCoefficients H f t)
    rw [onSupport]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ outside
    rw [columnProduct_coefficients,off s.val s.property t outside,mul_zero]
  · intro read s active t outside
    obtain ⟨c,exactRead⟩ := read ⟨s,active⟩
    let lift (a : I) := if h : a ∈ S then c ⟨a,h⟩ else 0
    have vector : H *ᵥ lift = columnProduct H i j s := by
      funext x
      change (∑ a : I, H x a * lift a) = _
      calc
        _ = ∑ a ∈ S, H x a * lift a := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro a _ off
          simp [lift,off]
        _ = ∑ a : S, H x a.val * lift a.val := (Finset.sum_attach S _).symm
        _ = _ := by
          simp only [lift,Subtype.property,dite_eq_left]
          exact exactRead x
    rw [← columnProduct_coefficients,← vector,read_hadamardCoefficients H hadamard live]
    exact dite_eq_right outside

end SymPlGH.TwoSorted
