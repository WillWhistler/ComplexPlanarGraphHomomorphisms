module

public import SymPlGH.Core.MaskedHadamardAnnulus
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# The scalar on the alternating star

Orthogonality at a constant outer tuple forces the inner tuple
to be constant. The contribution of each surviving tuple is
the fourth power of its masked radial entry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH

open Matrix
open scoped Classical Matrix BigOperators ComplexOrder ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The unnormalized correlation of two rows on the marked columns. -/
def maskedRadialMatrix (H : Matrix I I ℂ) (S : Finset I) : Matrix I I ℂ :=
  fun x y => ∑ j : S, H x j.val * star (H y j.val)

private theorem alternatingFourStar_constant (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (x : I) :
    alternatingFourStar H (fun _ => x) = (Fintype.card I : ℂ) := by
  unfold alternatingFourStar
  have single (j : I) : (∏ i : Fin 4, alternatingEntry i (H x j)) = 1 := by
    have unit : H x j * star (H x j) = 1 := (Unitary.mem_iff.mp (hadamard.apply_mem x j)).2
    rw [Fin.prod_univ_four]
    change H x j * star (H x j) * H x j * star (H x j) = 1
    calc
      _ = (H x j * star (H x j))^2 := by ring
      _ = _ := by rw [unit,one_pow]
  simp only [single,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

private theorem maskedSector_constant (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (x : I) (z : Fin 4 → I) (i : Fin 4) :
    (∑ j : I, annulusSector H (fun _ => x) i j * star (annulusSector H z i j)) =
      if z (i+1) = z i then (Fintype.card I : ℂ) else 0 := by
  have h := congrArg (fun A : Matrix I I ℂ => A (z (i+1)) (z i)) hadamard.mul_conjTranspose
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero] at h
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) h
  have unit : H x j * star (H x j) = 1 := (Unitary.mem_iff.mp (hadamard.apply_mem x j)).2
  simp only [annulusSector,star_mul,star_star,unit,one_mul]

omit [Fintype I] [DecidableEq I] in
private theorem maskedRadial_signed (H : Matrix I I ℂ) (S : Finset I) (x y : I) (i : Fin 4) :
    (∑ j : S, annulusRadial H (fun _ => x) i j.val * star (annulusRadial H (fun _ => y) i j.val)) =
      alternatingEntry i (maskedRadialMatrix H S x y) := by
  by_cases even : Even i.val
  · simp [annulusRadial,alternatingEntry,even,maskedRadialMatrix]
  · simp only [annulusRadial,alternatingEntry,even,ite_false,star_star,maskedRadialMatrix,star_sum,star_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Fintype I] [DecidableEq I] in
private theorem eq_constant_of_cycle {z : Fin 4 → I} (flat : ∀ i, z (i+1) = z i) :
    z = fun _ => z 0 := by
  funext i
  have first : z 1 = z 0 := flat 0
  have second : z 2 = z 1 := flat 1
  have third : z 3 = z 2 := flat 2
  fin_cases i
  · rfl
  · exact first
  · exact second.trans first
  · exact third.trans (second.trans first)

private theorem maskedAnnulus_nonconstant_zero (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (x : I) (z : Fin 4 → I) (mixed : z ≠ fun _ => z 0) :
    maskedAnnulusGram H S (fun _ => x) z = 0 := by
  obtain ⟨i,changeAt⟩ : ∃ i, z (i+1) ≠ z i := by
    by_contra! no
    exact mixed (eq_constant_of_cycle no)
  rw [maskedAnnulusGram_apply]
  simp only [maskedSector_constant H hadamard]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right changeAt),zero_mul]

private theorem maskedAnnulus_constant (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (x y : I) :
    maskedAnnulusGram H S (fun _ => x) (fun _ => y) =
      (Fintype.card I : ℂ)^4 * (‖maskedRadialMatrix H S x y‖ : ℂ)^4 := by
  rw [maskedAnnulusGram_apply]
  simp only [maskedSector_constant H hadamard,ite_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    maskedRadial_signed H S]
  congr 1
  let z := maskedRadialMatrix H S x y
  change (∏ i : Fin 4, alternatingEntry i z) = (‖z‖ : ℂ)^4
  have radius : z * star z = (‖z‖ : ℂ)^2 := Complex.mul_conj' z
  rw [Fin.prod_univ_four]
  change z * star z * z * star z = _
  calc
    _ = (z * star z)^2 := by ring
    _ = _ := by rw [radius,← pow_mul]

/-- The exact entry used to read the annulus eigenvalue. -/
theorem maskedAnnulus_mulStar_constant (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (x : I) :
    (maskedAnnulusGram H S *ᵥ alternatingFourStar H) (fun _ => x) =
      (Fintype.card I : ℂ)^5 * ((∑ y, ‖maskedRadialMatrix H S x y‖^4 : ℝ) : ℂ) := by
  let const : I ↪ (Fin 4 → I) := ⟨fun y _ => y,fun _ _ same => congrFun same 0⟩
  let f (z : Fin 4 → I) := maskedAnnulusGram H S (fun _ => x) z * alternatingFourStar H z
  have off (z : Fin 4 → I) (outside : z ∉ Finset.univ.map const) : f z = 0 := by
    have mixed : z ≠ fun _ => z 0 := by
      intro eq
      apply outside
      exact Finset.mem_map.mpr ⟨z 0,Finset.mem_univ _,eq.symm⟩
    simp [f,maskedAnnulus_nonconstant_zero H hadamard S x z mixed]
  change (∑ z, f z) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map const)) (fun z _ => off z),Finset.sum_map]
  rw [Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change f (fun _ => y) = _
  rw [show f (fun _ => y) = maskedAnnulusGram H S (fun _ => x) (fun _ => y) *
    alternatingFourStar H (fun _ => y) from rfl,
    maskedAnnulus_constant H hadamard,alternatingFourStar_constant H hadamard,Complex.ofReal_pow]
  ring

/-- The prescribed radial fourth moment identifies the eigenvalue
independently of the particular nonzero boundary coordinate. -/
theorem maskedAnnulus_mulStar_of_fourthMoment (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (anchor : S)
    (moment : ∀ x, (∑ y, ‖maskedRadialMatrix H S x y‖^4) = (Fintype.card I : ℝ) * (S.card : ℝ)^3)
    (finite : (Set.range (fun n : ℕ =>
      projectiveRay ℂ (maskedAnnulusGram H S ^ n *ᵥ alternatingFourStar H))).Finite) :
    maskedAnnulusGram H S *ᵥ alternatingFourStar H =
      ((Fintype.card I : ℂ)^5 * (S.card : ℂ)^3) • alternatingFourStar H := by
  let x := anchor.val
  let q : ℂ := Fintype.card I
  let b : ℂ := S.card
  have qLive : q ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  have starRead : alternatingFourStar H (fun _ => x) = q := alternatingFourStar_constant H hadamard x
  have live : alternatingFourStar H ≠ 0 := by
    intro dead
    exact qLive (starRead.symm.trans (congrFun dead (fun _ => x)))
  obtain ⟨scale,_,eigen⟩ := exists_maskedAnnulus_star_eigenvalue H S anchor
    (fun a => Unitary.mul_star_self_of_mem (hadamard.apply_mem a anchor.val)) live finite
  have energyRead : ((∑ y, ‖maskedRadialMatrix H S x y‖^4 : ℝ) : ℂ) = q * b^3 := by
    exact (congrArg Complex.ofReal (moment x)).trans (by
      simp only [q,b,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast])
  have leftRead : (maskedAnnulusGram H S *ᵥ alternatingFourStar H) (fun _ => x) = q^5 * (q*b^3) :=
    (maskedAnnulus_mulStar_constant H hadamard S x).trans
      (congrArg (fun z : ℂ => q^5*z) energyRead)
  have rightRead : (maskedAnnulusGram H S *ᵥ alternatingFourStar H) (fun _ => x) = (scale : ℂ) * q :=
    (congrFun eigen (fun _ => x)).trans (congrArg (fun z : ℂ => (scale : ℂ)*z) starRead)
  have scalar : (scale : ℂ) = q^5*b^3 :=
    mul_right_cancel₀ qLive (rightRead.symm.trans (leftRead.trans (by ring)))
  exact eigen.trans (congrArg (fun z : ℂ => z • alternatingFourStar H) scalar)

end SymPlGH
