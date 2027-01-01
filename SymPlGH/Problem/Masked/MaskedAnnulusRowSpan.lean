module

public import SymPlGH.Problem.Masked.MaskedAnnulusRowClasses
public import SymPlGH.Problem.Balanced.BalancedSupportPreservation

/-!
# Read the mask span in the row chart

The representative Hadamard table gives the coordinates of
every function that transforms by the common row phase on
each class. Column ratio multiplication preserves the span
exactly when the ratio itself is constant on those classes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} (C : MaskedRadialRowChart H S)

namespace MaskedRadialRowChart

/-- The representative of the proportional-row class of an
original row. -/
def representative (a : I) : I := Quotient.out (maskedRadialRowClassOf H S a)

/-- Each phase has modulus one. -/
theorem phase_cancel (a : I) : C.phase a * star (C.phase a) = 1 := by
  rw [Complex.star_def,Complex.mul_conj',C.phaseUnit]
  norm_num

/-- An exact expansion in the original mask columns is
equivalent to the phase law of the row chart. -/
theorem exists_expansion_iff_phaseLaw (nonempty : S.Nonempty) (f : I → ℂ) :
    (∃ coef : S → ℂ, ∀ a, (∑ j : S, H a j.val * coef j) = f a) ↔
      ∀ a, f a = f (representative (H := H) (S := S) a) * C.phase a := by
  constructor
  · rintro ⟨coef,value⟩ a
    rw [← value a,← value (representative (H := H) (S := S) a),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [C.entry j a]
    unfold representative
    ring
  · intro law
    let A := Matrix.of fun (c : S) (j : S) => H (Quotient.out (C.index.symm c)) j.val
    let fClass (c : S) := f (Quotient.out (C.index.symm c))
    let coef := (S.card : ℂ)⁻¹ • (Aᴴ *ᵥ fClass)
    have live : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr nonempty).ne'
    have gram : A * Aᴴ = (S.card : ℂ) • (1 : Matrix S S ℂ) := by
      simpa only [Fintype.card_coe] using C.hadamard.mul_conjTranspose
    have solved : A *ᵥ coef = fClass := by
      rw [show coef = (S.card : ℂ)⁻¹ • (Aᴴ *ᵥ fClass) from rfl,Matrix.mulVec_smul,
        Matrix.mulVec_mulVec,gram,Matrix.smul_mulVec,one_mulVec,smul_smul,inv_mul_cancel₀ live,one_smul]
    refine ⟨coef,fun a => ?_⟩
    have atClass := congrFun solved (C.index (maskedRadialRowClassOf H S a))
    change (∑ j : S, H (Quotient.out (C.index.symm (C.index (maskedRadialRowClassOf H S a)))) j.val * coef j) =
      f (Quotient.out (C.index.symm (C.index (maskedRadialRowClassOf H S a)))) at atClass
    rw [Equiv.symm_apply_apply] at atClass
    rw [law a,representative,← atClass,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [C.entry j a]
    ring

include C in
/-- Two columns are in the maximal class pairing exactly when
their pointwise ratio is constant on every original row class. -/
theorem classCorrelation_eq_card_iff_constantRatio (hadamard : H.IsHadamard)
    (nonempty : S.Nonempty) (i j : I) :
    balancedClassCorrelation H S i j = (S.card : ℂ) ↔ ∀ a,
      H a i * star (H a j) =
        H (representative (H := H) (S := S) a) i * star (H (representative (H := H) (S := S) a) j) := by
  rw [balancedClassCorrelation_eq_card_iff_columnProduct H hadamard]
  let ratio (a : I) := H a i * star (H a j)
  constructor
  · intro extend
    obtain ⟨j0,active⟩ := nonempty
    have law := (C.exists_expansion_iff_phaseLaw ⟨j0,active⟩ (fun a => ratio a * H a j0)).mp
      (extend ⟨j0,active⟩)
    intro a
    have live : H a j0 ≠ 0 := by
      intro dead
      have one := Unitary.mul_star_self_of_mem (hadamard.apply_mem a j0)
      rw [dead,zero_mul] at one
      exact zero_ne_one one
    apply mul_right_cancel₀ live
    exact (law a).trans (by
      rw [C.entry (⟨j0,active⟩ : S) a]
      unfold representative
      ring)
  · intro constant s
    apply (C.exists_expansion_iff_phaseLaw nonempty (fun a => ratio a * H a s.val)).mpr
    intro a
    rw [show ratio a = ratio (representative (H := H) (S := S) a) from constant a,C.entry s a]
    unfold representative
    ring

include C in
/-- Ratios of two masked columns are constant in the same chart. -/
theorem classCorrelation_eq_card_of_mem_mask (hadamard : H.IsHadamard) (i j : S) :
    balancedClassCorrelation H S i.val j.val = (S.card : ℂ) := by
  apply (C.classCorrelation_eq_card_iff_constantRatio hadamard ⟨i.val,i.property⟩ i.val j.val).mpr
  intro a
  rw [C.entry i a,C.entry j a,star_mul]
  change _ = H (Quotient.out (maskedRadialRowClassOf H S a)) i.val *
    star (H (Quotient.out (maskedRadialRowClassOf H S a)) j.val)
  calc
    _ = (H (Quotient.out (maskedRadialRowClassOf H S a)) i.val *
        star (H (Quotient.out (maskedRadialRowClassOf H S a)) j.val)) *
        (C.phase a * star (C.phase a)) := by ring
    _ = _ := by rw [C.phase_cancel,mul_one]

end MaskedRadialRowChart

end SymPlGH.TwoSorted
