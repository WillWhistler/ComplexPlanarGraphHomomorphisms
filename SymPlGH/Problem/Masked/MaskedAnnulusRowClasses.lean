module

public import SymPlGH.Problem.Masked.MaskedAnnulusRadialMoment
public import SymPlGH.Problem.WeightedSupportHadamard

/-!
# The row classes of a radial mask

Finite radial Schur powers give saturated pairings on the
transposed Hadamard block with unit support weights. The
weighted support theorem then gives the equal row widths and
a Hadamard table of class representatives.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open scoped Classical Matrix BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The proportional-row classes on the restricted set of
masked columns. -/
abbrev MaskedRadialRowClass (H : Matrix I I ℂ) (S : Finset I) :=
  ProportionalRowClass (selectedSupportColumns Hᵀ S)

/-- The proportional row classes of the selected support. -/
abbrev maskedRadialRowClassOf (H : Matrix I I ℂ) (S : Finset I) :=
  proportionalRowClassOf (selectedSupportColumns Hᵀ S)

/-- A chart of the masked radial row classes. -/
structure MaskedRadialRowChart (H : Matrix I I ℂ) (S : Finset I) where
  phase : I → ℂ
  index : MaskedRadialRowClass H S ≃ S
  phaseUnit : ∀ a, ‖phase a‖ = 1
  entry : ∀ (j : S) (a : I),
    H a j.val = H (Quotient.out (maskedRadialRowClassOf H S a)) j.val * phase a
  size : ∀ c : MaskedRadialRowClass H S,
    Fintype.card {a : I // maskedRadialRowClassOf H S a = c} = Fintype.card I / S.card
  orthogonal : ∀ a b, maskedRadialRowClassOf H S a ≠ maskedRadialRowClassOf H S b →
    ∑ j : S, H a j.val * star (H b j.val) = 0
  hadamard : (Matrix.of fun (c : S) (j : S) => H (Quotient.out (index.symm c)) j.val).IsHadamard

/-- The positive radial moment has an actual row chart on the
same Hadamard block. Its classes retain the original row
indices and their exact phases on the support. -/
theorem nonempty_maskedRadialRowChart (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (nonempty : S.Nonempty)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ
      (fun p : I × I => maskedRadialMatrix H S p.1 p.2 ^ (n+1)))).Finite) :
    Nonempty (MaskedRadialRowChart H S) := by
  have value (a b : I) : weightedSupportPairing Hᵀ S (fun _ => 1) a b = maskedRadialMatrix H S a b := by
    simp only [weightedSupportPairing,Matrix.transpose_apply,Complex.ofReal_one,one_mul,maskedRadialMatrix]
  have positive : (0 : ℝ) < ∑ _ : S, (1 : ℝ) := by
    simpa using (Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty) : (0 : ℝ) < S.card)
  have saturated (a b : I) (live : weightedSupportPairing Hᵀ S (fun _ => 1) a b ≠ 0) :
      ‖weightedSupportPairing Hᵀ S (fun _ => 1) a b‖ = ∑ _ : S, (1 : ℝ) := by
    rw [value] at live ⊢
    simpa using maskedRadial_norm_of_finiteRays H hadamard S nonempty finite a b live
  obtain ⟨phase,index,unit,entry,_,size,off,chart⟩ :=
    weightedSupport_hadamardClass_of_saturatedPairings Hᵀ hadamard.transpose S
      (fun _ => 1) (fun _ => zero_lt_one) positive saturated
  exact ⟨⟨phase,index,unit,entry,size,off,chart.transpose⟩⟩

end SymPlGH.TwoSorted
