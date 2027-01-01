module

public import SymPlGH.Paper.Standalone.FourLegsFiniteType

/-!
# The closing ratios (Section 30, the step before Theorem 30.3)

Let `Gen` be a signature set on a finite set `A`, closed under conjugate mirror images. Then:

* the conjugate mirror image of a gadget value is a gadget value (`Gadget.conjReflect`);
* if the gadget values with four legs lie on finitely many lines, the closing ratios of the
  nonzero gadget values with at least two legs form a finite set (`firstClosingRatios_finite`);
* if moreover the entries of the members of `Gen` lie in a subfield `F` of `ℂ` closed under
  complex conjugation, this set lies in `F` (`firstClosingRatios_subset`).

The closing ratio of a nonzero function `f` with at least two legs closes its first two legs:
`‖f with its first two legs closed‖² / ‖f‖²` (`firstClosingRatios`). The same holds for the
ratios at every pair of adjacent legs (`closingRatios`, `closingRatios_subset`).
`closingRatios_step` states the step as printed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Standalone

open SymPlGH.Hardness.Ordinary.Residual SymPlGH.FiniteType
open scoped ComplexConjugate BigOperators

variable {A : Type} [Fintype A] {Gen : ℕ → Set (List A → ℂ)}

/-- The **closing ratios** of the nonzero gadget values with at least two legs, each closed at
its first two legs: `‖f with its first two legs closed‖² / ‖f‖²`. -/
def firstClosingRatios (Gen : ℕ → Set (List A → ℂ)) : Set ℝ :=
  {r | ∃ k : ℕ, ∃ f : List A → ℂ, Gadget Gen (2 + k) f ∧ nrm (2 + k) f ≠ 0 ∧
    (r : ℂ) = nrm k (fun l => ∑ z : A, f (z :: z :: l)) / nrm (2 + k) f}

/-- The ratios at the first two legs are among the ratios at all pairs of adjacent legs. -/
theorem firstClosingRatios_subset_closingRatios :
    firstClosingRatios Gen ⊆ closingRatios Gen := by
  rintro r ⟨k, f, hf, hne, hr⟩
  refine ⟨0, k, f, by simpa using hf, by simpa using hne, ?_⟩
  simpa using hr

/-- **The closing ratios form a finite set**, at the first two legs. -/
theorem firstClosingRatios_finite (hconj : ConjReflectClosed Gen)
    (h4 : (projectiveRay ℂ '' gadgetArrays Gen 4).Finite) : (firstClosingRatios Gen).Finite :=
  (closingRatios_finite hconj h4).subset firstClosingRatios_subset_closingRatios

/-- The squared norm of a function with values in a conjugation-closed subfield lies in it. -/
theorem nrm_mem {F : Subfield ℂ} (conjF : ∀ z ∈ F, conj z ∈ F) {n : ℕ} {g : List A → ℂ}
    (hg : ∀ l : List A, l.length = n → g l ∈ F) : nrm n g ∈ F := by
  unfold nrm lsum
  exact F.sum_mem fun l _ => F.mul_mem (hg _ (List.length_ofFn)) (conjF _ (hg _ List.length_ofFn))

/-- **The closing ratios lie in the subfield**, at every pair of adjacent legs. -/
theorem closingRatios_subset {F : Subfield ℂ} (conjF : ∀ z ∈ F, conj z ∈ F)
    (genF : ∀ n, ∀ g ∈ Gen n, ∀ l : List A, l.length = n → g l ∈ F) :
    ∀ r ∈ closingRatios Gen, (r : ℂ) ∈ F := by
  rintro r ⟨m, k, f, hf, -, hr⟩
  have hval : ∀ {n : ℕ} {g : List A → ℂ}, Gadget Gen n g → ∀ l : List A, l.length = n → g l ∈ F :=
    fun hg => planeGen_values_len Gen F.toSubring conjF genF hg.to_plane_gen
  have hfF := hval hf
  rw [hr]
  refine F.div_mem (nrm_mem conjF fun l hl => ?_) (nrm_mem conjF hfF)
  exact F.sum_mem fun z _ => hfF _ (by simp [hl]; omega)

/-- **The closing ratios lie in the subfield**, at the first two legs. -/
theorem firstClosingRatios_subset {F : Subfield ℂ} (conjF : ∀ z ∈ F, conj z ∈ F)
    (genF : ∀ n, ∀ g ∈ Gen n, ∀ l : List A, l.length = n → g l ∈ F) :
    ∀ r ∈ firstClosingRatios Gen, (r : ℂ) ∈ F :=
  fun r hr => closingRatios_subset conjF genF r (firstClosingRatios_subset_closingRatios hr)

/-- **The closing ratios** (the step before Theorem 30.3). Let `Gen` be a signature set on a
finite set, closed under conjugate mirror images. Then the conjugate mirror image of a gadget
value is a gadget value. If moreover the gadget values with four legs lie on finitely many
lines, then the closing ratios of the nonzero gadget values with at least two legs form a finite
set; and if the entries of the members lie in a subfield `F` of `ℂ` closed under complex
conjugation, this set lies in `F`. -/
theorem closingRatios_step (hconj : ConjReflectClosed Gen) :
    (∀ {n : ℕ} {f : List A → ℂ}, Gadget Gen n f → Gadget Gen n (conjReflect f)) ∧
    ((projectiveRay ℂ '' gadgetArrays Gen 4).Finite →
      (firstClosingRatios Gen).Finite ∧
      ∀ F : Subfield ℂ, (∀ z ∈ F, conj z ∈ F) →
        (∀ n, ∀ g ∈ Gen n, ∀ l : List A, l.length = n → g l ∈ F) →
          ∀ r ∈ firstClosingRatios Gen, (r : ℂ) ∈ F) :=
  ⟨fun hf => hf.conjReflect hconj, fun h4 =>
    ⟨firstClosingRatios_finite hconj h4, fun _ conjF genF => firstClosingRatios_subset conjF genF⟩⟩

end SymPlGH.Paper.Standalone
