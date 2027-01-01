module

public import SymPlGH.Problem.CommonPresentationField

/-!
# Exact adjunction of the imaginary unit and finite coefficients

The imaginary unit has an algebraic preimage in the chosen complex
embedding. Adjoining that element and the other fixed coefficients,
along with their conjugates, gives one field for all complex samples.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical

/-- The chosen embedding sends some algebraic element to the
specified imaginary unit. -/
theorem exists_qbarImaginaryUnit : ∃ i : Qbar, qbarComplexEmbedding i = Complex.I := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) zero_lt_two
  have embedPower : qbarComplexEmbedding z ^ 2 = (-1 : ℂ) := by
    rw [← map_pow, hz, map_neg, map_one]
  have iPower : Complex.I ^ 2 = (-1 : ℂ) := by
    rw [pow_two, Complex.I_mul_I]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (embedPower.trans iPower.symm) with h | h
  · exact ⟨z, h⟩
  · refine ⟨-z, ?_⟩
    rw [map_neg, h, neg_neg]

end SymPlGH.GHStatement

namespace PlanarCounting.Statement.ExactFieldPresentation

open SymPlGH.GHStatement
open SymPlGH.Statement (conjugateClosedQbarField_mem)
open scoped Classical

/-- One common exact field contains the original coefficients, the
specified finite list, and the complex sampling constant. -/
theorem exists_conjugateFieldWithImaginaryUnit
    (F : ExactFieldPresentation) (extra : Finset Qbar) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K)
      (conj : G.K →+* G.K) (i : G.K),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (∀ z, G.complexEmbedding (conj z) = star (G.complexEmbedding z)) ∧
      G.complexEmbedding i = Complex.I ∧
      ∀ z ∈ extra, ∃ a : G.K, G.intoQbar a = z := by
  obtain ⟨imaginary, read⟩ := exists_qbarImaginaryUnit
  let constants := F.extensionConstants ∪ insert imaginary extra
  let G := conjugateClosedExactField constants
  let φ := F.intoGenerated constants Finset.subset_union_left
  have iMem : imaginary ∈ constants :=
    Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  let i : G.K := ⟨imaginary, conjugateClosedQbarField_mem constants imaginary iMem⟩
  exact ⟨G, φ, conjugateClosedExactFieldConj constants, i, (fun _ => rfl),
    conjugateClosedExactFieldConj_complex constants, read, fun z hz =>
      ⟨⟨z, conjugateClosedQbarField_mem constants z
        (Finset.mem_union_right _ (Finset.mem_insert_of_mem hz))⟩, rfl⟩⟩

end PlanarCounting.Statement.ExactFieldPresentation
