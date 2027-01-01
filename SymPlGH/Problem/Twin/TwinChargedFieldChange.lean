module

public import SymPlGH.Problem.CoefficientFieldEmbedding
public import SymPlGH.Problem.Twin.TwinChargedQuotient

/-!
# Exact coefficient changes for normalized twin charts

Unit-diagonal quotients retain their class labels and have no new
proportional rows after a field embedding. Each charged table uses
the same graph colours and its coefficients are mapped entrywise.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.TwinSplitDatum

open PlanarCounting.Statement
open scoped Matrix

variable {q m : ℕ} {P : Presentation q} (D : TwinSplitDatum P m)
variable (G : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] G.K)

theorem mappedQuotient_reduced (c d : Fin m)
    (proportional : RowProportional (D.quotient.map φ.toRingHom) c d) : c = d := by
  obtain ⟨scale, live, read⟩ := proportional
  have pivot : φ (D.quotient.table c d) = scale := by
    have this := read d
    change φ (D.quotient.table c d) = scale * φ (D.quotient.table d d) at this
    simpa only [D.quotient_diagonal_one, map_one, mul_one] using this
  apply D.quotient_reduced c d
  refine ⟨D.quotient.table c d, ?_, fun j => φ.injective ?_⟩
  · intro zero
    apply live
    rw [← pivot, zero, map_zero]
  · rw [map_mul, show φ.toRingHom (D.quotient.table c d) = scale from pivot]
    exact read j

/-- Keep the normalized quotient and class numbering in the new field. -/
def mapField : TwinSplitDatum (P.mapField G φ) m where
  classOf := D.classOf
  classOf_surjective := D.classOf_surjective
  amplitude := φ ∘ D.amplitude
  amplitude_ne_zero i := (map_ne_zero φ).mpr (D.amplitude_ne_zero i)
  quotient := D.quotient.map φ.toRingHom
  quotient_reduced := D.mappedQuotient_reduced G φ
  quotient_diagonal_one c := by
    change φ (D.quotient.table c c) = 1
    rw [D.quotient_diagonal_one, map_one]
  factorization i j := by
    change φ (P.interaction.table i j) =
      φ (D.amplitude i) * φ (D.amplitude j) * φ (D.quotient.table (D.classOf i) (D.classOf j))
    rw [D.factorization, map_mul, map_mul]

/-- Charged edges commute with a change of field. -/
@[simp]
theorem mapField_chargedEdge (t : ℕ) (A : Matrix (Fin m) (Fin m) P.field.K) :
    (D.mapField G φ).chargedEdge t (A.map φ) = (D.chargedEdge t A).map φ := by
  ext i j
  change (φ (D.amplitude i) / φ (D.amplitude j)) * φ (A (D.classOf i) (D.classOf j)) /
    (t : G.K) = φ ((D.amplitude i / D.amplitude j) * A (D.classOf i) (D.classOf j) / (t : P.field.K))
  simp only [map_div₀, map_mul, map_natCast]

end SymPlGH.GHStatement.TwinSplitDatum
