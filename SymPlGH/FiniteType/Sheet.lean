module

public import SymPlGH.FiniteType.Powers
public import SymPlGH.Assembly.FiniteType

/-!
# The boundary criterion for an edge problem

Section 7 at `EdgeProblem.FRT`
(`SymPlGH/Assembly/FiniteType.lean`). Parallel powers are proved for
every edge (`ordinary_powers`, `sorted_powers`), so the criterion here
takes only the encoding of Lemma 7.6 and the realization of the two
readings, over the coefficient field of the edge with its chosen complex
embedding. The coefficient field is a number field since it is finite
dimensional over `ℚ`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open SymPlGH.Assembly PlanarCounting.Statement

/-- The coefficient field of an exact field presentation is a number field. -/
alias ExactFieldPresentation.numberField := PlanarCounting.Statement.ExactFieldPresentation.numberField

end SymPlGH.FiniteType

namespace SymPlGH.Assembly

open SymPlGH.FiniteType PlanarCounting.Statement

/-- The physical edge of a problem has flat two-mark tables at
connected, cofacial, distinct marks of degree exactly `h` on the chosen
shore (the row shore in sorted mode). -/
def EdgeProblem.ExactFlat : EdgeProblem → ℕ → Prop
  | .ordinary P, h => OrdinaryExactFlat (Matrix.of P.interaction.table) h
  | .sorted _ B, h => SortedExactFlat (Matrix.of B) h

/-- The two plane constructions of Lemma 7.6 for a sheet: the encoding into degree-one words and the realization of
both readings by exact-degree tables. -/
def EdgeProblem.NeutralConstructions : EdgeProblem → ℕ → Prop
  | .ordinary P, h => OrdinaryEncoding (Matrix.of P.interaction.table) h ∧
      OrdinaryReadings (Matrix.of P.interaction.table) h P.field.complexEmbedding
  | .sorted F B, h => SortedEncoding (Matrix.of B) h ∧
      SortedReadings (Matrix.of B) h F.complexEmbedding

/-- Exact flatness is necessary for FRT, for every edge and every `h`. -/
theorem EdgeProblem.exactFlat_of_frt (S : EdgeProblem) (h : ℕ) (frt : S.FRT) :
    S.ExactFlat h := by
  cases S with
  | ordinary P => exact ordinaryExactFlat_of_frt _ h (ordinary_powers _ h) frt
  | sorted F B => exact sortedExactFlat_of_frt _ h (sorted_powers _ h) frt

/-- **The boundary criterion for an edge problem** (Theorem 7.1),
from the two remaining constructions, for a nonempty colour set (row
colour set in sorted mode). -/
theorem EdgeProblem.frt_iff_exactFlat (S : EdgeProblem) (h : ℕ)
    (nonempty : match S with
      | .ordinary (q := q) _ => 0 < q
      | .sorted (l := l) _ _ => 0 < l)
    (constructions : S.NeutralConstructions h) :
    S.FRT ↔ S.ExactFlat h := by
  refine ⟨S.exactFlat_of_frt h, ?_⟩
  cases S with
  | ordinary P =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
    have : Nonempty (Fin _) := ⟨⟨0, nonempty⟩⟩
    exact fun flat =>
      (ordinaryFRT_of_exactFlat _ h _ constructions.1 constructions.2 flat).1
  | sorted F B =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField F
    have : Nonempty (Fin _) := ⟨⟨0, nonempty⟩⟩
    exact fun flat => (sortedFRT_of_exactFlat _ h _ constructions.1 constructions.2 flat).1

end SymPlGH.Assembly
