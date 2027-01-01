module

public import SymPlGH.FiniteType.SortedEncoding
public import SymPlGH.FiniteType.SheetCriterion

/-!
# The boundary criterion for every sheet

Section 7 for an edge problem that is a periodic
lift in its own mode (`EdgeProblem.IsSheet`), with the full period `h`
read off the lift (`PeriodicLift.period`), now also in sorted mode with
the row shore as the chosen shore: both plane constructions of Lemma 7.6 are proved (`sortedEncoding_of_lift`,
`sortedReadings_of_lift`), so
`EdgeProblem.SortedRemaining` holds for every sheet and the criterion
`FRT ↔ ExactFlat h` holds with no remaining hypothesis, with the bound of
Corollary 7.12 at every arity and every boundary word of shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Assembly

open SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement

/-- A periodic lift has a nonempty row shore: its classes have a common
positive size (Section 2). -/
theorem PeriodicLift.rows_pos {l r : ℕ} {D : Fin l → Fin r → ℂ} (P : PeriodicLift D) : 0 < l := by
  have h := P.row_card ⟨0, P.order_pos⟩
  have hc : 0 < Fintype.card {x // P.rowClass x = ⟨0, P.order_pos⟩} := h ▸ P.rowSize_pos
  obtain ⟨⟨x, _⟩⟩ := Fintype.card_pos_iff.mp hc
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt

/-- **Both sorted plane constructions for every sheet** (for Corollary 7.12). -/
theorem EdgeProblem.sortedRemaining (S : EdgeProblem) (h : S.IsSheet) : S.SortedRemaining h := by
  cases S with
  | ordinary P => trivial
  | sorted F B => exact ⟨sortedEncoding_of_lift (Classical.choice h),
      sortedReadings_of_lift (Classical.choice h)⟩

/-- **Both plane constructions of Section 7 for every sheet.** -/
theorem EdgeProblem.neutralConstructions_sheet (S : EdgeProblem) (h : S.IsSheet) :
    S.NeutralConstructions (S.sheetPeriod h) :=
  S.neutralConstructions_of_sheet h (S.sortedRemaining h)

/-- **The boundary criterion for a sheet** (for Theorem 41.3), in either
mode, with no remaining hypothesis: FRT of the physical edge holds
exactly when its tables at two connected, cofacial, distinct marks of
the chosen shore (the row shore in sorted mode), both of degree exactly
the full period, are flat. -/
theorem EdgeProblem.frt_iff_exactFlat_sheet (S : EdgeProblem)
    (nonempty : match S with
      | .ordinary (q := q) _ => 0 < q
      | .sorted (l := l) _ _ => 0 < l)
    (h : S.IsSheet) :
    S.FRT ↔ S.ExactFlat (S.sheetPeriod h) :=
  S.frt_iff_exactFlat_of_sheet nonempty h (S.sortedRemaining h)

/-- **The boundary criterion for every sheet, closed** (for Theorem 41.3):
`IsSheet` alone. -/
theorem EdgeProblem.frt_iff_exactFlat_isSheet (S : EdgeProblem) (h : S.IsSheet) :
    S.FRT ↔ S.ExactFlat (S.sheetPeriod h) := by
  cases S with
  | ordinary P =>
    exact EdgeProblem.frt_iff_exactFlat_sheet (.ordinary P)
      (Classical.choice h).toPeriodicLift.rows_pos h
  | sorted F B =>
    exact EdgeProblem.frt_iff_exactFlat_sheet (.sorted F B) (Classical.choice h).rows_pos h

/-- **The closed criterion for sorted sheets.** -/
theorem EdgeProblem.sorted_frt_iff_exactFlat {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (h : (EdgeProblem.sorted F B).IsSheet) :
    (EdgeProblem.sorted F B).FRT ↔
      (EdgeProblem.sorted F B).ExactFlat ((EdgeProblem.sorted F B).sheetPeriod h) :=
  EdgeProblem.frt_iff_exactFlat_isSheet _ h

/-- **The bound of Corollary 7.12 for sorted sheets**: under exact flatness
there are at most `h^m * wordBound l n (h m)` rays at `m` distinct marks
of any shores, `l` the number of row colours and `n` the number of roots
of unity in the coefficient field. -/
theorem EdgeProblem.sorted_bound_of_exactFlat {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (h : (EdgeProblem.sorted F B).IsSheet)
    (flat : (EdgeProblem.sorted F B).ExactFlat ((EdgeProblem.sorted F B).sheetPeriod h)) :
    ∀ m (word : Fin m → Fin 2),
      (SymPlGH.projectiveRay F.K '' sortedMarkedTensors (Matrix.of B) word).ncard ≤
        ((EdgeProblem.sorted F B).sheetPeriod h) ^ m *
          wordBound l ({z : F.K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set F.K).ncard
            (((EdgeProblem.sorted F B).sheetPeriod h) * m) := by
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField F
  have : Nonempty (Fin l) := ⟨⟨0, (Classical.choice h).rows_pos⟩⟩
  have hc := EdgeProblem.neutralConstructions_sheet (EdgeProblem.sorted F B) h
  have key := sortedFRT_of_exactFlat (Matrix.of B)
    ((EdgeProblem.sorted F B).sheetPeriod h) F.complexEmbedding hc.1 hc.2 flat
  simpa only [Fintype.card_fin] using key.2

end SymPlGH.Assembly
