module

public import SymPlGH.FiniteType.OrdinaryEncoding
public import SymPlGH.FiniteType.Sheet

/-!
# The boundary criterion for sheets

Section 7 for an edge problem that is a periodic
lift in its own mode (`EdgeProblem.IsSheet`), with the full period `h`
read off the lift (`PeriodicLift.period`).

* Ordinary sheets: both plane constructions, Lemmas 7.6 and 7.9, are proved
  (`ordinaryEncoding_of_lift`, `ordinaryReadings_of_lift`), so FRT is
  equivalent to flatness of the connected two-mark tables with both
  marks of degree exactly `h`, with the bound of Corollary 7.12 at every
  arity.
* Sorted sheets: the same conclusion from the two sorted constructions,
  stated as the proposition `EdgeProblem.SortedRemaining`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Assembly

open SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement

/-- The full period of a sheet, read off a chosen lift. -/
def EdgeProblem.sheetPeriod : (S : EdgeProblem) → S.IsSheet → ℕ
  | .ordinary _, h => (Classical.choice h).period
  | .sorted _ _, h => (Classical.choice h).period
/-- The sheet period is positive. -/
theorem EdgeProblem.sheetPeriod_pos : (S : EdgeProblem) → (h : S.IsSheet) → 0 < S.sheetPeriod h
  | .ordinary _, h => (Classical.choice h).toPeriodicLift.period_pos
  | .sorted _ _, h => (Classical.choice h).period_pos


/-- The remaining plane constructions, in sorted mode only. -/
def EdgeProblem.SortedRemaining : (S : EdgeProblem) → S.IsSheet → Prop
  | .ordinary _, _ => True
  | .sorted F B, h => SortedEncoding (Matrix.of B) (EdgeProblem.sheetPeriod (.sorted F B) h) ∧
      SortedReadings (Matrix.of B) (EdgeProblem.sheetPeriod (.sorted F B) h) F.complexEmbedding

/-- **Both plane constructions for an ordinary sheet** (for Corollary 7.12). -/
theorem EdgeProblem.neutralConstructions_ordinary {q : ℕ} (P : Presentation q)
    (h : (EdgeProblem.ordinary P).IsSheet) :
    (EdgeProblem.ordinary P).NeutralConstructions ((EdgeProblem.ordinary P).sheetPeriod h) :=
  ⟨ordinaryEncoding_of_lift (Classical.choice h), ordinaryReadings_of_lift (Classical.choice h)⟩

/-- A sheet edge problem has neutral constructions. -/
theorem EdgeProblem.neutralConstructions_of_sheet (S : EdgeProblem) (h : S.IsSheet)
    (remaining : S.SortedRemaining h) : S.NeutralConstructions (S.sheetPeriod h) := by
  cases S with
  | ordinary P => exact EdgeProblem.neutralConstructions_ordinary P h
  | sorted F B => exact remaining

/-- **The boundary criterion for a sheet** (Section 7): FRT of the
physical edge holds exactly when its tables at two connected, cofacial,
distinct marks of the chosen shore, both of degree exactly the full
period, are flat. In ordinary mode there is no remaining hypothesis. -/
theorem EdgeProblem.frt_iff_exactFlat_of_sheet (S : EdgeProblem)
    (nonempty : match S with
      | .ordinary (q := q) _ => 0 < q
      | .sorted (l := l) _ _ => 0 < l)
    (h : S.IsSheet) (remaining : S.SortedRemaining h) :
    S.FRT ↔ S.ExactFlat (S.sheetPeriod h) :=
  S.frt_iff_exactFlat (S.sheetPeriod h) nonempty (S.neutralConstructions_of_sheet h remaining)

/-- **The closed criterion for ordinary sheets.** -/
theorem EdgeProblem.ordinary_frt_iff_exactFlat {q : ℕ} (P : Presentation q)
    (h : (EdgeProblem.ordinary P).IsSheet) (hq : 0 < q) :
    (EdgeProblem.ordinary P).FRT ↔
      (EdgeProblem.ordinary P).ExactFlat ((EdgeProblem.ordinary P).sheetPeriod h) :=
  EdgeProblem.frt_iff_exactFlat_of_sheet _ hq h trivial

/-- **The bound of Corollary 7.12 for ordinary sheets**: under exact flatness
there are at most `h^m * wordBound q l (h m)` rays at `m` distinct marks,
`l` the number of roots of unity in the coefficient field. -/
theorem EdgeProblem.ordinary_bound_of_exactFlat {q : ℕ} (P : Presentation q)
    (h : (EdgeProblem.ordinary P).IsSheet) (hq : 0 < q)
    (flat : (EdgeProblem.ordinary P).ExactFlat ((EdgeProblem.ordinary P).sheetPeriod h)) :
    ∀ m, (SymPlGH.projectiveRay P.field.K ''
        ordinaryMarkedTensors (Matrix.of P.interaction.table) m).ncard ≤
      ((EdgeProblem.ordinary P).sheetPeriod h) ^ m *
        wordBound q ({z : P.field.K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set P.field.K).ncard
          (((EdgeProblem.ordinary P).sheetPeriod h) * m) := by
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hc := EdgeProblem.neutralConstructions_ordinary P h
  have key := ordinaryFRT_of_exactFlat (Matrix.of P.interaction.table)
    ((EdgeProblem.ordinary P).sheetPeriod h) P.field.complexEmbedding hc.1 hc.2 flat
  simpa only [Fintype.card_fin] using key.2

end SymPlGH.Assembly
