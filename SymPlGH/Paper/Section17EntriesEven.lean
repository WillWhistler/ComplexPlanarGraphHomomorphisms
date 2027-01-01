module

public import SymPlGH.Paper.Section17EntriesCut
public import SymPlGH.Paper.Section17EntriesForm
public import SymPlGH.Evaluation.Ordinary.Record.RecordsFromCutGauge

/-!
# Lemma 17.27 at the cut: blocks of type M with even matrix units

For every presentation of the normal form with record tags and inputs at the cut whose corners of `A` carry the
multiplicity one and whose matrix units are even, the physical record tables have face entries (the entries `F_b(z)`
at the face labels, computed in polynomial time, and the record entry `F(z)`, their mean) with the printed conclusions
of Lemma 17.27 (`entries_matrix_even`): every array has slot form on the printed slots, pinned by the isometric
frames of the gauge at the cut, and the closed diagram is a program on slots, carried out on arcs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon SymPlGH.Evaluation.Parity

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

/-- **Lemma 17.27 at the cut, blocks of type M with even matrix units**: face entries with the data of the proof
of the lemma (`EntriesInternals`) and its printed conclusions (`EntriesInternals.Printed`). -/
theorem entries_matrix_even [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    (hμ : I.μ = 1) (hπ : ∀ i p, I.upar i p = 0) :
    ∃ (E : FaceEntries P) (D : EntriesInternals E), D.Printed := by
  obtain ⟨E, ⟨D⟩⟩ := exists_entriesInternals_cutAssemblyM cut_gauge_m_exists T I hμ hπ
  exact ⟨E, D, D.printed⟩

end SymPlGH.Paper.Section17
