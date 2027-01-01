module

public import SymPlGH.Paper.Section17Entries
public import SymPlGH.Paper.Section17EntriesEven
public import SymPlGH.Paper.Section17SlotFormCut
public import SymPlGH.Paper.Section17EntriesQCut
public import SymPlGH.Paper.Section17EntriesQForm

/-!
# Lemma 17.27

The printed Lemma 17.27, on every summand. At the cut (`entries_printed_at_cut`): for matrix summands
(multiplicity one on the corners of `A`), with even matrix units or with a parity, the face entries carry the data of
the proof (`EntriesInternals`) and its printed conclusions (`EntriesInternals.Printed`): every array has slot form on
the printed slots, pinned by the isometric frames of the gauge, and the closed diagram, with the face labels of its
regions, is a program on slots, carried out on arcs by `strandValueProgram`; for Clifford summands (type Q) the face
entries carry the data of `EntriesInternalsQ` and its printed conclusions (`EntriesInternalsQ.Printed`): every array
has slot form on the printed slots of the strands of its words with their bits, and the entry is one sum of a quadratic
phase over an affine space over `𝔽₂` times a program on slots, carried out on arcs. For an ordinary lift
(`entries_printed`): face entries `E`, the program of the entries computing `F_b(z)` for every nonempty connected
planar graph, tuple and face label, the entry program computing `F(z)`, and one of the two sets of data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon SymPlGH.Evaluation.Parity

section Cut

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

/-- **Lemma 17.27 at the cut, on every summand**: on matrix summands the face entries carry the data of the proof
and its printed conclusions; on Clifford summands they carry the data of the proof for Clifford summands and its
printed conclusions. -/
theorem entries_printed_at_cut [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) :
    (I.μ = 1 → ∃ (E : FaceEntries P) (D : EntriesInternals E), D.Printed) ∧
      (I.μ ≠ 1 → ∃ (E : FaceEntries P) (D : EntriesInternalsQ E), D.Printed) :=
  ⟨entries_matrix_parity T I, fun hμ => by
    obtain ⟨E, ⟨D⟩⟩ := entriesInternalsQ_at_cut T I hμ
    exact ⟨E, D, D.printed⟩⟩

end Cut

/-- **Lemma 17.27**: for an ordinary lift with unit scale and unit core diagonal, of order at least two, of finite
raw type and with a nonzero odd moment, there are face entries `E` such that for every nonempty connected planar graph
`G`, every tuple `z` and every face label `b` the program `E.faceProgram` computes `F_b(z)` and the entry program
computes `F(z)`, the record entry of `G` at `z`; and `E` carries either the data of the proof on matrix summands with
the printed conclusions (slot form of every array, the closed diagram a program on slots carried out on arcs) or the
data of the proof on Clifford summands with the printed conclusions (slot form of every array on the slots with their
bits, the closed diagram one quadratic phase sum times a program on slots carried out on arcs). -/
theorem entries_printed {q : ℕ} (P : Presentation q)
    (L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1) (horder : 2 ≤ L.order)
    (hfrt : SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P)) (hodd : ∃ a n, Odd n ∧ liftMoment L a n ≠ 0) :
    ∃ E : FaceEntries P,
      (∀ (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (b : E.Λ),
        E.eval.L.complexEmbedding (E.faceProgram.run ((G, List.ofFn z), E.eJ b)) = E.face G z b) ∧
      (∀ (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d),
        E.eval.L.complexEmbedding (E.eval.entry.run (G, List.ofFn z)) = E.mean G z) ∧
      ((∃ D : EntriesInternals E, D.Printed) ∨ ∃ D : EntriesInternalsQ E, D.Printed) := by
  let Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y) :=
    L
  obtain ⟨r₀, hr₀, hrh₀, hW₀⟩ := exists_refResidue Lf hodd
  have : NeZero Lf.period := ⟨Lf.toPeriodicLift.period_pos.ne'⟩
  obtain ⟨T, ⟨I⟩⟩ := SymPlGH.Assembly.OuterJoin.cutInputsEveryAll_fermion P Lf hdiag hscale hfrt hr₀ hrh₀ hW₀ horder
  by_cases hμ : I.μ = 1
  · obtain ⟨E, D, hD⟩ := (entries_printed_at_cut T I).1 hμ
    exact ⟨E, E.faceProgram_run, E.entry_run_mean, Or.inl ⟨D, hD⟩⟩
  · obtain ⟨E, D, hD⟩ := (entries_printed_at_cut T I).2 hμ
    exact ⟨E, E.faceProgram_run, E.entry_run_mean, Or.inr ⟨D, hD⟩⟩

end SymPlGH.Paper.Section17
