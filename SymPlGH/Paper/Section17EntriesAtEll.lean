module

public import SymPlGH.Paper.Section17AtEllPrinted
public import SymPlGH.Paper.Section17AnyPeriodSupportAtR0
public import SymPlGH.Paper.Section17FamilyEntriesMatrix
public import SymPlGH.Paper.Section17FamilyEntriesClifford
public import SymPlGH.Paper.Section17LoopWeightsInputsEvery

/-!
# Lemma 17.27 (Entries) at the period `ℓ`, for the table of Theorem 17.23 and Lemma 17.24

For a period `ℓ` of the choice and an odd `r₀ < ℓ` with a nonzero moment (the standing hypotheses of Section 17), the
face entries of Lemma 17.24, read at the diagram of Lemma 17.22 of the records of the palette of the calculus of the
problem at `ℓ`, at the reference `r₀` (`DiagramReadAt` at the lift with the full period `ℓ`), are the face entries of
Lemma 17.27: for every nonempty connected planar graph, every tuple `z` and every face label `b` the program of the
face entries computes `F_b(z)` and the entry program computes `F(z)`; every array has slot form and the closed diagram
is a program on slots carried out on arcs, and for Clifford summands the entry is one sum of a quadratic phase over an
affine space over `𝔽₂` times such a program (`lemma_17_27_printed_at_period`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AtEllPrinted

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Paper.Section17 (FamilyScheme EntriesInternals EntriesInternalsQ familyEntries_matrix
  familyEntries_clifford cutInputsEveryAll_weightsAll)
open SymPlGH.Paper.Section17Family (DiagramReadAt)

variable {q : ℕ} (P : Presentation q)
  (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
  (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1) (horder : 2 ≤ L.order)
  (hfrt : SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P)) {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ}
  (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

include horder hr₀ hrh₀ hW₀ in
/-- **Lemma 17.27 (Entries) at the period `ℓ`**, for the table `F` of Theorem 17.23 and Lemma 17.24: there are face
entries `E`, with every clause of Lemma 17.24 (`FamilyScheme`), read at the diagram of Lemma 17.22 of the records of
the palette of the calculus of the problem at `ℓ`, at the reference `r₀` (`DiagramReadAt`), such that for every
nonempty connected planar graph `G`, every tuple `z` and every face label `b` the program `E.faceProgram` computes
`F_b(z)` and the entry program computes `F(z)`; and `E` carries either the data of the proof on matrix summands with
its printed conclusions (every array has slot form on the printed slots, and the closed diagram, with the face labels
of its regions, is a program on slots carried out on arcs) or the data of the proof on Clifford summands with its
printed conclusions (slot form on the slots of the strands with their bits, and the entry one sum of a quadratic phase
over an affine space over `𝔽₂` times a program on slots carried out on arcs). -/
theorem lemma_17_27_printed_at_period :
    ∃ E : FaceEntries P, FamilyScheme E ∧ DiagramReadAt (L.atFullPeriod hℓ) hdiag hscale hfrt r₀ E ∧
      (∀ (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (b : E.Λ),
        E.eval.L.complexEmbedding (E.faceProgram.run ((G, List.ofFn z), E.eJ b)) = E.face G z b) ∧
      (∀ (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d),
        E.eval.L.complexEmbedding (E.eval.entry.run (G, List.ofFn z)) = E.mean G z) ∧
      ((∃ D : EntriesInternals E, D.Printed) ∨ ∃ D : EntriesInternalsQ E, D.Printed) := by
  let Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y) :=
    L.atFullPeriod hℓ
  have hrh : r₀ < Lf.period := ref_lt_atFullPeriod hrh₀
  have : NeZero Lf.period := ⟨Lf.toPeriodicLift.period_pos.ne'⟩
  obtain ⟨T, I, hW⟩ := cutInputsEveryAll_weightsAll P Lf hdiag hscale hfrt hr₀ hrh hW₀ horder
  by_cases hμ : I.μ = 1
  · obtain ⟨E, hE, extra, R, hP, hQ, D, hD⟩ := familyEntries_matrix T I hW hμ
    exact ⟨E, hE, ⟨hr₀, hrh, hW₀, T, extra, R, hP, Or.inl hQ⟩, E.faceProgram_run, E.entry_run_mean,
      Or.inl ⟨D, hD⟩⟩
  · obtain ⟨E, hE, extra, R, hP, hQ, D, hD⟩ := familyEntries_clifford T I hW hμ
    exact ⟨E, hE, ⟨hr₀, hrh, hW₀, T, extra, R, hP, Or.inr hQ⟩, E.faceProgram_run, E.entry_run_mean,
      Or.inr ⟨D, hD⟩⟩

end SymPlGH.Paper.Section17AtEllPrinted
