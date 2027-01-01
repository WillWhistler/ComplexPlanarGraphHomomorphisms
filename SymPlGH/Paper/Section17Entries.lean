module

public import SymPlGH.Assembly.SolutionOpenWired
public import SymPlGH.Evaluation.Ordinary.Record.RecordsFromCutGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutKeySumsProof

/-!
# Lemma 17.27: the entries

Lemma 17.27 on every summand. At the cut, every summand type is covered by one statement (`entries_at_cut`): blocks
of type M with multiplicity one and even matrix units (the program on slots and arcs), blocks of type M with matrix
units of any parity (the signs of the exchanges), and the Clifford summands, the blocks of type Q (one sum of a
quadratic phase over an affine space over `𝔽₂`). Each gives face entries (`FaceEntries`): a typed record evaluation
with the face labels, the entry `F_b(z)` at every face label `b` (`FaceEntries.face`: the value at `b`, in the outer
face, of the labelled evaluation of the closed expression of the input with the blocks at the tuple `z`), one
polynomial-time program computing `F_b(z)` for every input, tuple and face label, and the record entry
`F(z) = |Λ|⁻¹ Σ_b F_b(z)` (`FaceEntries.mean`), computed by the entry program of the evaluation (`entries`). Every
class size `t ≥ 1` is allowed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord

/-- **Lemma 17.27 at the cut, on every summand**: for every presentation of the normal form with record tags and the
inputs at the cut, whatever the blocks (type M with even matrix units, type M with matrix units of any parity, or the
Clifford summands of type Q), the physical record tables have face entries. -/
theorem entries_at_cut {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} :
    Ribbon.CutAssemblyFaceStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
      (hrh₀ := hrh₀) (hW₀ := hW₀) :=
  Ribbon.cutAssemblyFaceStatement (Ribbon.cutAssemblyQFaceExists_of Ribbon.cutQDataExists_split)
    (Ribbon.cutAssemblyOddFaceExists Ribbon.cutKeySumsExists)

/-- **Lemma 17.27 (Entries)**: for an ordinary lift with unit scale and unit core diagonal, of order at least two, of
finite raw type and with a nonzero odd moment (every class size `t ≥ 1`), there are face entries `E`: for every
nonempty connected planar graph `G`, every tuple `z` and every face label `b`, the polynomial-time program
`E.faceProgram` computes the entry `F_b(z)` (`E.face G z b`), and the entry program of the typed record evaluation
computes `F(z) = |Λ|⁻¹ Σ_b F_b(z)` (`E.mean G z`), the record entry of `G` at `z`; on every summand
(`entries_at_cut`). -/
theorem entries_core {q : ℕ} (P : Presentation q)
    (L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1) (horder : 2 ≤ L.order)
    (hfrt : SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P)) (hodd : ∃ a n, Odd n ∧ liftMoment L a n ≠ 0) :
    ∃ E : FaceEntries P,
      (∀ (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (b : E.Λ),
        E.eval.L.complexEmbedding (E.faceProgram.run ((G, List.ofFn z), E.eJ b)) = E.face G z b) ∧
      (∀ (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d),
        E.eval.L.complexEmbedding (E.eval.entry.run (G, List.ofFn z)) = E.mean G z) ∧
      (∀ (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d),
        E.eval.L.complexEmbedding (E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G) z) = E.mean G z) := by
  let Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y) :=
    L
  obtain ⟨r₀, hr₀, hrh₀, hW₀⟩ := exists_refResidue Lf hodd
  have : NeZero Lf.period := ⟨Lf.toPeriodicLift.period_pos.ne'⟩
  obtain ⟨T, ⟨I⟩⟩ := SymPlGH.Assembly.OuterJoin.cutInputsEveryAll_fermion P Lf hdiag hscale hfrt hr₀ hrh₀ hW₀ horder
  obtain ⟨E⟩ := entries_at_cut T I
  exact ⟨E, E.faceProgram_run, E.entry_run_mean, E.record_eq_mean⟩

end SymPlGH.Paper.Section17
