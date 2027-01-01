module

public import SymPlGH.Paper.Section17FamilyLemma
public import SymPlGH.Paper.Section17FamilySchemeMatrixPin
public import SymPlGH.Paper.Section17FamilySchemeCliffordPin

/-!
# Lemma 17.26 (Support), as printed

`lastWitness_isSupportWitness_avg_full`: for an ordinary lift with unit scale and unit core diagonal, of order at least
two, of finite type and with a nonzero moment at an odd degree, the face entries `E` of Lemma 17.24, with every clause
of that lemma (the family of fibre readings, its finitely many rays, the value identity of Theorem 17.23
`ι(Z(G)) = c(G) · Σ_z F(z)`, membership of the table, the mean tables, the loop average and the row tests), with
`F(z)` the mean over the face labels of the entries `F_b(z)`, and a polynomial-time program that computes, for every
nonempty connected planar graph `G`, a witness set of the support of `F` in the sense of Section 12 (unary arity
markers and supported rows with the common-prefix property).
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17Family

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs SymPlGH.Evaluation.Frames
  SymPlGH.Paper.LabelTables SymPlGH.Paper.Section17

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Face entries read at the diagram of Lemma 17.22, for the lift** `Lf`: at an odd residue `r₀ < period` with a
nonzero moment, there are tags `T` and a physical record field `R` such that `E` is read at the diagram of
Lemma 17.22 at `T` and `R` (`DiagramPin`: the record field, the embedding of the coefficients, the factor `c(G)` and the
tagged closed diagram `compiledExprOf (physRoles T R) … (physCode G)` of every input), and the expression of its face
entries is a labelled form of that diagram (`DiagramPinRef` or `DiagramPinQ`). -/
def DiagramRead {q : ℕ} {P : Presentation q}
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (hscale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) (E : FaceEntries P) : Prop :=
  ∃ (r₀ : ℕ) (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)
    (T : PhysTagsC Lf hdiag hscale frt hr₀ hrh₀ hW₀) (extra : Finset ℂ) (R : PhysRecordField P (physCover T extra)),
    DiagramPin T R E ∧
      (DiagramPinRef T R E ∨ haveI : NeZero Lf.period := ⟨Lf.toPeriodicLift.period_pos.ne'⟩; DiagramPinQ T R E)

/-- **Lemma 17.24 (Family), read at the diagram of Lemma 17.22**: the face entries of `lemma_17_24`, with every clause
of that lemma, are read at the diagram of Lemma 17.22 (`DiagramRead`). -/
theorem lemma_17_24_diagram {q : ℕ} (P : Presentation q)
    (L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1) (horder : 2 ≤ L.order)
    (hfrt : SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P)) (hodd : ∃ a n, Odd n ∧ liftMoment L a n ≠ 0) :
    ∃ E : FaceEntries P, FamilyScheme E ∧ DiagramRead L hdiag hscale hfrt E := by
  let Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y) :=
    L
  obtain ⟨r₀, hr₀, hrh₀, hW₀⟩ := exists_refResidue Lf hodd
  have : NeZero Lf.period := ⟨Lf.toPeriodicLift.period_pos.ne'⟩
  obtain ⟨T, I, hW⟩ := cutInputsEveryAll_weightsAll P Lf hdiag hscale hfrt hr₀ hrh₀ hW₀ horder
  by_cases hμ : I.μ = 1
  · obtain ⟨E, hE, extra, R, hP, hQ⟩ := familyScheme_matrix_pin T I hW hμ
    exact ⟨E, hE, r₀, hr₀, hrh₀, hW₀, T, extra, R, hP, Or.inl hQ⟩
  · obtain ⟨E, hE, extra, R, hP, hQ⟩ := familyScheme_clifford_pin T I hW hμ
    exact ⟨E, hE, r₀, hr₀, hrh₀, hW₀, T, extra, R, hP, Or.inr hQ⟩

/-- **Lemma 17.26 (Support)**, as printed: for an ordinary lift with unit scale and unit core diagonal, of order at
least two, of finite type and with a nonzero odd moment, there are face entries `E` whose table `F` is that of
Theorem 17.23 and Lemma 17.24: the family of `E` is the family of fibre readings of a code fibre `C` (with finitely
many rays of diagrams at every boundary), the family of the fibre mean scheme, with finitely many rays at every number
of positions; `ι(Z(G)) = c(G) · ∑_z F(z)` for every nonempty connected planar graph `G`; the table of `G` is zero or a
nonzero multiple of a member of the family; the mean tables lie in the family; the loop average holds at every label;
the tables of the tests at the rows lie in the scaled family (`RowTests`); `E` is read at the diagram of Lemma 17.22
(`DiagramRead`: its record field, coefficient embedding, factor `c(G)` and tagged diagram are those of the physical
tables, the diagram of `G` being `compiledExprOf (physRoles T R) … (physCode G)`); and `F(z)` is the mean over the face labels
of the entries `F_b(z)`. And a program `W`, polynomial-time, the support witness of the face entries, returns for
every nonempty connected planar graph `G` a witness set of the support of `F`, in the sense of Section 12. -/
theorem lastWitness_isSupportWitness_avg_full {q : ℕ} (P : Presentation q)
    (L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1) (horder : 2 ≤ L.order)
    (hfrt : SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P)) (hodd : ∃ a n, Odd n ∧ liftMoment L a n ≠ 0) :
    ∃ (E : FaceEntries P) (ι : Type) (F : Alphabet (Option ι)) (J₀ : Type) (_ : Fintype J₀) (_ : DecidableEq J₀)
      (line neutral evenSort : Option ι → Prop) (reader : ∀ W : Word (Option ι), Set (Mat F.dim W W))
      (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (Dp : ℕ) (C : CodeFibre Φ Dp)
      (O : CodeOps F) (hO : OpsLiteral C O) (e : Fin E.eval.d ≃ Fin Dp) (x₀ : J₀)
      (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite),
      E.eval.family =
          readingFamily C (E.eval.L.toMatrixValuePresentation E.eval.d) E.eval.L.complexEmbedding e x₀ O hO ∧
        (∀ n, ((fibreMeanScheme C (E.eval.L.toMatrixValuePresentation E.eval.d) E.eval.L.complexEmbedding e x₀ hO
            finite).family (E.eval.L.toMatrixValuePresentation E.eval.d) E.eval.L.complexEmbedding).functions n =
          (readingFamily C (E.eval.L.toMatrixValuePresentation E.eval.d) E.eval.L.complexEmbedding e x₀ O
            hO).functions n) ∧
        (∀ n, (projectiveRay (E.eval.L.toMatrixValuePresentation E.eval.d).K ''
          (readingFamily C (E.eval.L.toMatrixValuePresentation E.eval.d) E.eval.L.complexEmbedding e x₀ O
            hO).functions n).Finite) ∧
        (∀ G : NonemptyConnectedPublicGraphInput, E.eval.ι (value P G.val.val) =
          E.eval.scalar G * ∑ z, E.eval.tables.record (E.eval.expr G) z) ∧
        (∀ G : NonemptyConnectedPublicGraphInput, E.eval.ι (value P G.val.val) =
          E.eval.scalar G * ∑ z, E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G) z) ∧
        (∀ G : NonemptyConnectedPublicGraphInput,
          E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G) = 0 ∨
          E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G) ∈
            (readingFamily C (E.eval.L.toMatrixValuePresentation E.eval.d) E.eval.L.complexEmbedding e x₀ O
              hO).scaled.functions (tagCount (E.eval.expr G))) ∧
        (∀ n, (generated (E.eval.L.toMatrixValuePresentation E.eval.d)
            ((fibreMeanScheme C (E.eval.L.toMatrixValuePresentation E.eval.d) E.eval.L.complexEmbedding e x₀ hO
              finite).meanTables (E.eval.L.toMatrixValuePresentation E.eval.d) E.eval.L.complexEmbedding
              (fun x => fibreRead C e x))).functions n ⊆
          (readingFamily C (E.eval.L.toMatrixValuePresentation E.eval.d) E.eval.L.complexEmbedding e x₀ O
            hO).functions n) ∧
        LoopAverageAll C ∧ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.RowTests E ∧
        DiagramRead L hdiag hscale hfrt E ∧
        (∀ (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d),
          E.eval.L.complexEmbedding (E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G) z) = E.mean G z) ∧
        ∃ W : Program NonemptyConnectedPublicGraphInput (List Unit × List (List (Fin E.eval.d)))
            nonemptyConnectedPublicGraphBits (physicalTypeSearchSourceEncoding E.eval.d),
          PolytimeComputable nonemptyConnectedPublicGraphBits (physicalTypeSearchSourceEncoding E.eval.d) W.run ∧
          (∀ G : NonemptyConnectedPublicGraphInput,
            IsSupportWitness E.eval.L (E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G)) (W.run G)) ∧
          W = E.eval.witness := by
  obtain ⟨E, hE, hD⟩ := lemma_17_24_diagram P L hscale hdiag horder hfrt hodd
  obtain ⟨ι, F, J₀, i₁, i₂, line, neutral, evenSort, reader, Φ, Dp, C, O, hO, e, x₀, finite, hfam, hL, hLall, hRT⟩ :=
    hE
  refine ⟨E, ι, F, J₀, i₁, i₂, line, neutral, evenSort, reader, Φ, Dp, C, O, hO, e, x₀, finite, hfam,
    fun n => fibreMeanScheme_functions C _ _ e x₀ hO finite n, fun n => readingFamily_rays_finite hO finite n,
    fun G => ?_, fun G => ?_, fun G => ?_, fun n => fibreMeanFamily_le C _ _ e x₀ hO finite hL n, hLall, hRT, hD,
    E.record_eq_mean, E.eval.witness, E.eval.witness.polytime, E.eval.witness_sound, rfl⟩
  · rw [TypedRecordTables.record_sum]
    exact E.eval.value_eq G
  · rw [E.eval.tables.tupleRecord_sum E.eval.hr]
    exact E.eval.value_eq G
  · rw [← hfam]
    exact E.eval.member G

end SymPlGH.Paper.Section17Family
