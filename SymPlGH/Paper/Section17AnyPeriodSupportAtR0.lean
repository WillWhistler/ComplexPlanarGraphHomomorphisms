module

public import SymPlGH.Paper.Section17AnyPeriodCutAtR0
public import SymPlGH.Paper.Section17SupportFull

/-!
# Section 17 at any period, at the reference residue itself: Lemmas 17.24 and 17.26

Lemma 17.24 (Family) read at the diagram of Lemma 17.22, and Lemma 17.26 (Support), for a period `ℓ` of the choice
and the reference `r₀ < ℓ` of the standing hypotheses of Section 17 (sec/17-oddmoment.tex, l.249-275). The face
entries are read at the diagram of Lemma 17.22 of the records at the residue `r₀ mod gcd(ℓ, h)`, which has the
moments of `r₀` (`DiagramReadAt`), and the letters at `ℓ` and the runs at `ℓ` generate the calculus of these records
(`LettersAtIdentified`, `BlocksAtIdentified`; see `Section17AnyPeriodCutAtR0`).

* `DiagramReadAt`: the face entries read at the diagram of Lemma 17.22 at a given reference residue;
  `DiagramReadAt.diagramRead`: such entries are read at the diagram (`DiagramRead`).
* `lemma_17_24_diagram_at`, `lemma_17_24_diagram_at_full`: Lemma 17.24 at the reference `r₀`.
* `lemma_17_26_at_full`: Lemma 17.26 at the period `ℓ` and the reference `r₀`.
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
open SymPlGH.Paper.Section17AnyPeriod (gcdPeriod odd_mod_gcdPeriod mod_gcdPeriod_lt live_mod_gcdPeriod
  LettersAtIdentified BlocksAtIdentified)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Face entries read at the diagram of Lemma 17.22 at the reference residue `r₀`**: as `DiagramRead`, with the
residue given. -/
def DiagramReadAt {q : ℕ} {P : Presentation q}
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (hscale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) (r₀ : ℕ) (E : FaceEntries P) : Prop :=
  ∃ (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)
    (T : PhysTagsC Lf hdiag hscale frt hr₀ hrh₀ hW₀) (extra : Finset ℂ) (R : PhysRecordField P (physCover T extra)),
    DiagramPin T R E ∧
      (DiagramPinRef T R E ∨ haveI : NeZero Lf.period := ⟨Lf.toPeriodicLift.period_pos.ne'⟩; DiagramPinQ T R E)

/-- Face entries read at the diagram at a given residue are read at the diagram. -/
theorem DiagramReadAt.diagramRead {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {hscale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)} {r₀ : ℕ} {E : FaceEntries P}
    (h : DiagramReadAt Lf hdiag hscale frt r₀ E) : DiagramRead Lf hdiag hscale frt E := by
  obtain ⟨hr₀, hrh₀, hW₀, T, extra, R, hP, hQ⟩ := h
  exact ⟨r₀, hr₀, hrh₀, hW₀, T, extra, R, hP, hQ⟩

/-- **Lemma 17.24 (Family), read at the diagram of Lemma 17.22, at the reference `r₀`**: for a period `ℓ` of the
choice and an odd `r₀ < ℓ` with a nonzero moment, the face entries of Lemma 17.24, with every clause of that lemma,
are read at the diagram of the records at `r₀ mod gcd(ℓ, h)`. -/
theorem lemma_17_24_diagram_at {q : ℕ} (P : Presentation q)
    (L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1) (horder : 2 ≤ L.order)
    (hfrt : SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P)) {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ}
    (hr₀ : Odd r₀) (_hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    ∃ E : FaceEntries P, FamilyScheme E ∧ DiagramReadAt L hdiag hscale hfrt (r₀ % gcdPeriod L ℓ) E := by
  let Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y) :=
    L
  have : NeZero Lf.period := ⟨Lf.toPeriodicLift.period_pos.ne'⟩
  obtain ⟨T, I, hW⟩ := cutInputsEveryAll_weightsAll P Lf hdiag hscale hfrt (odd_mod_gcdPeriod hℓ hr₀)
    (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) horder
  by_cases hμ : I.μ = 1
  · obtain ⟨E, hE, extra, R, hP, hQ⟩ := familyScheme_matrix_pin T I hW hμ
    exact ⟨E, hE, odd_mod_gcdPeriod hℓ hr₀, mod_gcdPeriod_lt hℓ r₀, live_mod_gcdPeriod hℓ hW₀, T, extra, R, hP,
      Or.inl hQ⟩
  · obtain ⟨E, hE, extra, R, hP, hQ⟩ := familyScheme_clifford_pin T I hW hμ
    exact ⟨E, hE, odd_mod_gcdPeriod hℓ hr₀, mod_gcdPeriod_lt hℓ r₀, live_mod_gcdPeriod hℓ hW₀, T, extra, R, hP,
      Or.inr hQ⟩

/-- **Lemma 17.24 (Family) at the period `ℓ` and the reference `r₀`**: the letters and runs at `ℓ` generate the
calculus of the records at `r₀ mod gcd(ℓ, h)` (`LettersAtIdentified`, `BlocksAtIdentified`), and the face entries of
Lemma 17.24 are read at the diagram of these records. -/
theorem lemma_17_24_diagram_at_full {q : ℕ} (P : Presentation q)
    (L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1) (horder : 2 ≤ L.order)
    (hfrt : SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P)) {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ}
    (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    LettersAtIdentified L hdiag hscale hfrt hℓ hr₀ hW₀ ∧ BlocksAtIdentified L hdiag hscale hfrt hℓ hr₀ hW₀ ∧
      ∃ E : FaceEntries P, FamilyScheme E ∧ DiagramReadAt L hdiag hscale hfrt (r₀ % gcdPeriod L ℓ) E :=
  ⟨SymPlGH.Paper.Section17AnyPeriod.lettersAtIdentified L hdiag hscale hfrt hℓ hr₀ hW₀,
    SymPlGH.Paper.Section17AnyPeriod.blocksAtIdentified L hdiag hscale hfrt hℓ hr₀ hW₀,
    lemma_17_24_diagram_at P L hscale hdiag horder hfrt hℓ hr₀ hrh₀ hW₀⟩

/-- **Lemma 17.26 (Support) at the period `ℓ` and the reference `r₀`**: for a period `ℓ` of the choice and an odd
`r₀ < ℓ` with a nonzero moment, the letters and runs at `ℓ` generate the calculus of the records at
`r₀ mod gcd(ℓ, h)` (`LettersAtIdentified`, `BlocksAtIdentified`), and there are face entries `E` read at the diagram
of these records (`DiagramReadAt`), with every clause of Lemma 17.24, whose table `F` has a polynomial-time support
witness: for every nonempty connected planar graph, a witness set of the support of `F`. -/
theorem lemma_17_26_at_full {q : ℕ} (P : Presentation q)
    (L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1) (horder : 2 ≤ L.order)
    (hfrt : SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P)) {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ}
    (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    LettersAtIdentified L hdiag hscale hfrt hℓ hr₀ hW₀ ∧ BlocksAtIdentified L hdiag hscale hfrt hℓ hr₀ hW₀ ∧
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
          DiagramReadAt L hdiag hscale hfrt (r₀ % gcdPeriod L ℓ) E ∧
          (∀ (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d),
            E.eval.L.complexEmbedding (E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G) z) = E.mean G z) ∧
          ∃ W : Program NonemptyConnectedPublicGraphInput (List Unit × List (List (Fin E.eval.d)))
              nonemptyConnectedPublicGraphBits (physicalTypeSearchSourceEncoding E.eval.d),
            PolytimeComputable nonemptyConnectedPublicGraphBits (physicalTypeSearchSourceEncoding E.eval.d) W.run ∧
            (∀ G : NonemptyConnectedPublicGraphInput,
              IsSupportWitness E.eval.L (E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G)) (W.run G)) ∧
            W = E.eval.witness := by
  refine ⟨SymPlGH.Paper.Section17AnyPeriod.lettersAtIdentified L hdiag hscale hfrt hℓ hr₀ hW₀,
    SymPlGH.Paper.Section17AnyPeriod.blocksAtIdentified L hdiag hscale hfrt hℓ hr₀ hW₀, ?_⟩
  obtain ⟨E, hE, hD⟩ := lemma_17_24_diagram_at P L hscale hdiag horder hfrt hℓ hr₀ hrh₀ hW₀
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
