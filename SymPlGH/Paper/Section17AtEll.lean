module

public import SymPlGH.Paper.Section17ChosenPeriod
public import SymPlGH.Paper.Section17AnyPeriodSupportAtR0
public import SymPlGH.Paper.Section17CoordsRealizedFull

/-!
# Section 17 at the period `ℓ` of the standing hypotheses: Lemmas 17.17 and 17.19 to 17.28

The standing hypotheses of Section 17 fix a period `ℓ` of the choice, an even positive number with
`ξ_x^ℓ = h(a, a')^ℓ = 1` throughout, and an odd `r₀ < ℓ` at which some moment is not zero. The calculus of the
problem has as its wires the colour wires, the odd wires and the moment lines `L_r` for the residues `r` modulo `ℓ`,
and among its maps the tensor creating a run of moment lines whose translations compose to the identity.

The lift with the full period `ℓ` (`OrdinaryLift.atFullPeriod`) keeps the presentation, the classes, the phases,
the scalar and the core of the lift, and takes `ℓ` as its full period (`OrdinaryLift.atFullPeriod_period`). Its
line letters are the residues modulo `ℓ` with a direction (`lineLetterEquivAt`), its blocks are the runs of such
letters of trivial total translation, and its palette is the palette of the calculus of the problem at `ℓ`, read at
the reference `r₀` itself. Each statement below is the statement of the paper for that palette.

* `lemma_17_17_at_period`: Lemma 17.17 (the coordinates are matrices) with its common chart, (CR1)–(CR5).
* `lemma_17_19_at_period`, `lemma_17_20_at_period`, `lemma_17_20_at_period_summands`, `lemma_17_21_at_period`,
  `lemma_17_22_at_period`, `theorem_17_23_at_period`, `lemma_17_24_at_period_rowTests`, `lemma_17_27_at_period`,
  `lemma_17_28_at_period`: Lemmas 17.19 to 17.28 at every fermionic cut.
* `lemma_17_24_at_period`, `lemma_17_26_at_period`: Lemma 17.24 (Family) read at the diagram of the records at `r₀`,
  and Lemma 17.26 (Support).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AtEll

open SymPlGH.Assembly SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Paper.Section17AnyPeriod SymPlGH.Paper.Section17Family
open PlanarCounting.Statement SymPlGH.GHStatement

/-- The full period of a lift is not zero. -/
local instance periodNeZeroAtEll {l r : ℕ} {D : Fin l → Fin r → ℂ} (L : PeriodicLift D) : NeZero L.period :=
  NeZero.of_pos L.period_pos

section Letters

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D) {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ)

/-- The line letters of the lift with the full period `ℓ` are the residues modulo `ℓ` with a direction. -/
def lineLetterEquivAt : LineLetter (L.atFullPeriod hℓ).period ≃ LineLetter ℓ :=
  Equiv.prodCongr (finCongr (L.atFullPeriod_period hℓ)) (Equiv.refl Bool)

/-- The residue and the direction of a line letter are kept. -/
theorem lineLetterEquivAt_apply (x : LineLetter (L.atFullPeriod hℓ).period) :
    ((lineLetterEquivAt L hℓ x).1 : ℕ) = (x.1 : ℕ) ∧ (lineLetterEquivAt L hℓ x).2 = x.2 :=
  ⟨rfl, rfl⟩

/-- `ℓ` is a period of the lift with the full period `ℓ`. -/
theorem isPeriod_atFullPeriod : (L.atFullPeriod hℓ).toPeriodicLift.IsPeriod ℓ where
  pos := hℓ.pos
  even := hℓ.even
  rowPhase_pow := by rw [(L.atFullPeriod_data hℓ).2.2.2.2.1]; exact hℓ.rowPhase_pow
  colPhase_pow := by rw [(L.atFullPeriod_data hℓ).2.2.2.2.2.1]; exact hℓ.colPhase_pow
  core_pow := hℓ.core_pow

variable {L hℓ}

/-- A residue below `ℓ` lies below the full period of the lift with the full period `ℓ`. -/
theorem lt_atFullPeriod {r : ℕ} (hr : r < ℓ) : r < (L.atFullPeriod hℓ).period := by
  rw [L.atFullPeriod_period hℓ]
  exact hr

/-- At the lift with the full period `ℓ`, reduction modulo the common period fixes a residue below `ℓ`. -/
theorem mod_gcdPeriod_atFullPeriod {r : ℕ} (hr : r < ℓ) :
    r % gcdPeriod (L.atFullPeriod hℓ) ℓ = r := by
  rw [gcdPeriod, L.atFullPeriod_period hℓ, Nat.gcd_self]
  exact Nat.mod_eq_of_lt hr

end Letters

/-! ### Lemmas 17.19 to 17.28 at every fermionic cut -/

section Cut

variable {q : ℕ} {P : Presentation q}
  (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) {ℓ : ℕ}
  (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ)
  (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **Lemma 17.19 (one summand size) at the period `ℓ`, at every fermionic cut**, for the palette of the calculus of
the problem at `ℓ` and the reference `r₀`. -/
theorem lemma_17_19_at_period :
    type_of% (SymPlGH.Paper.Section17BlockSizeCut.block_size_uniform_at_core (Lf := Lf.atFullPeriod hℓ)
      (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀)
      (hW₀ := hW₀)) :=
  SymPlGH.Paper.Section17BlockSizeCut.block_size_uniform_at_core (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag)
    (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)

/-- **Lemma 17.20 (the edge) at the period `ℓ`, at every fermionic cut.** -/
theorem lemma_17_20_at_period :
    type_of% (SymPlGH.Paper.EdgeCut.edge_at (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag) (scale := scale)
      (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)) :=
  SymPlGH.Paper.EdgeCut.edge_at (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)

/-- **Lemma 17.20 (the edge), the summands, at the period `ℓ`, at every fermionic cut.** -/
theorem lemma_17_20_at_period_summands :
    type_of% (SymPlGH.Paper.EdgeCut.edge_summands_uniform_at (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag)
      (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)) :=
  SymPlGH.Paper.EdgeCut.edge_summands_uniform_at (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag) (scale := scale)
    (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)

/-- **Lemma 17.21 (slots, and closed values as traces) at the period `ℓ`, at every fermionic cut.** -/
theorem lemma_17_21_at_period :
    type_of% (SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.slots_at_cut_core (Lf := Lf.atFullPeriod hℓ)
      (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀)
      (hW₀ := hW₀)) :=
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.slots_at_cut_core (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag)
    (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)

/-- **Lemma 17.21 (slots, and closed values as traces).** The printed statement: `SymPlGH.Paper.Section17AtEll.lemma_17_21_at_period`. -/
alias _root_.SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.slots_at_cut := SymPlGH.Paper.Section17AtEll.lemma_17_21_at_period

/-- **Lemma 17.22 (the diagram) at the period `ℓ`.** -/
theorem lemma_17_22_at_period :
    type_of% (SymPlGH.Paper.Section17.diagram_normalised_core (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag)
      (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)) :=
  SymPlGH.Paper.Section17.diagram_normalised_core (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag) (scale := scale)
    (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)

/-- **Lemma 17.22 (the diagram).** The printed statement: `SymPlGH.Paper.Section17AtEll.lemma_17_22_at_period`. -/
alias _root_.SymPlGH.Paper.Section17.diagram_normalised := SymPlGH.Paper.Section17AtEll.lemma_17_22_at_period

/-- **Theorem 17.23 (Table) at the period `ℓ`.** -/
theorem theorem_17_23_at_period :
    type_of% (SymPlGH.Paper.Section17Table.theorem_17_23_core (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag)
      (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)) :=
  SymPlGH.Paper.Section17Table.theorem_17_23_core (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag) (scale := scale)
    (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)

/-- **Theorem 17.23 (Table).** The printed statement: `SymPlGH.Paper.Section17AtEll.theorem_17_23_at_period`. -/
alias _root_.SymPlGH.Paper.Section17Table.theorem_17_23 := SymPlGH.Paper.Section17AtEll.theorem_17_23_at_period

/-- **Lemma 17.24 (Family), the row tests of the Clifford summands, at the period `ℓ`.** -/
theorem lemma_17_24_at_period_rowTests :
    type_of% (SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.cliffordRowTests_physFaceEntriesQ
      (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀)
      (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)) :=
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.cliffordRowTests_physFaceEntriesQ (Lf := Lf.atFullPeriod hℓ)
    (hdiag := hdiag) (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)

/-- **Lemma 17.27 (Entries) at the period `ℓ`, at every fermionic cut.** -/
theorem lemma_17_27_at_period :
    Ribbon.CutAssemblyFaceStatement (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag) (scale := scale) (frt := frt)
      (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀) :=
  SymPlGH.Paper.Section17.entries_at_cut

/-- **Lemma 17.28 (Scale) at the period `ℓ`.** -/
theorem lemma_17_28_at_period :
    type_of% (SymPlGH.Paper.Section17Scale.lemma_17_28_core (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag)
      (scale := scale) (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)) :=
  SymPlGH.Paper.Section17Scale.lemma_17_28_core (Lf := Lf.atFullPeriod hℓ) (hdiag := hdiag) (scale := scale)
    (frt := frt) (hr₀ := hr₀) (hrh₀ := lt_atFullPeriod hrh₀) (hW₀ := hW₀)

/-- **Lemma 17.28 (Scale).** The printed statement: `SymPlGH.Paper.Section17AtEll.lemma_17_28_at_period`. -/
alias _root_.SymPlGH.Paper.Section17Scale.lemma_17_28 := SymPlGH.Paper.Section17AtEll.lemma_17_28_at_period

end Cut

/-! ### Lemma 17.17 -/

section Coords

variable {q : ℕ} {P : Presentation q}
  (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)) {ℓ : ℕ}
  (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ)
  (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

universe u v

set_option maxHeartbeats 4000000 in
/-- **Lemma 17.17 (the coordinates are matrices) at the period `ℓ`**, for the palette of the calculus of the problem
at `ℓ` and the reference `r₀`: opening data of the palette exist with all their hypotheses, and at every fermionic
cut over them the shared data of the records exist with, in the coordinates of the fibre over the pairs, finite
dimension, the grades of the colour wire, (CR1)–(CR4), the zero space of `A₀` between different face labels, (CR5′)
and the odd generator with its passage (`CoordsAtChart`); (CR1) and (CR2) at the cut and in every regular fibre with
the move of the fermion; (CR3) for the closed diagrams of the completion; and (CR5) for every wire of grade zero. -/
theorem lemma_17_17_at_period :
    CutFermionSharedGEx (Φ := liftTypedFamily (Lf.atFullPeriod hℓ)
        (physPaletteData (Lf.atFullPeriod hℓ) hdiag scale frt hr₀ (lt_atFullPeriod hrh₀) hW₀).hdiag
        (physPaletteData (Lf.atFullPeriod hℓ) hdiag scale frt hr₀ (lt_atFullPeriod hrh₀) hW₀).scale
        (physPaletteData (Lf.atFullPeriod hℓ) hdiag scale frt hr₀ (lt_atFullPeriod hrh₀) hW₀).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput
        (physPaletteData (Lf.atFullPeriod hℓ) hdiag scale frt hr₀ (lt_atFullPeriod hrh₀) hW₀))
      (physPaletteData (Lf.atFullPeriod hℓ) hdiag scale frt hr₀ (lt_atFullPeriod hrh₀) hW₀)
      (physWords (Lf.atFullPeriod hℓ) hdiag scale frt hr₀ (lt_atFullPeriod hrh₀) hW₀)
      (@CoordsAtChart q P (Lf.atFullPeriod hℓ) hdiag scale frt r₀ hr₀ (lt_atFullPeriod hrh₀) hW₀ _) ∧
    type_of% (@SymPlGH.Paper.Section17.coordsCutClause q P (Lf.atFullPeriod hℓ) hdiag scale frt r₀ hr₀
      (lt_atFullPeriod hrh₀) hW₀ _) ∧
    type_of% (@SymPlGH.Paper.Section17.coordsJuxtapositionCutClause q P (Lf.atFullPeriod hℓ) hdiag scale frt r₀
      hr₀ (lt_atFullPeriod hrh₀) hW₀ _) ∧
    SymPlGH.Paper.Section17.CoordsClosedClause.{u, v} ∧ SymPlGH.Paper.Section17.CoordsGradeZeroClause.{u, v} :=
  ⟨CutFermionSharedG.exists_opening _ _ _ (fun w => physWords_neutral w)
      (coordsAtChart_at (Lf.atFullPeriod hℓ) hdiag scale frt hr₀ (lt_atFullPeriod hrh₀) hW₀),
    @SymPlGH.Paper.Section17.coordsCutClause q P (Lf.atFullPeriod hℓ) hdiag scale frt r₀ hr₀
      (lt_atFullPeriod hrh₀) hW₀ _,
    @SymPlGH.Paper.Section17.coordsJuxtapositionCutClause q P (Lf.atFullPeriod hℓ) hdiag scale frt r₀ hr₀
      (lt_atFullPeriod hrh₀) hW₀ _,
    SymPlGH.Paper.Section17.coordsClosedClause, SymPlGH.Paper.Section17.coordsGradeZeroClause⟩

/-- **Lemma 17.17 (the coordinates are matrices).** The printed statement: `SymPlGH.Paper.Section17AtEll.lemma_17_17_at_period`. -/
alias _root_.SymPlGH.Paper.Section17.lemma_17_17 := SymPlGH.Paper.Section17AtEll.lemma_17_17_at_period

end Coords

/-! ### Lemmas 17.24 and 17.26 read at the diagram -/

section Support

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record
open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open SymPlGH.Paper.Section17 (FamilyScheme LoopAverageAll)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs SymPlGH.Paper.LabelTables

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} (P : Presentation q)
  (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
  (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1) (horder : 2 ≤ L.order)
  (hfrt : SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P)) {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ}
  (hr₀ : Odd r₀) (hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

include horder hr₀ hrh₀ hW₀ in
/-- **Lemma 17.24 (Family) at the period `ℓ`, read at the diagram of Lemma 17.22**: the face entries of Lemma 17.24,
with every clause of that lemma, are read at the diagram of the records of the palette of the calculus of the problem
at `ℓ`, at the reference `r₀`. -/
theorem lemma_17_24_at_period :
    ∃ E : FaceEntries P, FamilyScheme E ∧ DiagramReadAt (L.atFullPeriod hℓ) hdiag hscale hfrt r₀ E := by
  have h := lemma_17_24_diagram_at P (L.atFullPeriod hℓ) hscale hdiag horder hfrt (isPeriod_atFullPeriod L hℓ)
    hr₀ hrh₀ hW₀
  rwa [mod_gcdPeriod_atFullPeriod hrh₀] at h

include horder hr₀ hrh₀ hW₀ in
/-- **Lemma 17.26 (Support) at the period `ℓ`**: there are face entries `E` read at the diagram of the records of
the palette of the calculus of the problem at `ℓ`, at the reference `r₀` (`DiagramReadAt`), with every clause of
Lemma 17.24, whose table `F` has a polynomial-time support witness: for every nonempty connected planar graph, a
witness set of the support of `F`. -/
theorem lemma_17_26_at_period :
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
        DiagramReadAt (L.atFullPeriod hℓ) hdiag hscale hfrt r₀ E ∧
        (∀ (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d),
          E.eval.L.complexEmbedding (E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G) z) = E.mean G z) ∧
        ∃ W : Program NonemptyConnectedPublicGraphInput (List Unit × List (List (Fin E.eval.d)))
            nonemptyConnectedPublicGraphBits (physicalTypeSearchSourceEncoding E.eval.d),
          PolytimeComputable nonemptyConnectedPublicGraphBits (physicalTypeSearchSourceEncoding E.eval.d) W.run ∧
          (∀ G : NonemptyConnectedPublicGraphInput,
            IsSupportWitness E.eval.L (E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G)) (W.run G)) ∧
          W = E.eval.witness := by
  have h := (lemma_17_26_at_full P (L.atFullPeriod hℓ) hscale hdiag horder hfrt (isPeriod_atFullPeriod L hℓ)
    hr₀ hrh₀ hW₀).2.2
  rwa [mod_gcdPeriod_atFullPeriod hrh₀] at h

/-- **Lemma 17.26 (Support).** The printed statement: `SymPlGH.Paper.Section17AtEll.lemma_17_26_at_period`. -/
alias _root_.SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.lastWitness_isSupportWitness_avg := SymPlGH.Paper.Section17AtEll.lemma_17_26_at_period

end Support

end SymPlGH.Paper.Section17AtEll
