module

public import SymPlGH.Evaluation.Odd.Codes.FrobCoordinates
public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion
public import SymPlGH.Evaluation.Odd.Fine.CutBlockLoops
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomLetterFibre
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomReadingExists
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSetup
public import SymPlGH.Evaluation.Odd.Record.NativeWireStates
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftLaws
public import SymPlGH.Evaluation.Odd.Structure.ChargedNormal
public import SymPlGH.Evaluation.Odd.Structure.FineBraids
public import SymPlGH.Evaluation.Odd.Structure.FineFamily
public import SymPlGH.Evaluation.Odd.Structure.MagicBlocks
public import SymPlGH.Evaluation.Odd.Structure.SelfBraids
public import SymPlGH.Evaluation.Odd.Structure.SelfInvolution
public import SymPlGH.Evaluation.Odd.Structure.ShorePairAt
public import SymPlGH.Paper.ComponentGrades.Cell
public import SymPlGH.Paper.ComponentGrades.DoubledWire
public import SymPlGH.Paper.ComponentGrades.Invertible
public import SymPlGH.Paper.GradeZero.ProjectionRule
public import SymPlGH.Paper.GradeZero.ProjectionRuleLifts
public import SymPlGH.Paper.GradeZero.ScalarCalculus
public import SymPlGH.Paper.Grades
public import SymPlGH.Paper.Section15CoarsePassageDegrees
public import SymPlGH.Paper.Section15DualLegPlaces

/-!
# Theorem 15.11 and Lemmas 15.16 and 15.62 as printed, each as one theorem

Each theorem below is the conjunction, in the order of the footnote of the print, of the theorems
that state the clauses of the statement, each with all its variables bound.

* `theorem_15_11_printed`: Theorem 15.11 (the coarse classes pass).
* `lemma_15_16_printed`: Lemma 15.16 (the grades).
* `lemma_15_62_printed`: Lemma 15.62 (the doubled wire is graded).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

/-- **Theorem 15.11 (coarse classes pass every wire; every place is full)**, as printed. (a) The array `(Q_{𝒥𝒥'})` built from
the `Φ_φ` is a magic array of orthogonal projections, and `Q_{𝒥𝒥'} v = [𝒥 = 𝒥'] v` for `v`
supported on the support (`SForm.Q_hermitian`, `Q_mul_right`, `Q_mul_left`, `sum_Q_right`,
`sum_Q_left`, `Q_mulVec_anchor`). (b) At finite type the map built from the `Q` is a passage of the
coarse classes through the leg `R_{-1}`, with normal entries whose Gram projections form a magic
array (`chargedBlocks_normal_magic`). (c) The passage of the coarse classes of a side through
themselves is an involutive self-adjoint unitary satisfying the Yang–Baxter relations
(`selfPassage_involutive`, `selfBraids`). (d) The distinguished class passes its own side by the
exchange, the passages exist at every degree and agree at the period, and the coarse classes of one
side pass the fine and the coarse classes of the other by the exchange
(`neutralPassage_transparent`, `chargedBlocks_source_period`, `sum_leftBlock_fine`,
`coarsePassage_isPassage`, `coarsePassage_degree_realisable`, `coarsePassage_period`,
`coarsePassage_degree_copy`). (e) The coordinate rule applies (`FrobCodeFamily.nonempty_coords`).
(f) Every place is full, on the leg of degree one and on its dual, from either side
(`ShorePair.trace_wire_cell`, `trace_wire_cell_right`, `trace_dualLeg_place`,
`trace_dualLeg_place_right`). -/
theorem theorem_15_11_printed_core :
    type_of% @SymPlGH.Evaluation.Odd.Structure.SForm.Q_hermitian ∧
    type_of% @SymPlGH.Evaluation.Odd.Structure.SForm.Q_mul_right ∧
    type_of% @SymPlGH.Evaluation.Odd.Structure.SForm.Q_mul_left ∧
    type_of% @SymPlGH.Evaluation.Odd.Structure.SForm.sum_Q_right ∧
    type_of% @SymPlGH.Evaluation.Odd.Structure.SForm.sum_Q_left ∧
    type_of% @SymPlGH.Evaluation.Odd.Structure.SForm.Q_mulVec_anchor ∧
    type_of% @SymPlGH.TwoSorted.RaisedMaskData.chargedBlocks_normal_magic ∧
    type_of% @SymPlGH.TwoSorted.SupportFinePalette.selfPassage_involutive ∧
    type_of% @SymPlGH.TwoSorted.SupportFinePalette.selfBraids ∧
    type_of% @SymPlGH.TwoSorted.RaisedMaskData.neutralPassage_transparent ∧
    type_of% @SymPlGH.TwoSorted.RaisedMaskData.chargedBlocks_source_period ∧
    type_of% @SymPlGH.Evaluation.Odd.Structure.SForm.sum_leftBlock_fine ∧
    type_of% @SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.nonempty_coords ∧
    type_of% @SymPlGH.Evaluation.Odd.ShorePair.trace_wire_cell ∧
    type_of% @SymPlGH.Evaluation.Odd.ShorePair.trace_wire_cell_right ∧
    type_of% @SymPlGH.Paper.DualLegPlaces.trace_dualLeg_place ∧
    type_of% @SymPlGH.Paper.DualLegPlaces.trace_dualLeg_place_right ∧
    type_of% @SymPlGH.Paper.CoarsePassage.coarsePassage_isPassage ∧
    type_of% @SymPlGH.Paper.CoarsePassage.coarsePassage_degree_realisable ∧
    type_of% @SymPlGH.Paper.CoarsePassage.coarsePassage_period ∧
    type_of% @SymPlGH.Paper.CoarsePassage.coarsePassage_degree_copy :=
  ⟨@SymPlGH.Evaluation.Odd.Structure.SForm.Q_hermitian,
    @SymPlGH.Evaluation.Odd.Structure.SForm.Q_mul_right,
    @SymPlGH.Evaluation.Odd.Structure.SForm.Q_mul_left,
    @SymPlGH.Evaluation.Odd.Structure.SForm.sum_Q_right,
    @SymPlGH.Evaluation.Odd.Structure.SForm.sum_Q_left,
    @SymPlGH.Evaluation.Odd.Structure.SForm.Q_mulVec_anchor,
    @SymPlGH.TwoSorted.RaisedMaskData.chargedBlocks_normal_magic,
    @SymPlGH.TwoSorted.SupportFinePalette.selfPassage_involutive,
    @SymPlGH.TwoSorted.SupportFinePalette.selfBraids,
    @SymPlGH.TwoSorted.RaisedMaskData.neutralPassage_transparent,
    @SymPlGH.TwoSorted.RaisedMaskData.chargedBlocks_source_period,
    @SymPlGH.Evaluation.Odd.Structure.SForm.sum_leftBlock_fine,
    @SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.nonempty_coords,
    @SymPlGH.Evaluation.Odd.ShorePair.trace_wire_cell,
    @SymPlGH.Evaluation.Odd.ShorePair.trace_wire_cell_right,
    @SymPlGH.Paper.DualLegPlaces.trace_dualLeg_place,
    @SymPlGH.Paper.DualLegPlaces.trace_dualLeg_place_right,
    @SymPlGH.Paper.CoarsePassage.coarsePassage_isPassage,
    @SymPlGH.Paper.CoarsePassage.coarsePassage_degree_realisable,
    @SymPlGH.Paper.CoarsePassage.coarsePassage_period,
    @SymPlGH.Paper.CoarsePassage.coarsePassage_degree_copy⟩

/-- **Lemma 15.16 (fine classes, coordinates, transparency)**, as printed. (a) The fine classes of the two sides have realisable
unitary passages through themselves and each other, with the Yang–Baxter relation for every triple,
the passage of one side through the other the inverse of the reverse passage (`exists_fineFamily`,
`fineFamily_braids`). (b) With the label wire of the fine classes adjoined, the projection `P_0`
fixing the unit and the number `s > 0` of the fusion identities (`exists_positionGroup`,
`hostProj_fusion`, `hostProj_zero`). (c) Objects of grade zero cut by a central projection `e` with
the two properties form a scalar calculus, with signed coordinates (`exists_unitarySuperFibre`,
`exists_atomChart`, `exists_atomReading`, `nonempty_pairSetup_of_closedScalarsAt`,
`exists_unitarySuperFibre_of_closedScalarsAt`, `exists_atomChart_of_closedScalarsAt`). (d) The
passage of an object of grade zero through a string commutes with every realisable idempotent of
the string that commutes with the two actions (`famLifts_projRule`, `native_projRule`,
`GradeZeroObject.projRule`, `gradeZero_projRule`). The parts are listed in the order of the
footnote. -/
theorem lemma_15_16_printed_core :
    type_of% @SymPlGH.TwoSorted.SupportFinePalette.exists_fineFamily ∧
    type_of% @SymPlGH.TwoSorted.SupportFinePalette.fineFamily_braids ∧
    type_of% @SymPlGH.Evaluation.Odd.Record.AtomWord.exists_unitarySuperFibre ∧
    type_of% @SymPlGH.Evaluation.Odd.Record.AtomWord.exists_atomChart ∧
    type_of% @SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.exists_atomReading ∧
    type_of% @SymPlGH.Evaluation.Odd.Record.famLifts_projRule ∧
    type_of% @SymPlGH.Evaluation.Odd.Detectors.Alpha.native_projRule ∧
    type_of% @SymPlGH.Paper.GradeZero.nonempty_pairSetup_of_closedScalarsAt ∧
    type_of% @SymPlGH.Paper.GradeZero.exists_unitarySuperFibre_of_closedScalarsAt ∧
    type_of% @SymPlGH.Paper.GradeZero.exists_atomChart_of_closedScalarsAt ∧
    type_of% @SymPlGH.Paper.GradeZero.GradeZeroObject.projRule ∧
    type_of% @SymPlGH.Paper.GradeZero.gradeZero_projRule ∧
    type_of% @SymPlGH.Evaluation.Odd.Fine.StrandComponent.exists_positionGroup ∧
    type_of% @SymPlGH.Evaluation.Odd.Fine.CutStrands.hostProj_fusion ∧
    type_of% @SymPlGH.Evaluation.Odd.Fine.CutStrands.hostProj_zero :=
  ⟨@SymPlGH.TwoSorted.SupportFinePalette.exists_fineFamily,
    @SymPlGH.TwoSorted.SupportFinePalette.fineFamily_braids,
    @SymPlGH.Evaluation.Odd.Record.AtomWord.exists_unitarySuperFibre,
    @SymPlGH.Evaluation.Odd.Record.AtomWord.exists_atomChart,
    @SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.exists_atomReading,
    @SymPlGH.Evaluation.Odd.Record.famLifts_projRule,
    @SymPlGH.Evaluation.Odd.Detectors.Alpha.native_projRule,
    @SymPlGH.Paper.GradeZero.nonempty_pairSetup_of_closedScalarsAt,
    @SymPlGH.Paper.GradeZero.exists_unitarySuperFibre_of_closedScalarsAt,
    @SymPlGH.Paper.GradeZero.exists_atomChart_of_closedScalarsAt,
    @SymPlGH.Paper.GradeZero.GradeZeroObject.projRule,
    @SymPlGH.Paper.GradeZero.gradeZero_projRule,
    @SymPlGH.Evaluation.Odd.Fine.StrandComponent.exists_positionGroup,
    @SymPlGH.Evaluation.Odd.Fine.CutStrands.hostProj_fusion,
    @SymPlGH.Evaluation.Odd.Fine.CutStrands.hostProj_zero⟩

/-- **Lemma 15.62 (Step 2: the doubled wire is graded)**, as printed. On every component of the unit the
algebra of the doubled wire at a place is graded by the grading group, the product maps the parts
of grades `γ` and `γ'` onto the part of grade `γ + γ'`, the adjoint carries grade `γ` to `-γ`, the
unit lies in grade zero, the Gram identity holds with the coisometry scale, and every part is an
invertible bimodule (`cellWire_graded`, `FineCut.doubledWire_graded`, `part_mul_part_neg`,
`cellWire_graded_ofComponent`, `part_invertible`, `FineCut.doubledWire_invertible`,
`mulEquiv_symm_apply`, `star_image_part`). -/
theorem lemma_15_62_printed :
    type_of% @SymPlGH.Paper.Grades.cellWire_graded ∧
    type_of% @SymPlGH.Paper.ComponentGrades.FineCut.doubledWire_graded ∧
    type_of% @SymPlGH.Paper.ComponentGrades.MatchingCutAlgebra.part_mul_part_neg ∧
    type_of% @SymPlGH.Paper.ComponentGrades.cellWire_graded_ofComponent ∧
    type_of% @SymPlGH.Paper.ComponentGrades.MatchingCutAlgebra.part_invertible ∧
    type_of% @SymPlGH.Paper.ComponentGrades.FineCut.doubledWire_invertible ∧
    type_of% @SymPlGH.Paper.ComponentGrades.MatchingCutAlgebra.mulEquiv_symm_apply ∧
    type_of% @SymPlGH.Paper.ComponentGrades.MatchingCutAlgebra.star_image_part :=
  ⟨@SymPlGH.Paper.Grades.cellWire_graded,
    @SymPlGH.Paper.ComponentGrades.FineCut.doubledWire_graded,
    @SymPlGH.Paper.ComponentGrades.MatchingCutAlgebra.part_mul_part_neg,
    @SymPlGH.Paper.ComponentGrades.cellWire_graded_ofComponent,
    @SymPlGH.Paper.ComponentGrades.MatchingCutAlgebra.part_invertible,
    @SymPlGH.Paper.ComponentGrades.FineCut.doubledWire_invertible,
    @SymPlGH.Paper.ComponentGrades.MatchingCutAlgebra.mulEquiv_symm_apply,
    @SymPlGH.Paper.ComponentGrades.MatchingCutAlgebra.star_image_part⟩

end SymPlGH.Paper.PrintedFirstB
