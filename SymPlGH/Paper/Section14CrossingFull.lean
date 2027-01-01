module

public import SymPlGH.Paper.Section14RecordEveryField

/-!
# Lemma 14.42 at a frame of finite type

Lemma 14.42 is stated at a frame `D′` that presents the datum at the degrees modulo the period. The datum has finite
raw type, so `D′` has finite type: the rays of its palette are finite at every contour. The crossing clause is read
at the matrices of the wire of every system of square classes with this finiteness, which is part of the frame.

* `lemma_14_42_full`: **Lemma 14.42** at every even datum of finite raw type, at a frame `D′` of finite type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsCrossingSystem

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough
  SymPlGH.Paper.StepsCrossingLabels SymPlGH.Paper.StepsCrossingStrings SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsClassChannel SymPlGH.Paper.StepsClassChannelAt
  SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsCrossingRight SymPlGH.Paper.StepsCrossingRightDisp
  SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsRuns
open scoped Kronecker
open SymPlGH SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsSquareClassWire
  SymPlGH.Paper.StepsCrossingSquaresAt FieldReaderCycle SymPlGH.Paper.StepsSystemDatum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **Lemma 14.42** (`lemm:14.s.crossing`): at an even datum `W` of finite raw type there is a frame `D′` that presents
`W` at the degrees modulo the period (`CarriesWeights`), whose framed orders divide the period `2 ≤ period`, whose
entries are roots of unity of the period, whose matrix is Hadamard and which has finite type (the rays of its palette
are finite at every contour), such that for all square classes `Q` there are encoder controls of both sides with the
following property. For every wire type `X` of the system and every crossing of `X`, the passage of the colour
through `X` commutes with the passages of `𝔻` through the colour wire and through `X`, `𝔻_c` on the one side being
`𝔻_{c^X}` on the other; and the algebra of either side passes every wire `X` that its colour passes, the inverse of
that passage commuting with the passages of the colours through `X 𝒜` and `𝒜 X`. -/
theorem lemma_14_42_full {period : ℕ} (C : FramedCyclicPresentation D period)
    (even : FramedCyclicPresentation.IsEvenDatum D period) (raw : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R'),
      CarriesWeights D period D' ∧
      ∃ (wide : 2 ≤ period) (leftDivides : D'.residuePalette.leftOrder ∣ period)
        (rightDivides : D'.residuePalette.rightOrder ∣ period) (positive : 0 < q ^ 1)
        (torsion : ∀ i j, D'.presentation.block i j ^ period = 1) (had : (blockMatrix D').IsHadamard)
        (periodPositive : 0 < period)
        (finiteType : ∀ m (w : Fin m → Bool), (ResidueBoundaryGadget.rays D'.residuePalette w).Finite),
      ∀ {Cl : Type} [Fintype Cl] [DecidableEq Cl] (Q : SquareClasses (blockMatrix D') Cl),
      ∃ (lc : CheckerboardEncoderControl D'.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
          D'.presentation.field.complexEmbedding)
        (rc : CheckerboardEncoderControl D'.residuePalette true (rightCarryColour (q ^ 1) (q ^ 1))
          D'.presentation.field.complexEmbedding),
        (∀ e : WireExpr (SystemFactor D' Q lc rc periodPositive),
          (e.eval (SystemFactor.wire D' wide leftDivides rightDivides positive torsion had Q lc rc
            (chordCols_of_finite D' Q had periodPositive (roots_of_torsion D' torsion) leftDivides rightDivides
              (finiteType _ _)) (finiteType _ _) periodPositive)).Crosses (RDmat D' Q)ᴴ) ∧
        AlgebraCrossing D' lc (blockMatrix D') ∧ AlgebraCrossing D' rc (blockMatrix D')ᵀ := by
  obtain ⟨CE⟩ := SymPlGH.TwoSorted.FullDegree.exists_fullDegreeCyclic C
  have evE := SymPlGH.TwoSorted.FullDegree.isEvenDatum_fullDegreeFrame C even
  have rawE := SymPlGH.TwoSorted.FullDegree.hasFiniteRawType_fullDegree C raw CE
  obtain ⟨pos, -, -, torsion, had, finite⟩ := replicaAtRoots_inputs CE evE rawE
  have hev' := FramedCyclicPresentation.isEvenDatum_replica one_pos (CE.rootCoefficients 1) evE
  have roots := CE.replicaAtRoots_conjugationRoots 1
  set D' := (SymPlGH.TwoSorted.FullDegree.fullDegreeFrame C).replica 1 (CE.rootCoefficients 1)
  obtain ⟨wide, -⟩ := two_le_period_even hev' (dvd_refl period) (dvd_refl period)
  have pp : 0 < period := by omega
  refine ⟨_, _, _, carriesWeights_fullDegree C CE, wide, dvd_refl period,
    dvd_refl period, pos, torsion, had, pp, finite, fun Q => ?_⟩
  obtain ⟨lc, rc, h1, h2, h3⟩ := lemma_14_42_frame D' wide (dvd_refl period) (dvd_refl period) pos torsion had Q
    (finite _ _) (finite _ _) pp roots (finite _ _) (finite _ _) (finite _ _) (finite _ _)
  exact ⟨lc, rc, fun e => h1 (finite _ _) e, h2, h3⟩

/-- **Lemma 14.42 (Step 4: a crossing commutes with the passages of the labels).** The printed statement: `lemma_14_42_full`. -/
alias lemma_14_42_printed := lemma_14_42_full

end SymPlGH.Paper.StepsCrossingSystem
