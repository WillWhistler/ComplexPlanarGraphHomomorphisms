module

public import SymPlGH.Paper.Section14StepsSquareRangeHalf

/-!
# Lemma 14.15 at the datum from finite type alone

The square classes of Lemma 14.12 (`exists_squareClasses`) and the chord test on rows and columns
(`chordRows_of_finite`, `chordCols_of_finite`) come from finite type at two neutral terminals of either side; with
them, `squareRange_wire` holds for every odd `a` with `a` and `a - 2` prime to the period.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsSquareRange

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted
  MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)

/-- **Lemma 14.15 at the datum, from finite type**: at finite type at two neutral terminals of either side there
are square classes `Q` (with factors of order dividing `period / 2`), and for every `a` with `a` and `a - 2` prime
to the period the range of the squares `W` is a wire passed by both colours through `L^{(a)}` and `R^{(a)}`, with
the entries, the matched vectors and (14.calib) of Lemma 14.15, which runs from `a` to `a - 2` at finite type at
the five wires. -/
theorem squareRange_wire_of_finite (positive : 0 < q) {period phasePeriod : ℕ} (wide : 2 ≤ period)
    (even : Even period) (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1) (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finite : ∀ side : Bool, (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => side)).Finite) :
    ∃ m : ℕ, ∃ Q : SquareClasses (blockMatrix D) (Fin m), Q.HalfOrders (period / 2) ∧
      ∀ (periodPositive : 0 < period) (a : ℤ), a.natAbs.Coprime period → (a - 2).natAbs.Coprime period →
        RealisablePassageC (controlCWire D lc) (squareWire D positive lc Q) (passL D periodPositive Q a) ∧
        RealisablePassageC (controlCWire D rc) (squareWire D positive lc Q) (passR D periodPositive Q a) ∧
        (∀ z x, passageBlock (passL D periodPositive Q a) z x = Q.Lsq a z x) ∧
        (∀ yh y, passageBlock (passR D periodPositive Q a) yh y = Q.Rsq a yh y) ∧
        PassageArray (Q.Lsq a) ∧ PassageArray (Q.Rsq a) ∧
        (∀ x, StepsFiveWire.Matched (Q.Lsq a) (Q.pv x) x) ∧ (∀ y, StepsFiveWire.Matched (Q.Rsq a) (Q.qv y) y) ∧
        (∀ x y, star (Q.qv y) ⬝ᵥ Q.pv x ≠ 0) ∧
        StepsFiveWire.Calibrated (blockMatrix D) a (a - 2) (Q.Lsq a) (Q.Rsq a) Q.pv Q.qv ∧
        (FiniteAt D (fiveRailWord site[true] site[false] (squareWire D positive lc Q).matrices.word) →
          RunsFrom (blockMatrix D) (Q.Lsq a) (Q.Rsq a) a (a - 2)) := by
  obtain ⟨m, Q, half⟩ := exists_squareClasses D positive wide even leftDivides rightDivides torsion had finite
  refine ⟨m, Q, half, fun periodPositive a cop cop' => ?_⟩
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have chordR := chordRows_of_finite D Q had periodPositive roots leftDivides rightDivides (finite false)
  have chordC := chordCols_of_finite D Q had periodPositive roots leftDivides rightDivides (finite true)
  exact squareRange_wire D positive periodPositive phasePositive dvd leftDivides rightDivides torsion phaseTorsion
    had lc rc Q chordR chordC a cop cop'

end SymPlGH.Paper.StepsSquareRange
