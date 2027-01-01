module

public import SymPlGH.Paper.Section14StepsFiveWireCrossing

/-!
# The crossing of the two colour wires is a realisable passage (Section 14.3)

For an exponent `a` prime to the phase period, the passage of `C^{∘a}`, the four-cycle crossing
`checkerboardSourceCrossing (pw C a)` (the matrix `crossing C a`, `crossing_eq`), is a realisable passage of the
right colour wire through the left colour wire: the placed source unit of the encoder control at `a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

/-- **The crossing of `C^{∘a}` is a realisable passage** of the right colour wire through the left colour wire. -/
theorem realisablePassage_crossing (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : (blockMatrix D).IsHadamard) {a : ℤ} (ha : a.natAbs.Coprime phasePeriod) :
    RealisablePassage (controlWire D rc) (controlWire D lc) (checkerboardSourceCrossing (pw (blockMatrix D) a)) := by
  obtain ⟨u, hu⟩ := exists_sourceUnit D periodPositive dvd torsion ha
  let src := placedNativeSourceUnit lc positive phasePositive leftDivides rightDivides torsion phaseTorsion
    hadamard u
  have hm : src.matrix = pw (blockMatrix D) a := hu
  rw [← hm]
  exact ⟨src.placed, emb (src.scale : D.presentation.field.K), (map_ne_zero emb).mpr src.scale.ne_zero, src.read⟩

/-- **The passage of `C^{∘a}`** (`crossing C a`) is a realisable passage of the right colour wire through the left
colour wire. -/
theorem realisablePassage_crossing' (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : (blockMatrix D).IsHadamard) {a : ℤ} (ha : a.natAbs.Coprime phasePeriod) :
    RealisablePassage (controlWire D rc) (controlWire D lc) (crossing (blockMatrix D) a) := by
  rw [crossing_eq]
  exact realisablePassage_crossing D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
    torsion phaseTorsion hadamard ha

end SymPlGH.Paper.StepsFiveWire
