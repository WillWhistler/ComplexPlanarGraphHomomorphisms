module

public import SymPlGH.Paper.Section13WireLabelsPrintedFull
public import SymPlGH.Paper.Section13LabelsPassFull

/-!
# Theorem 13.6 on the colour wire, over the given coefficient field

For the colour wire the conjugation hypothesis of the general label-wire
case follows over an extension closed under complex conjugation. The
finite-lines assumption and the optional torsion assumption are both
made over the given field. In particular no conjugation of that field is
assumed. The extension only changes the scalars available for gadgets.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Evaluation.Structural SymPlGH.Paper.LabelWireLabels
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

section Colour

variable {q : ℕ} {side : Bool} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D₀ : FramedProductData P₀ R₀)

local notation "CJ" => colourWireChart q side
local notation "site" => (fun _ : Fin 1 => side)
local notation "word" => neutralChannelWord side
local notation "pair" => orderedProductChart CJ CJ

open Classical in
/-- **Theorem 13.6, for the colour wire of either side.** Given the
standing periodic Hadamard assumptions and finitely many lines at four
legs of this colour wire, the least expectation, the split model and
the unique atom fixing the unit vector exist. The additional torsion
condition on one-wire endomorphisms gives the partition and the
absolute-value statements. -/
theorem theorem_13_6_colourWire_full [Nonempty (Fin q)]
    (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (hadamard : D₀.presentation.complexMatrix.IsHadamard)
    (finite : FiniteLinesAt D₀.residuePalette word word 0 0) :
    ∃ (L : ExactFieldPresentation) (lift : D₀.presentation.field.K →+* L.K)
      (_keep : ∀ z, L.complexEmbedding (lift z) = D₀.presentation.field.complexEmbedding z),
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      ∃ E, SupportedAnchoredExpectation (I := Fin q) (D₀.residuePalette.coefficientExtend lift)
          word 0 pair E ∧
        (∀ A, SupportedAnchoredExpectation (I := Fin q) (D₀.residuePalette.coefficientExtend lift)
          word 0 pair A → E * A = E ∧ A * E = E) ∧
        Eᵀ = E ∧
        ∃ D : SplitExpectationModel (Fin q) E,
          (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧
          D.commutantChannel ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank
            word word 0 0 pair pair ∧
          ∃ a₀ : Fin D.blockCount,
            (∀ a, D.codeAtom a *ᵥ (1 : Fin q → ℂ) = if a = a₀ then 1 else 0) ∧
            (∀ b : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : Fin q → ℂ) =
              if a = b then 1 else 0) → b = a₀) ∧
            ((∀ M : Matrix (Fin q) (Fin q) ℂ, M ∈ D₀.residuePalette.currentCodeMapBank
                site site 0 0 CJ CJ →
                SymPlGH.HasTorsionRatios (fun p : Fin q × Fin q => M p.1 p.2)) →
              ∃ Q : Finpartition (Finset.univ : Finset (Fin q)),
                Q.parts.card = q / D.blockCount ∧
                (∀ T ∈ Q.parts, T.card = D.blockCount) ∧
                D.codeAtom a₀ = ∑ T ∈ Q.parts, averagingProjection T ∧
                (∀ a x, D.codeAtom a x x = 1 / D.blockCount) ∧
                (∀ a, ∀ T ∈ Q.parts, ∀ x ∈ T, ∀ y ∈ T, ‖D.codeAtom a x y‖ = 1 / D.blockCount) ∧
                (∀ a, ∀ T ∈ Q.parts, ∀ T' ∈ Q.parts, T ≠ T' → ∀ x ∈ T, ∀ y ∈ T',
                  D.codeAtom a x y = 0)) := by
  obtain ⟨L, lift, keep, conj, compatible⟩ := exists_conjugateClosedExtension D₀.presentation.field
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData_coefficientExtend entryPeriod positive periodic lift keep conj
    compatible
  obtain ⟨wire, copy, ones, conjugate⟩ := colourWire_labelData_coefficientExtend (side := side)
    D₀ entryPeriod positive periodic hadamard lift keep conj compatible
  have iso : CJᴴ * CJ = 1 := physicalPinChart_isometry _
  have cup := wireCup_mem_bank_of_copy iso copy ones
  have core := theorem_13_6_printed_full CJ iso inferInstance wire
  rw [SymPlGH.Evaluation.Frames.append_zero_portCurrent] at core
  obtain ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, only, sets⟩ :=
    core copy (Mi.adjoint_mem copy) ones (Mi.adjoint_mem cup) conjugate
      (finiteLinesAt_coefficientExtend (R := D₀.residuePalette) lift finite)
  refine ⟨L, lift, keep, ⟨conj, compatible⟩, E, actual, common, transpose, D, one, size, placed,
    a₀, line, only, fun torsion => ?_⟩
  rw [Fintype.card_fin] at sets
  refine sets fun M hM => ?_
  obtain ⟨G, s, live, read⟩ := exists_of_mem_currentCodeMapBank_coefficientExtend
    (R := D₀.residuePalette) lift keep hM
  have scaled : L.complexEmbedding s • M ∈ D₀.residuePalette.currentCodeMapBank site site 0 0 CJ CJ := by
    refine ⟨G, 1, one_ne_zero, ?_⟩
    rw [read, map_one, one_smul, Matrix.mul_smul, Matrix.smul_mul]
  exact hasTorsionRatios_of_smul ((map_ne_zero _).mpr live) (torsion _ scaled)

end Colour

/-- **Theorem 13.6**, the general label-wire case on any string and the
colour-wire case without an extra conjugation assumption. -/
theorem theorem_13_6_everyField_full :
    type_of% @theorem_13_6_printed_full_at ∧ type_of% @theorem_13_6_colourWire_full :=
  ⟨@theorem_13_6_printed_full_at, @theorem_13_6_colourWire_full⟩

end SymPlGH.TwoSorted
