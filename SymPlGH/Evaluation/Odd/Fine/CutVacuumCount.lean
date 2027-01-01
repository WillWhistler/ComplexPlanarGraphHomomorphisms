module

public import SymPlGH.Evaluation.Odd.Fine.CutVacuumClosure
public import SymPlGH.Evaluation.Odd.Structure.VacuumCentreFibreCount

/-!
# The vacuum of a cut as a range vacuum, with the count of its blocks (Lemma 15.17)

Lemma 15.17 (the graded-simple blocks `B_i`, `i` in a finite set `I`, of the vacuum; `Z` is, in
`ω`, the projection onto the span of the block units; positive partial traces in
`ω` are ordinary partial traces).

`VacuumCrossings.exists_vacuumRangeCentre_count`: the range vacuum of `exists_vacuumRangeCentre`, and the closure of
its centre projection by the cup of the vacuum is the number of its blocks: `cl(Z) = |I| · 1`. In the super fibre
`ω` the closure is `Tr ω(Z)` (`closure_reading`), which counts the blocks (`exists_vacuumCentre_of_reading_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace VacuumCrossings

variable {K : CutVacua D} (Cr : VacuumCrossings K) (rows : ∀ X : C, D.toComplexDagger.RowState X)
  (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

include rows fin in
/-- **The vacuum of a cut as a range vacuum of the host, with the count of its blocks** (Lemma 15.17): as
`exists_vacuumRangeCentre`, and the closure of the centre projection `Z` by the cup of the vacuum is
`|I| · 1` for the number `|I|` of blocks of the `VacuumBlocksRead`. -/
theorem exists_vacuumRangeCentre_count (hclos : Cr.CupClosures)
    (hG : (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of Cr.vacG ^ (n + 1)).asHom).Finite) :
    ∃ (V : RangeCentre D K.hostObj) (W : VacuumBlocksRead), V.e = K.vacE ∧ V.mul = K.vacMul ∧
      V.unit = K.vacUnit ∧ V.self = Cr.vacSelf ∧ V.dB = (W.dB : ℝ) ∧
      frobeniusClosure D K.vacMul K.vacUnit Cr.vacZ = (W.r : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨ω⟩ := Cr.exists_vacuumFibre rows fin
  have hG' := finitePowerRays_of_reading ω (Cr.vacuumReading rows fin) (Cr.vacuumReading_injective rows fin)
    (Cr.vacuumReading_comp rows fin) (centreDiagram (Cr.vacuumPassage rows fin).toFrobeniusAlgebra)
    (by rw [Cr.reading_centreDiagram rows fin]; exact hG)
  obtain ⟨Vc, W, hV, hdB, hr⟩ := exists_vacuumCentre_of_reading_count ω (Cr.vacuumPassage rows fin) rfl
    (Cr.vacuum_unitNorm rows fin ω hclos) (Cr.vacuum_n_ne_zero rows fin ω) hG'
  have hcl0 : frobeniusClosure D K.vacMul K.vacUnit (Cr.vacuumReading rows fin
      (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit)) =
        (ω.map (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit)).trace •
          𝟙 (𝟙_ C) :=
    (Cr.closure_reading rows fin ω hclos _).1
  have hcl : frobeniusClosure D K.vacMul K.vacUnit Cr.vacZ = (W.r : ℂ) • 𝟙 (𝟙_ C) := by
    rw [← Cr.reading_sepMor rows fin, hcl0, hr]
  obtain ⟨V', dB, dB_pos, hca, hcc⟩ := Vc
  dsimp only at hV hdB
  subst hV
  exact ⟨((VacuumCentre.realize ⟨Cr.vacuumPassage rows fin, dB, dB_pos, hca, hcc⟩).toRangeCentre.collapse
    rfl).collapse rfl |>.toAmbient, W, rfl, Cr.vacuumRangePassage_mul rows fin, Cr.vacuumRangePassage_unit rows fin,
    Cr.vacuumRangePassage_self rows fin, hdB, hcl⟩

end VacuumCrossings

end SymPlGH.Evaluation.Odd.Fine
