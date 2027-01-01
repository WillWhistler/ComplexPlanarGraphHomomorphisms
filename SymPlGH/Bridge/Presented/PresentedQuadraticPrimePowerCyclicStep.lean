module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPhaseRow
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Coupled physical cyclic Gram and phase step

The fixed presented root turns each canonical numeric Gram entry into
its field-valued polarization. The paid cyclic step then writes both
the Schur Gram remainder and the shifted normalized generator phases.
It is the state transition for a homogeneous prime-power cyclic pivot.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerCyclicStep := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerCyclicStep := listBitEncoding N_presentedQuadraticPrimePowerCyclicStep
abbrev NLL_presentedQuadraticPrimePowerCyclicStep := listBitEncoding NL_presentedQuadraticPrimePowerCyclicStep
noncomputable abbrev PresentedQuadraticPrimePowerCyclicStep.E {d : ℕ} (P : Presentation d) := P.bitEncoding
open PresentedQuadraticPrimePowerCyclicStep
noncomputable abbrev PresentedQuadraticPrimePowerCyclicStep.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerCyclicStep.ELL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerCyclicStep.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerCyclicStep (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerCyclicStep.StepInput {d : ℕ} (P : Presentation d) :=
  prodBitEncoding N_presentedQuadraticPrimePowerCyclicStep (State P)

/-- Fixed-root field value of one canonical numeric Gram residue. -/
noncomputable def Presentation.quadraticSchurPolarEntryProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (root : P.K) :
    Program ℕ P.K N_presentedQuadraticPrimePowerCyclicStep (E P) := by
  let rootValue : Program ℕ P.K N_presentedQuadraticPrimePowerCyclicStep (E P) :=
    constant N_presentedQuadraticPrimePowerCyclicStep (E P) root
  let markers : Program ℕ (List Unit) N_presentedQuadraticPrimePowerCyclicStep
      (listBitEncoding unitBitEncoding) :=
    fixedSchurPowerMarkersProgram (p ^ a) id
  exact P.fieldPowerMarkersProgram.comp
    (rootValue.fanout markers)

/-- The polar entry program computes the root to the value. -/
theorem Presentation.quadraticSchurPolarEntryProgram_canonical
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (root : P.K)
    (value : ℕ) (hvalue : value < p ^ a) :
    (P.quadraticSchurPolarEntryProgram p a root).run value =
      root ^ value := by
  simp [Presentation.quadraticSchurPolarEntryProgram,
    fixedSchurPowerMarkersProgram_canonical, hvalue]

/-- Print the complete field polarization table from a physically
framed numeric Gram matrix. The root and prime power are fixed with
the standard-TM2 program. -/
noncomputable def Presentation.quadraticSchurPolarRowsProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (root : P.K) :
    Program (List (List ℕ)) (List (List P.K))
      NLL_presentedQuadraticPrimePowerCyclicStep (ELL P) :=
  mapFramedList (mapFramedList
    (P.quadraticSchurPolarEntryProgram p a root))

/-- The polar rows program applies the polar entry program to each entry. -/
@[simp] theorem Presentation.quadraticSchurPolarRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (root : P.K)
    (rows : List (List ℕ)) :
    (P.quadraticSchurPolarRowsProgram p a root).run rows =
      rows.map fun row => row.map
        (P.quadraticSchurPolarEntryProgram p a root).run := by
  simp [Presentation.quadraticSchurPolarRowsProgram]

/-- On Gram rows whose entries are residues below `p ^ a`, the polar rows program replaces each
    entry `v` by `root ^ v`. -/
theorem Presentation.quadraticSchurPolarRowsProgram_canonical
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (root : P.K)
    (rows : List (List ℕ))
    (hrows : ∀ row ∈ rows, ∀ value ∈ row,
      value < p ^ a) :
    (P.quadraticSchurPolarRowsProgram p a root).run rows =
      rows.map fun row => row.map fun value => root ^ value := by
  rw [P.quadraticSchurPolarRowsProgram_run]
  apply List.map_congr_left
  intro row hrow
  apply List.map_congr_left
  intro value hvalue
  exact P.quadraticSchurPolarEntryProgram_canonical
    p a root value (hrows row hrow value hvalue)

/-- One paid cyclic state transition on the physical Gram and
generator-phase rows. The fixed root rebuilds all polarization values
needed by the field phase update. -/
noncomputable def Presentation.quadraticSchurCyclicStepProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program (ℕ × (List (List ℕ) × List P.K))
      (List (List ℕ) × List P.K)
      (StepInput P) (State P) := by
  let pivot : Program _ ℕ (StepInput P) N_presentedQuadraticPrimePowerCyclicStep :=
    projectFirst N_presentedQuadraticPrimePowerCyclicStep (State P)
  let state : Program _ (List (List ℕ) × List P.K)
      (StepInput P) (State P) :=
    projectSecond N_presentedQuadraticPrimePowerCyclicStep (State P)
  let gram : Program _ (List (List ℕ))
      (StepInput P) NLL_presentedQuadraticPrimePowerCyclicStep :=
    (projectFirst NLL_presentedQuadraticPrimePowerCyclicStep (EL P)).comp state
  let phases : Program _ (List P.K)
      (StepInput P) (EL P) :=
    (projectSecond NLL_presentedQuadraticPrimePowerCyclicStep (EL P)).comp state
  let polar : Program _ (List (List P.K))
      (StepInput P) (ELL P) :=
    (P.quadraticSchurPolarRowsProgram p a root).comp gram
  let newGram : Program _ (List (List ℕ))
      (StepInput P) NLL_presentedQuadraticPrimePowerCyclicStep :=
    (primePowerSchurMatrixProgram p a hp ha).comp
      (pivot.fanout gram)
  let newPhases : Program _ (List P.K)
      (StepInput P) (EL P) :=
    (P.quadraticSchurPhysicalPhaseRowProgram p a hp ha).comp
      (pivot.fanout (gram.fanout (phases.fanout polar)))
  exact newGram.fanout newPhases

/-- The cyclic step program performs the Schur step at one cyclic pivot on the Gram rows and
    phases. -/
@[simp] theorem Presentation.quadraticSchurCyclicStepProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (pivot : ℕ)
    (gram : List (List ℕ)) (phases : List P.K) :
    (P.quadraticSchurCyclicStepProgram p a hp ha root).run
        (pivot, (gram, phases)) =
      ((primePowerSchurMatrixProgram p a hp ha).run
          (pivot, gram),
        (P.quadraticSchurPhysicalPhaseRowProgram
          p a hp ha).run
            (pivot, (gram,
              (phases,
                (P.quadraticSchurPolarRowsProgram
                  p a root).run gram)))) := by
  simp [Presentation.quadraticSchurCyclicStepProgram]

/-- One cyclic step preserves canonical square shape and phase-row
alignment while strictly decreasing their shared width. -/
theorem Presentation.quadraticSchurCyclicStepProgram_shape
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (width pivot : ℕ)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord (p ^ a) width gram)
    (hphases : phases.length = width)
    (hpivot : pivot < width) :
    let output :=
      (P.quadraticSchurCyclicStepProgram
        p a hp ha root).run (pivot, (gram, phases))
    PrimePowerSquareGramWord (p ^ a) (width - 1)
      output.1 ∧ output.2.length = width - 1 := by
  rw [P.quadraticSchurCyclicStepProgram_run]
  constructor
  · exact primePowerSchurMatrixProgram_square
      p a hp ha width pivot gram hgram hpivot
  · rw [P.quadraticSchurPhysicalPhaseRowProgram_length]
    · exact hphases ▸ rfl
    · simpa [hphases] using hpivot

end SymPlGH.Statement
