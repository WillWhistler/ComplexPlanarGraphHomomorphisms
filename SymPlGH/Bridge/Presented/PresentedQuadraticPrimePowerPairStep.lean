module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairPhaseRow
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerCyclicStep

/-!
# Coupled physical two-generator Schur step

The fixed presented root interprets every canonical numeric Gram
residue as a field polarization value. The paid pair step then writes
the inverse-block Schur Gram matrix and the two-generator normalized
phase row together. It is the pair branch of a homogeneous
prime-power pivot iteration.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerPairStep := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerPairStep := listBitEncoding N_presentedQuadraticPrimePowerPairStep
abbrev NLL_presentedQuadraticPrimePowerPairStep := listBitEncoding NL_presentedQuadraticPrimePowerPairStep
abbrev Pair_presentedQuadraticPrimePowerPairStep := prodBitEncoding N_presentedQuadraticPrimePowerPairStep N_presentedQuadraticPrimePowerPairStep
noncomputable abbrev PresentedQuadraticPrimePowerPairStep.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerPairStep
noncomputable abbrev PresentedQuadraticPrimePowerPairStep.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerPairStep.ELL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerPairStep.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerPairStep (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerPairStep.StepInput {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding Pair_presentedQuadraticPrimePowerPairStep (State P)

/-- A fixed-root pair step prints both Gram and normalized generator
phases from the current physical state. -/
noncomputable def Presentation.quadraticSchurPairStepProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program ((ℕ × ℕ) ×
      (List (List ℕ) × List P.K))
      (List (List ℕ) × List P.K)
      (StepInput P) (State P) := by
  let pair : Program _ (ℕ × ℕ)
      (StepInput P) Pair_presentedQuadraticPrimePowerPairStep :=
    projectFirst Pair_presentedQuadraticPrimePowerPairStep (State P)
  let state : Program _
      (List (List ℕ) × List P.K)
      (StepInput P) (State P) :=
    projectSecond Pair_presentedQuadraticPrimePowerPairStep (State P)
  let gram : Program _ (List (List ℕ))
      (StepInput P) NLL_presentedQuadraticPrimePowerPairStep :=
    (projectFirst NLL_presentedQuadraticPrimePowerPairStep (EL P)).comp state
  let phases : Program _ (List P.K)
      (StepInput P) (EL P) :=
    (projectSecond NLL_presentedQuadraticPrimePowerPairStep (EL P)).comp state
  let polar : Program _ (List (List P.K))
      (StepInput P) (ELL P) :=
    (P.quadraticSchurPolarRowsProgram
      p a root).comp gram
  let newGram : Program _ (List (List ℕ))
      (StepInput P) NLL_presentedQuadraticPrimePowerPairStep :=
    (primePowerPairSchurMatrixProgram p a hp ha).comp
      (pair.fanout gram)
  let newPhases : Program _ (List P.K)
      (StepInput P) (EL P) :=
    (P.quadraticPairPhysicalPhaseRowProgram
      p a hp ha).comp
        (pair.fanout
          (gram.fanout (phases.fanout polar)))
  exact newGram.fanout newPhases

/-- The pair step program performs the two-generator Schur step on the Gram rows and phases. -/
@[simp] theorem Presentation.quadraticSchurPairStepProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (first second : ℕ)
    (gram : List (List ℕ))
    (phases : List P.K) :
    (P.quadraticSchurPairStepProgram
      p a hp ha root).run
        ((first, second), (gram, phases)) =
      ((primePowerPairSchurMatrixProgram
        p a hp ha).run ((first, second), gram),
       (P.quadraticPairPhysicalPhaseRowProgram
        p a hp ha).run
          ((first, second),
            (gram, (phases,
              (P.quadraticSchurPolarRowsProgram
                p a root).run gram)))) := by
  simp [Presentation.quadraticSchurPairStepProgram]

/-- Both physical tables remain aligned and their shared width
decreases by two when the selected positions are distinct. -/
theorem Presentation.quadraticSchurPairStepProgram_shape
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (width first second : ℕ)
    (gram : List (List ℕ)) (phases : List P.K)
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hphases : phases.length = width)
    (hfirst : first < width)
    (hsecond : second < width)
    (hdistinct : first ≠ second) :
    let output :=
      (P.quadraticSchurPairStepProgram
        p a hp ha root).run
          ((first, second), (gram, phases))
    PrimePowerSquareGramWord (p ^ a)
      (width - 2) output.1 ∧
      output.2.length = width - 2 := by
  rw [P.quadraticSchurPairStepProgram_run]
  constructor
  · exact primePowerPairSchurMatrixProgram_square
      p a hp ha width first second gram
      hgram hfirst hsecond hdistinct
  · rw [P.quadraticPairPhysicalPhaseRowProgram_length]
    · exact hphases ▸ rfl
    · simpa [hphases] using hfirst
    · simpa [hphases] using hsecond
    · exact hdistinct

end SymPlGH.Statement
