module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticPivot
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairStep

/-!
# Automatic homogeneous prime-power Gram and phase step

The paid selector reads a physical square Gram word and chooses a
unit cyclic diagonal or a unit two-generator principal block. This
module routes the tag to the coupled Gram-and-phase writers.
The output remains a framed physical state; the invariant records a
width drop of one or two. A global iteration and mixed-order Smith
presentation are separate interfaces.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerAutomaticStep := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerAutomaticStep := listBitEncoding N_presentedQuadraticPrimePowerAutomaticStep
abbrev NLL_presentedQuadraticPrimePowerAutomaticStep := listBitEncoding NL_presentedQuadraticPrimePowerAutomaticStep
abbrev Pair_presentedQuadraticPrimePowerAutomaticStep := prodBitEncoding N_presentedQuadraticPrimePowerAutomaticStep N_presentedQuadraticPrimePowerAutomaticStep
abbrev Tag_presentedQuadraticPrimePowerAutomaticStep :=
  prodBitEncoding boolBitEncoding Pair_presentedQuadraticPrimePowerAutomaticStep
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticStep.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
open PresentedQuadraticPrimePowerAutomaticStep
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticStep.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerAutomaticStep (EL P)

/-- One standard-TM2 transition selected from the physical Gram
word. The fixed field root interprets the numeric polarization
entries used by both phase writers. -/
noncomputable def Presentation.quadraticAutomaticStepProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program (List (List ℕ) × List P.K)
      (List (List ℕ) × List P.K)
      (State P) (State P) := by
  let state : Program _ _ (State P) (State P) :=
    Program.identity (State P)
  let gram : Program _ (List (List ℕ))
      (State P) NLL_presentedQuadraticPrimePowerAutomaticStep :=
    projectFirst NLL_presentedQuadraticPrimePowerAutomaticStep (EL P)
  let tag : Program _ (Bool × (ℕ × ℕ))
      (State P) Tag_presentedQuadraticPrimePowerAutomaticStep :=
    (primePowerAutomaticPivotProgram p a hp ha).comp gram
  let pairFlag : Program _ Bool
      (State P) boolBitEncoding :=
    (projectFirst boolBitEncoding Pair_presentedQuadraticPrimePowerAutomaticStep).comp tag
  let positions : Program _ (ℕ × ℕ)
      (State P) Pair_presentedQuadraticPrimePowerAutomaticStep :=
    (projectSecond boolBitEncoding Pair_presentedQuadraticPrimePowerAutomaticStep).comp tag
  let first : Program _ ℕ (State P) N_presentedQuadraticPrimePowerAutomaticStep :=
    (projectFirst N_presentedQuadraticPrimePowerAutomaticStep N_presentedQuadraticPrimePowerAutomaticStep).comp positions
  let cyclic : Program _
      (List (List ℕ) × List P.K)
      (State P) (State P) :=
    (P.quadraticSchurCyclicStepProgram
      p a hp ha root).comp (first.fanout state)
  let pair : Program _
      (List (List ℕ) × List P.K)
      (State P) (State P) :=
    (P.quadraticSchurPairStepProgram
      p a hp ha root).comp (positions.fanout state)
  exact (selectByBool (State P)).comp
    (pairFlag.fanout (pair.fanout cyclic))

/-- The automatic step program selects a pivot and performs the corresponding cyclic or pair Gram
    and phase step. -/
@[simp] theorem Presentation.quadraticAutomaticStepProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (gram : List (List ℕ)) (phases : List P.K) :
    (P.quadraticAutomaticStepProgram
      p a hp ha root).run (gram, phases) =
      let tag :=
        (primePowerAutomaticPivotProgram
          p a hp ha).run gram
      if tag.1 then
        (P.quadraticSchurPairStepProgram
          p a hp ha root).run (tag.2, (gram, phases))
      else
        (P.quadraticSchurCyclicStepProgram
          p a hp ha root).run
            (tag.2.1, (gram, phases)) := by
  simp only [Presentation.quadraticAutomaticStepProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, projectFirst_run,
    projectSecond_run, selectByBool_run]

end SymPlGH.Statement
