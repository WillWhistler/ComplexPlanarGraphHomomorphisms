module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTGuardedMergeExact
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Costed composition contract for cyclic CRT solvers

A source-paid physical printer for the canonical coset merge turns
the guarded pair of fixed-modulus solvers into an exact solver at the
coprime product modulus. Its semantic requirement applies to valid
component cosets. A malformed encoded pair may declare
a width much larger than its physical payload, so its output is free
to be short.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable abbrev FiniteNetworkCyclicCRTMergeComposition.Pair :=
  prodBitEncoding cosetEncoding cosetEncoding
open FiniteNetworkCyclicCRTMergeComposition

/-- Compose the source guard, both component solvers and any costed
printer for their merged coset. -/
noncomputable def cyclicCRTMergeCompositionProgram
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n)
    (merge : Program (CosetWord × CosetWord) CosetWord
      Pair cosetEncoding) :
    Program SystemWord (Option CosetWord)
      sizedSystemEncoding
      (optionBitEncoding cosetEncoding) :=
  (mapOptionProgram merge
    ((0, ([], [])), (0, ([], [])))).comp
      (cyclicCRTGuardedPairProgram left right)

/-- The merge composition program merges the results of the guarded pair. -/
@[simp] theorem cyclicCRTMergeCompositionProgram_run
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n)
    (merge : Program (CosetWord × CosetWord) CosetWord
      Pair cosetEncoding)
    (system : SystemWord) :
    (cyclicCRTMergeCompositionProgram
      left right merge).run system =
      ((cyclicCRTGuardedPairProgram left right).run
        system).map merge.run := by
  simp [cyclicCRTMergeCompositionProgram]

/-- An exact costed merge printer on canonical component pairs supplies a complete
product-modulus solver, including malformed-input rejection. -/
noncomputable def cyclicCRTSizedSolverOfMergeProgram
    {m n : ℕ} (hcoprime : m.Coprime n)
    (left : SizedSolver m) (right : SizedSolver n)
    (merge : Program (CosetWord × CosetWord) CosetWord
      Pair cosetEncoding)
    (hmerge : ∀ cosets : CosetWord × CosetWord,
      CosetValid m cosets.1 →
      CosetValid n cosets.2 →
      merge.run cosets =
        crtMergeCoset m n hcoprime cosets.1 cosets.2) :
    SizedSolver (m * n) where
  positive := Nat.mul_pos left.positive right.positive
  solve := cyclicCRTMergeCompositionProgram left right merge
  noneIff := by
    intro system
    rw [cyclicCRTMergeCompositionProgram_run]
    cases hguard :
        (cyclicCRTGuardedPairProgram left right).run
          system with
    | none =>
      have hnone :=
        (cyclicCRTGuardedPairProgram_none_iff
          hcoprime left right system).1 hguard
      simp only [Option.map_none, true_iff]
      exact hnone
    | some cosets =>
      have hsolution :
          ∃ labels : List ℕ,
            SystemSolution (m * n) system labels := by
        by_contra hnone
        have hguardNone :=
          (cyclicCRTGuardedPairProgram_none_iff
            hcoprime left right system).2 hnone
        rw [hguard] at hguardNone
        cases hguardNone
      simp only [Option.map_some,
        Option.some_ne_none, false_iff]
      exact not_not.mpr hsolution
  someValid := by
    intro system output hrun
    rw [cyclicCRTMergeCompositionProgram_run] at hrun
    cases hguard :
        (cyclicCRTGuardedPairProgram left right).run
          system with
    | none =>
      simp only [hguard, Option.map_none] at hrun
      cases hrun
    | some cosets =>
      simp only [hguard, Option.map_some] at hrun
      obtain ⟨_, _, _,
        hleftValid, hrightValid⟩ :=
        cyclicCRTGuardedPairProgram_someValid
          left right system cosets hguard
      rw [hmerge cosets hleftValid hrightValid] at hrun
      cases hrun
      exact cyclicCRTGuardedPair_mergeValid
        hcoprime left right system cosets hguard
  someExact := by
    intro system output hrun labels
    rw [cyclicCRTMergeCompositionProgram_run] at hrun
    cases hguard :
        (cyclicCRTGuardedPairProgram left right).run
          system with
    | none =>
      simp only [hguard, Option.map_none] at hrun
      cases hrun
    | some cosets =>
      simp only [hguard, Option.map_some] at hrun
      obtain ⟨_, _, _,
        hleftValid, hrightValid⟩ :=
        cyclicCRTGuardedPairProgram_someValid
          left right system cosets hguard
      rw [hmerge cosets hleftValid hrightValid] at hrun
      cases hrun
      exact cyclicCRTGuardedPair_mergeExact
        hcoprime left right system cosets hguard labels

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
