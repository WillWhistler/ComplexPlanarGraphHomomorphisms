module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearColumnSweepSourceProgram

/-!
# Structural invariants of the dense column/coset sweep

Each active suffix-column update preserves canonical matrix and coset
words, the processed-block cut, and the common factor on the active
matrix block. The source-paid compiler has the exact ordinary fold
result under these hypotheses.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- The paired ordinary column/coset fold retains the structural
invariants needed at the next physical suffix column. -/
theorem denseClearColumnFold_invariants
    (p exponent divisor start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (targets : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hdivisor : divisor ∣ p ^ exponent)
    (hrow : start < system.2.length)
    (hstart : start < system.1)
    (htargets : ∀ target ∈ targets,
      start < target ∧ target < system.1)
    (hseparated : DenseProcessedBlockSeparated start system)
    (hcommon : DenseActiveDivisible divisor start system) :
    ∃ outputSystem : DenseSystemWord,
      ∃ outputCoset : CosetWord,
        foldWords (denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)), targets) =
            (start, (outputSystem, outputCoset)) ∧
        DenseSystemValid (p ^ exponent) outputSystem ∧
        CosetValid (p ^ exponent) outputCoset ∧
        outputSystem.1 = system.1 ∧
        outputSystem.2.length = system.2.length ∧
        outputCoset.1 = outputSystem.1 ∧
        DenseProcessedBlockSeparated start outputSystem ∧
        DenseActiveDivisible divisor start outputSystem := by
  induction targets generalizing system coset with
  | nil =>
      exact ⟨system, coset, rfl, hvalid, hcoset,
        rfl, rfl, hwidth, hseparated, hcommon⟩
  | cons target rest ih =>
      have htarget := htargets target (by simp)
      have hrest : ∀ next ∈ rest,
          start < next ∧ next < system.1 := by
        intro next hnext
        exact htargets next (by simp [hnext])
      let changed :=
        (denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)), target)
      obtain ⟨hcontrol, hvalidNew, hcosetNew,
          hsysWidth, hrows, hcosetWidth, _⟩ :=
        denseClearColumnFoldStep_valid_shape p exponent
          start target system coset hvalid hcoset hwidth
          hrow hstart htarget.2 (Nat.ne_of_lt htarget.1)
      have hchangedSystem : changed.2.1 =
          (denseClearColumnAt p exponent start target system).2 := by
        change ((denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)), target)).2.1 = _
        rw [denseClearColumnFoldStepProgram_run p exponent start
          target system coset hvalid hrow hstart htarget.2]
      have hseparatedNew :
          DenseProcessedBlockSeparated start changed.2.1 := by
        rw [hchangedSystem]
        exact denseClearColumnAt_separated p exponent start target
          system hvalid hstart htarget.2 htarget.1 hseparated
      have hcommonNew :
          DenseActiveDivisible divisor start changed.2.1 := by
        rw [hchangedSystem]
        exact denseClearColumnAt_activeDivisible p exponent
          divisor start target system hvalid hdivisor hstart
          htarget.2 (Nat.le_of_lt htarget.1) hcommon
      have hwidthNew : changed.2.2.1 = changed.2.1.1 := by
        rw [hcosetWidth, hwidth, hsysWidth]
      have hrestNew : ∀ next ∈ rest,
          start < next ∧ next < changed.2.1.1 := by
        intro next hnext
        rw [hsysWidth]
        exact hrest next hnext
      obtain ⟨outputSystem, outputCoset, hfold,
          houtValid, houtCoset, houtWidth, houtRows,
          houtCompatible, houtSeparated, houtCommon⟩ :=
        ih changed.2.1 changed.2.2 hvalidNew hcosetNew
          hwidthNew (by rw [hrows]; exact hrow)
          (by rw [hsysWidth]; exact hstart) hrestNew
          hseparatedNew hcommonNew
      refine ⟨outputSystem, outputCoset, ?_, houtValid,
        houtCoset, ?_, ?_, houtCompatible,
        houtSeparated, houtCommon⟩
      · change foldWords
          (denseClearColumnFoldStepProgram p exponent).run
            ((denseClearColumnFoldStepProgram p exponent).run
              ((start, (system, coset)), target), rest) = _
        rw [show (denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)), target) = changed from rfl]
        rw [← hcontrol] at hfold
        exact hfold
      · exact houtWidth.trans hsysWidth
      · exact houtRows.trans hrows

/-- The complete source-paid column sweep retains the processed
block, active common factor, and canonical matrix/coset shape. -/
theorem denseClearColumnSuffixProgram_invariants
    (p exponent divisor start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hdivisor : divisor ∣ p ^ exponent)
    (hrow : start < system.2.length)
    (hstart : start < system.1)
    (hseparated : DenseProcessedBlockSeparated start system)
    (hcommon : DenseActiveDivisible divisor start system) :
    ∃ outputSystem : DenseSystemWord,
      ∃ outputCoset : CosetWord,
        (denseClearColumnSuffixProgram p exponent).run
          (start, (system, coset)) =
            (256 * (natBitEncoding.size (p ^ exponent) + 2) *
              ((prodBitEncoding natBitEncoding
                (prodBitEncoding
                  (prodBitEncoding unaryNatBitEncoding
                    (listBitEncoding (prodBitEncoding
                      (listBitEncoding natBitEncoding)
                        natBitEncoding))) cosetEncoding)).size
                  (start, (system, coset)) + 1) ^ 3,
              (start, (outputSystem, outputCoset))) ∧
        DenseSystemValid (p ^ exponent) outputSystem ∧
        CosetValid (p ^ exponent) outputCoset ∧
        outputSystem.1 = system.1 ∧
        outputSystem.2.length = system.2.length ∧
        outputCoset.1 = outputSystem.1 ∧
        DenseProcessedBlockSeparated start outputSystem ∧
        DenseActiveDivisible divisor start outputSystem := by
  obtain ⟨outputSystem, outputCoset, hfold, houtValid,
      houtCoset, houtWidth, houtRows, houtCompatible,
      houtSeparated, houtCommon⟩ :=
    denseClearColumnFold_invariants p exponent divisor start
      system coset
      (denseSuffixColumnTargetsProgram.run (start, system.1))
      hvalid hcoset hwidth hdivisor hrow hstart
      (fun target hmem =>
        denseSuffixColumnTargetsProgram_bounds start system.1
          target hmem) hseparated hcommon
  refine ⟨outputSystem, outputCoset, ?_, houtValid,
    houtCoset, houtWidth, houtRows, houtCompatible,
    houtSeparated, houtCommon⟩
  rw [denseClearColumnSuffixProgram_run p exponent start
    system coset hvalid hcoset hwidth hrow hstart, hfold]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
