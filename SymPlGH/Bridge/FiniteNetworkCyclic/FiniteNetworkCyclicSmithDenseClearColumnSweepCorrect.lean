module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearColumnSweep

/-!
# Canonical shape through a dense column/coset sweep

On valid fixed-width systems and valid same-width cosets, each
physical suffix-column step preserves the matrix dimensions and the
coset's offset and generator frames. This supplies the uniform shape
used by a source-relative cap for the combined fold state.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- One column/coset step retains both canonical validity predicates,
the same matrix shape, and the same coset generator count. -/
theorem denseClearColumnFoldStep_valid_shape
    (p exponent start target : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hrow : start < system.2.length)
    (hstart : start < system.1)
    (htarget : target < system.1)
    (hdistinct : start ≠ target) :
    let output := (denseClearColumnFoldStepProgram p exponent).run
      ((start, (system, coset)), target)
    output.1 = start ∧
      DenseSystemValid (p ^ exponent) output.2.1 ∧
      CosetValid (p ^ exponent) output.2.2 ∧
      output.2.1.1 = system.1 ∧
      output.2.1.2.length = system.2.length ∧
      output.2.2.1 = coset.1 ∧
      output.2.2.2.2.length = coset.2.2.length := by
  let sourceIndex : Fin coset.1 :=
    ⟨start, by rw [hwidth]; exact hstart⟩
  let targetIndex : Fin coset.1 :=
    ⟨target, by rw [hwidth]; exact htarget⟩
  have hne : sourceIndex ≠ targetIndex := by
    intro heq
    exact hdistinct (congrArg Fin.val heq)
  let scalar := (denseClearColumnAt p exponent start target system).1
  have hsystem : DenseSystemValid (p ^ exponent)
      (denseClearColumnAt p exponent start target system).2 :=
    denseColumnAddSystem_valid (p ^ exponent) scalar system
      hvalid ⟨start, hstart⟩ ⟨target, htarget⟩
      (by intro heq; exact hdistinct (congrArg Fin.val heq))
  have hcosetPrinted :
      (cyclicColumnBackwardCosetProgram (p ^ exponent)).run
        (((scalar, start), target), coset) =
      columnBackwardCoset (p ^ exponent) coset hcoset.1
        sourceIndex targetIndex (scalar : ZMod (p ^ exponent))
          hne := by
    exact cyclicColumnBackwardCosetProgram_run_eq
      (p ^ exponent) scalar coset hcoset
        sourceIndex targetIndex hne
  have hcosetValid : CosetValid (p ^ exponent)
      ((cyclicColumnBackwardCosetProgram (p ^ exponent)).run
        (((scalar, start), target), coset)) := by
    rw [hcosetPrinted]
    exact columnBackwardCoset_valid (p ^ exponent) coset
      hcoset sourceIndex targetIndex
        (scalar : ZMod (p ^ exponent)) hne
  rw [denseClearColumnFoldStepProgram_run p exponent start target
    system coset hvalid hrow hstart htarget]
  refine ⟨rfl, hsystem, hcosetValid, rfl, ?_, ?_, ?_⟩
  · simp [denseClearColumnAt, denseColumnAddSystem]
  · rw [hcosetPrinted]
    rfl
  · rw [hcosetPrinted]
    simp [columnBackwardCoset]

/-- Every physical suffix-column prefix retains canonical matrix
and coset words with the original dimensions and row count. -/
theorem denseClearColumnFold_valid_shape
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (targets : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hrow : start < system.2.length)
    (hstart : start < system.1)
    (htargets : ∀ target ∈ targets,
      start < target ∧ target < system.1) :
    ∃ outputSystem : DenseSystemWord,
      ∃ outputCoset : CosetWord,
        foldWords (denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)), targets) =
            (start, (outputSystem, outputCoset)) ∧
        DenseSystemValid (p ^ exponent) outputSystem ∧
        CosetValid (p ^ exponent) outputCoset ∧
        outputSystem.1 = system.1 ∧
        outputSystem.2.length = system.2.length ∧
        outputCoset.1 = coset.1 ∧
        outputCoset.1 = outputSystem.1 := by
  induction targets generalizing system coset with
  | nil =>
      exact ⟨system, coset, rfl, hvalid, hcoset,
        rfl, rfl, rfl, hwidth⟩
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
      have hrowNew : start < changed.2.1.2.length := by
        rw [hrows]
        exact hrow
      have hstartNew : start < changed.2.1.1 := by
        rw [hsysWidth]
        exact hstart
      have hwidthNew : changed.2.2.1 = changed.2.1.1 := by
        rw [hcosetWidth, hwidth, hsysWidth]
      have hrestNew : ∀ next ∈ rest,
          start < next ∧ next < changed.2.1.1 := by
        intro next hnext
        rw [hsysWidth]
        exact hrest next hnext
      obtain ⟨outputSystem, outputCoset, hfold,
          houtValid, houtCoset, houtWidth, houtRows,
          houtCosetWidth, houtCompatible⟩ :=
        ih changed.2.1 changed.2.2 hvalidNew hcosetNew
          hwidthNew hrowNew hstartNew hrestNew
      refine ⟨outputSystem, outputCoset, ?_, houtValid,
        houtCoset, ?_, ?_, ?_, houtCompatible⟩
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
      · exact houtCosetWidth.trans hcosetWidth

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
