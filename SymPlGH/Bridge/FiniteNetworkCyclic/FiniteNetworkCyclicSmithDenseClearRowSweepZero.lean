module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearRowSweepCorrect

/-!
# Zero pivot-column entries after the dense row sweep

Each target occurs once in the physical suffix list. Clearing a
target row sets its pivot-column coefficient to zero, and later row
operations leave that row literally unchanged. The result below is
about the ordinary fold; the capped machine has the same output
under its explicit prefix-size premise.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- A row absent from all targets is literally unchanged by the
ordinary source-paid row fold. -/
theorem denseClearRowFold_otherRow
    (p exponent start read : ℕ)
    (system : DenseSystemWord) (targets : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstart : start < system.2.length)
    (hcolumn : start < system.1)
    (hread : read < system.2.length)
    (htargets : ∀ target ∈ targets,
      target < system.2.length)
    (hother : ∀ target ∈ targets, target ≠ read) :
    ((foldWords (denseClearRowFoldStepProgram p exponent).run
        ((start, system), targets)).2.2[read]?.getD ([], 0)) =
      system.2[read] := by
  induction targets generalizing system with
  | nil => simp [foldWords, List.getElem?_eq_getElem hread]
  | cons target rest ih =>
      have htarget := htargets target (by simp)
      have htargetOther := hother target (by simp)
      let changed := (denseClearRowAt p exponent start target system).2
      have hshape := denseClearRowAt_shape p exponent start target system
      have hchangedValid : DenseSystemValid (p ^ exponent) changed :=
        denseSelectedAddSystem_valid (p ^ exponent)
          (denseClearRowAt p exponent start target system).1
          start target system hvalid
      have hstartNew : start < changed.2.length := by
        simpa [changed, hshape.2] using hstart
      have hcolumnNew : start < changed.1 := by
        simpa [changed, hshape.1] using hcolumn
      have hreadNew : read < changed.2.length := by
        simpa [changed, hshape.2] using hread
      have hrestTargets : ∀ next ∈ rest,
          next < changed.2.length := by
        intro next hnext
        simpa [changed, hshape.2] using
          htargets next (by simp [hnext])
      have hrestOther : ∀ next ∈ rest, next ≠ read := by
        intro next hnext
        exact hother next (by simp [hnext])
      have hstep :
          (denseClearRowFoldStepProgram p exponent).run
            ((start, system), target) = (start, changed) :=
        denseClearRowFoldStepProgram_run p exponent start
          target system hvalid hstart htarget hcolumn
      change ((foldWords
          (denseClearRowFoldStepProgram p exponent).run
            ((denseClearRowFoldStepProgram p exponent).run
              ((start, system), target), rest)).2.2[read]?.getD
          ([], 0)) = _
      rw [hstep]
      have hunchanged : changed.2[read] = system.2[read] := by
        simpa [changed, List.getElem?_eq_getElem hreadNew] using
          (denseClearRowAt_otherRow p exponent start target read
            system hread (Ne.symm htargetOther))
      exact (ih changed hchangedValid hstartNew hcolumnNew
        hreadNew hrestTargets hrestOther).trans hunchanged

/-- Every distinct active target is zero in the pivot column after
the ordinary fold. The source pivot row remains unchanged throughout
the row sweep. -/
theorem denseClearRowFold_zero_targets
    (p exponent start : ℕ)
    (system : DenseSystemWord) (targets : List ℕ)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hstartPhysical : start < system.2[start].1.length)
    (hpivotNonzero : system.2[start].1[start] ≠ 0)
    (hcommon : DenseActiveDivisible
      (p ^ truncatedPVal p exponent system.2[start].1[start])
      start system)
    (htargets : ∀ target ∈ targets,
      start < target ∧ target < system.2.length)
    (hnodup : targets.Nodup) :
    ∀ target ∈ targets,
      (((foldWords (denseClearRowFoldStepProgram p exponent).run
        ((start, system), targets)).2.2[target]?.getD
          ([], 0)).1[start]?.getD 0) = 0 := by
  induction targets generalizing system with
  | nil => simp
  | cons target rest ih =>
      have htarget := htargets target (by simp)
      have hrestTargets : ∀ next ∈ rest,
          start < next ∧ next < system.2.length := by
        intro next hnext
        exact htargets next (by simp [hnext])
      have hrestNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have htargetNotRest : target ∉ rest :=
        (List.nodup_cons.mp hnodup).1
      have hstartValid := hvalid.2 system.2[start]
        (List.getElem_mem hstartRow)
      have htargetValid := hvalid.2 system.2[target]
        (List.getElem_mem htarget.2)
      have htargetPhysical : start < system.2[target].1.length := by
        rw [htargetValid.1]
        exact hstartColumn
      have hdiv : p ^ truncatedPVal p exponent
          system.2[start].1[start] ∣
          system.2[target].1[start] := by
        simpa [List.getElem?_eq_getElem htarget.2,
          List.getElem?_eq_getElem htargetPhysical] using
          hcommon target htarget.2 start hstartColumn
            (Nat.le_of_lt htarget.1) (le_refl _)
      let changed := (denseClearRowAt p exponent start target system).2
      have hshape := denseClearRowAt_shape p exponent start target system
      have hchangedValid : DenseSystemValid (p ^ exponent) changed :=
        denseSelectedAddSystem_valid (p ^ exponent)
          (denseClearRowAt p exponent start target system).1
          start target system hvalid
      have hstartNew : start < changed.2.length := by
        simpa [changed, hshape.2] using hstartRow
      have hcolumnNew : start < changed.1 := by
        simpa [changed, hshape.1] using hstartColumn
      have htargetNew : target < changed.2.length := by
        simpa [changed, hshape.2] using htarget.2
      have hrestBounds : ∀ next ∈ rest,
          start < next ∧ next < changed.2.length := by
        intro next hnext
        simpa [changed, hshape.2] using
          hrestTargets next hnext
      have hsourceSame :
          changed.2[start] = system.2[start] := by
        have hunchanged := denseClearRowAt_otherRow p exponent
          start target start system hstartRow
            (Nat.ne_of_lt htarget.1)
        simpa [changed, List.getElem?_eq_getElem hstartNew] using
          hunchanged
      have hstartPhysicalNew : start < changed.2[start].1.length := by
        rw [hsourceSame]
        exact hstartPhysical
      have hpivotNew : changed.2[start].1[start] ≠ 0 := by
        simpa [hsourceSame] using hpivotNonzero
      have hcommonNew : DenseActiveDivisible
          (p ^ truncatedPVal p exponent changed.2[start].1[start])
          start changed := by
        have hcommonOld := denseClearRowAt_activeDivisible p exponent
          (p ^ truncatedPVal p exponent system.2[start].1[start])
          start target system hvalid
          (Nat.pow_dvd_pow p
            (truncatedPVal_le_exponent p exponent
              system.2[start].1[start]))
          hstartRow htarget.2 (Nat.le_of_lt htarget.1) hcommon
        simpa [hsourceSame] using hcommonOld
      have hfirstZero :
          ((changed.2[target]?.getD ([], 0)).1[start]?.getD 0) = 0 := by
        have hzero := denseClearRowAtProgram_zero p exponent
          start target system hp hexponent hvalid hstartRow
          htarget.2 hstartColumn hstartPhysical htargetPhysical
          hpivotNonzero hdiv
        rw [denseClearRowAtProgram_run p exponent start target
          system hvalid hstartRow htarget.2 hstartColumn] at hzero
        exact hzero
      have hstep :
          (denseClearRowFoldStepProgram p exponent).run
            ((start, system), target) = (start, changed) :=
        denseClearRowFoldStepProgram_run p exponent start
          target system hvalid hstartRow htarget.2 hstartColumn
      intro read hread
      have hreadCases : read = target ∨ read ∈ rest :=
        List.mem_cons.mp hread
      change (((foldWords
        (denseClearRowFoldStepProgram p exponent).run
          ((denseClearRowFoldStepProgram p exponent).run
            ((start, system), target), rest)).2.2[read]?.getD
              ([], 0)).1[start]?.getD 0) = 0
      rw [hstep]
      rcases hreadCases with heq | hmem
      · subst read
        have hunchanged := denseClearRowFold_otherRow p exponent
          start target changed rest hchangedValid hstartNew
          hcolumnNew htargetNew
          (fun next hnext => (hrestBounds next hnext).2)
          (fun next hnext h =>
            htargetNotRest (h ▸ hnext))
        rw [hunchanged]
        simpa [List.getElem?_eq_getElem htargetNew] using
          hfirstZero
      · exact ih changed hchangedValid hstartNew hcolumnNew
          hstartPhysicalNew hpivotNew hcommonNew hrestBounds hrestNodup
          read hmem

/-- Physical suffix targets contain no repeated row index. -/
theorem denseSuffixRowTargetsProgram_nodup
    (start : ℕ) (rows : List (List ℕ × ℕ)) :
    (denseSuffixRowTargetsProgram.run (start, rows)).Nodup := by
  rw [denseSuffixRowTargetsProgram_run]
  exact (List.drop_sublist _ _).nodup List.nodup_range

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
