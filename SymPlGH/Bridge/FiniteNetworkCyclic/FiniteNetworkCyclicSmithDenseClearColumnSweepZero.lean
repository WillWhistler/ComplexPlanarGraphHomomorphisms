module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearColumnSweepInvariant

/-!
# Pivot-row zeros after the dense column/coset sweep

Each physical suffix column is changed once. Later column operations
leave every other literal coefficient untouched. The pivot entry in
the source column is unchanged, so the minimum-valuation clearing
scalar remains valid throughout the sweep.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- If a column is not among the targets, its literal coefficient
in any physical row is unchanged by the paired ordinary fold. -/
theorem denseClearColumnFold_otherColumn
    (p exponent start row read : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (targets : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hrow : row < system.2.length)
    (hread : read < system.1)
    (htargets : ∀ target ∈ targets,
      start < target ∧ target < system.1)
    (hother : ∀ target ∈ targets, target ≠ read) :
    (((foldWords (denseClearColumnFoldStepProgram p exponent).run
      ((start, (system, coset)), targets)).2.1.2[row]?.getD
        ([], 0)).1[read]?.getD 0) =
      ((system.2[row]?.getD ([], 0)).1[read]?.getD 0) := by
  induction targets generalizing system coset with
  | nil => rfl
  | cons target rest ih =>
      have htarget := htargets target (by simp)
      have htargetOther := hother target (by simp)
      have hrest : ∀ next ∈ rest,
          start < next ∧ next < system.1 := by
        intro next hnext
        exact htargets next (by simp [hnext])
      have hrestOther : ∀ next ∈ rest, next ≠ read := by
        intro next hnext
        exact hother next (by simp [hnext])
      let changed :=
        (denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)), target)
      obtain ⟨hcontrol, hvalidNew, hcosetNew,
          hsysWidth, hrows, hcosetWidth, _⟩ :=
        denseClearColumnFoldStep_valid_shape p exponent
          start target system coset hvalid hcoset hwidth
          hstartRow hstartColumn htarget.2
          (Nat.ne_of_lt htarget.1)
      have hstartRowNew : start < changed.2.1.2.length := by
        rw [hrows]; exact hstartRow
      have hstartColumnNew : start < changed.2.1.1 := by
        rw [hsysWidth]; exact hstartColumn
      have hrowNew : row < changed.2.1.2.length := by
        rw [hrows]; exact hrow
      have hreadNew : read < changed.2.1.1 := by
        rw [hsysWidth]; exact hread
      have hwidthNew : changed.2.2.1 = changed.2.1.1 := by
        rw [hcosetWidth, hwidth, hsysWidth]
      have hrestNew : ∀ next ∈ rest,
          start < next ∧ next < changed.2.1.1 := by
        intro next hnext
        rw [hsysWidth]
        exact hrest next hnext
      have hstep : changed.2.1 =
          (denseClearColumnAt p exponent start target system).2 := by
        change ((denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)), target)).2.1 = _
        rw [denseClearColumnFoldStepProgram_run p exponent start
          target system coset hvalid hstartRow hstartColumn htarget.2]
      have hrowValid := hvalid.2 system.2[row]
        (List.getElem_mem hrow)
      have hreadPhysical : read < system.2[row].1.length := by
        rw [hrowValid.1]
        exact hread
      have hsame :
          ((changed.2.1.2[row]?.getD ([], 0)).1[read]?.getD 0) =
            ((system.2[row]?.getD ([], 0)).1[read]?.getD 0) := by
        rw [hstep, denseClearColumnAt_row p exponent start target
          row system hrow]
        rw [denseColumnAddRow_other (p ^ exponent)
          (denseClearColumnAt p exponent start target system).1
          start target read system.2[row] hreadPhysical
          (Ne.symm htargetOther)]
        simp [List.getElem?_eq_getElem hrow,
          List.getElem?_eq_getElem hreadPhysical]
      change (((foldWords
        (denseClearColumnFoldStepProgram p exponent).run
          ((denseClearColumnFoldStepProgram p exponent).run
            ((start, (system, coset)), target), rest)).2.1.2[row]?.getD
              ([], 0)).1[read]?.getD 0) = _
      rw [show (denseClearColumnFoldStepProgram p exponent).run
        ((start, (system, coset)), target) = changed from rfl]
      rw [← hcontrol] at *
      exact (ih changed.2.1 changed.2.2 hvalidNew hcosetNew
        hwidthNew hstartRowNew hstartColumnNew hrowNew
        hreadNew hrestNew hrestOther).trans hsame

/-- Every distinct physical suffix column has zero pivot-row
coefficient after the ordinary paired sweep. -/
theorem denseClearColumnFold_zero_targets
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (targets : List ℕ)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hstartPhysical : start < system.2[start].1.length)
    (hpivotNonzero : system.2[start].1[start] ≠ 0)
    (hcommon : DenseActiveDivisible
      (p ^ truncatedPVal p exponent system.2[start].1[start])
      start system)
    (htargets : ∀ target ∈ targets,
      start < target ∧ target < system.1)
    (hnodup : targets.Nodup) :
    ∀ target ∈ targets,
      (((foldWords (denseClearColumnFoldStepProgram p exponent).run
        ((start, (system, coset)), targets)).2.1.2[start]?.getD
          ([], 0)).1[target]?.getD 0) = 0 := by
  induction targets generalizing system coset with
  | nil => simp
  | cons target rest ih =>
      have htarget := htargets target (by simp)
      have hrestTargets : ∀ next ∈ rest,
          start < next ∧ next < system.1 := by
        intro next hnext
        exact htargets next (by simp [hnext])
      have hrestNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have htargetNotRest : target ∉ rest :=
        (List.nodup_cons.mp hnodup).1
      have hstartValid := hvalid.2 system.2[start]
        (List.getElem_mem hstartRow)
      have htargetPhysical : target < system.2[start].1.length := by
        rw [hstartValid.1]
        exact htarget.2
      have hdiv : p ^ truncatedPVal p exponent
          system.2[start].1[start] ∣
          system.2[start].1[target] := by
        simpa [List.getElem?_eq_getElem hstartRow,
          List.getElem?_eq_getElem htargetPhysical] using
          hcommon start hstartRow target htarget.2
            (le_refl _) (Nat.le_of_lt htarget.1)
      let changed :=
        (denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)), target)
      obtain ⟨hcontrol, hvalidNew, hcosetNew,
          hsysWidth, hrows, hcosetWidth, _⟩ :=
        denseClearColumnFoldStep_valid_shape p exponent
          start target system coset hvalid hcoset hwidth
          hstartRow hstartColumn htarget.2
          (Nat.ne_of_lt htarget.1)
      have hstartRowNew : start < changed.2.1.2.length := by
        rw [hrows]; exact hstartRow
      have hstartColumnNew : start < changed.2.1.1 := by
        rw [hsysWidth]; exact hstartColumn
      have htargetNew : target < changed.2.1.1 := by
        rw [hsysWidth]; exact htarget.2
      have hwidthNew : changed.2.2.1 = changed.2.1.1 := by
        rw [hcosetWidth, hwidth, hsysWidth]
      have hrestNew : ∀ next ∈ rest,
          start < next ∧ next < changed.2.1.1 := by
        intro next hnext
        rw [hsysWidth]
        exact hrestTargets next hnext
      have hstep : changed.2.1 =
          (denseClearColumnAt p exponent start target system).2 := by
        change ((denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)), target)).2.1 = _
        rw [denseClearColumnFoldStepProgram_run p exponent start
          target system coset hvalid hstartRow hstartColumn htarget.2]
      have hsourceSame :
          ((changed.2.1.2[start]?.getD ([], 0)).1[start]?.getD 0) =
            system.2[start].1[start] := by
        rw [hstep, denseClearColumnAt_row p exponent start target
          start system hstartRow]
        rw [denseColumnAddRow_other (p ^ exponent)
          (denseClearColumnAt p exponent start target system).1
          start target start system.2[start] hstartPhysical
          (Nat.ne_of_lt htarget.1)]
      have hstartValidNew := hvalidNew.2
        changed.2.1.2[start] (List.getElem_mem hstartRowNew)
      have hstartPhysicalNew :
          start < changed.2.1.2[start].1.length := by
        rw [hstartValidNew.1]
        exact hstartColumnNew
      have hsourceSame' :
          changed.2.1.2[start].1[start] =
            system.2[start].1[start] := by
        simpa [List.getElem?_eq_getElem hstartRowNew,
          List.getElem?_eq_getElem hstartPhysicalNew] using
          hsourceSame
      have hpivotNew :
          changed.2.1.2[start].1[start] ≠ 0 := by
        rw [hsourceSame']
        exact hpivotNonzero
      have hcommonNew : DenseActiveDivisible
          (p ^ truncatedPVal p exponent
            changed.2.1.2[start].1[start])
          start changed.2.1 := by
        have hcommonOld := denseClearColumnAt_activeDivisible
          p exponent
          (p ^ truncatedPVal p exponent system.2[start].1[start])
          start target system hvalid
          (Nat.pow_dvd_pow p
            (truncatedPVal_le_exponent p exponent
              system.2[start].1[start]))
          hstartColumn htarget.2
          (Nat.le_of_lt htarget.1) hcommon
        rw [hsourceSame']
        exact hstep.symm ▸ hcommonOld
      have hfirstZero :
          (((changed.2.1.2[start]?.getD ([], 0)).1[target]?.getD
            0)) = 0 := by
        have hzero := denseClearColumnAtProgram_zero p exponent
          start target system hp hexponent hvalid hstartRow
          hstartPhysical htargetPhysical hpivotNonzero hdiv
        rw [denseClearColumnAtProgram_run p exponent start target
          system hvalid hstartRow hstartColumn htarget.2] at hzero
        rw [hstep]
        exact hzero
      intro read hread
      have hreadCases : read = target ∨ read ∈ rest :=
        List.mem_cons.mp hread
      change (((foldWords
        (denseClearColumnFoldStepProgram p exponent).run
          ((denseClearColumnFoldStepProgram p exponent).run
            ((start, (system, coset)), target), rest)).2.1.2[start]?.getD
              ([], 0)).1[read]?.getD 0) = 0
      rw [show (denseClearColumnFoldStepProgram p exponent).run
        ((start, (system, coset)), target) = changed from rfl]
      have hchanged : changed =
          (start, (changed.2.1, changed.2.2)) := by
        apply Prod.ext
        · exact hcontrol
        · cases changed.2
          rfl
      rw [hchanged]
      rcases hreadCases with heq | hmem
      · subst read
        have hunchanged := denseClearColumnFold_otherColumn
          p exponent start start target changed.2.1 changed.2.2
          rest hvalidNew hcosetNew hwidthNew hstartRowNew
          hstartColumnNew hstartRowNew htargetNew hrestNew
          (fun next hnext heq =>
            htargetNotRest (heq ▸ hnext))
        rw [hunchanged]
        exact hfirstZero
      · exact ih changed.2.1 changed.2.2 hvalidNew hcosetNew
          hwidthNew hstartRowNew hstartColumnNew
          hstartPhysicalNew hpivotNew hcommonNew hrestNew
          hrestNodup read hmem

/-- The source-paid column/coset sweep clears every physical
suffix-column entry in the pivot row. -/
theorem denseClearColumnSuffixProgram_zero
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hstartPhysical : start < system.2[start].1.length)
    (hpivotNonzero : system.2[start].1[start] ≠ 0)
    (hcommon : DenseActiveDivisible
      (p ^ truncatedPVal p exponent system.2[start].1[start])
      start system) :
    ∀ target ∈ denseSuffixColumnTargetsProgram.run
        (start, system.1),
      (((((denseClearColumnSuffixProgram p exponent).run
        (start, (system, coset))).2.2.1.2[start]?.getD
          ([], 0)).1[target]?.getD 0)) = 0 := by
  rw [denseClearColumnSuffixProgram_run p exponent start system
    coset hvalid hcoset hwidth hstartRow hstartColumn]
  exact denseClearColumnFold_zero_targets p exponent start system
    coset (denseSuffixColumnTargetsProgram.run (start, system.1))
      hp hexponent hvalid hcoset hwidth hstartRow hstartColumn
      hstartPhysical hpivotNonzero hcommon
      (fun target hmem =>
        denseSuffixColumnTargetsProgram_bounds start system.1
          target hmem)
      (denseSuffixColumnTargetsProgram_nodup start system.1)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
