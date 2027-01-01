module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotTraceClient
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnInverseReplayMembership
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnForwardWordComparison

/-!
# Numeric solution transport for recorded dense Smith controls

The label operation recorded for a column shear agrees exactly with
the matrix solution change of variables. The selected relocation
swap has the same property. These statements use no seed coset.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- A recorded column-clearing control transports the complete
dense solution predicate at every canonical label word. -/
theorem denseClearColumnAt_replay_solution_iff
    (p exponent source target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hrow : source < system.2.length)
    (hsource : source < system.1)
    (htarget : target < system.1)
    (hdistinct : source ≠ target)
    (labels : List ℕ)
    (hlength : labels.length = system.1)
    (hbound : ∀ label ∈ labels, label < p ^ exponent) :
    let scalar := (denseClearColumnAt p exponent source target
      system).1
    DenseSystemSolution (p ^ exponent)
        ((denseClearColumnAtProgram p exponent).run
          ((source, target), system)).2 labels ↔
      DenseSystemSolution (p ^ exponent) system
        (inverseColumnReplayLabelStep (p ^ exponent) labels
          (false, ((scalar, source), target))) := by
  let sourceIndex : Fin system.1 := ⟨source, hsource⟩
  let targetIndex : Fin system.1 := ⟨target, htarget⟩
  have hne : sourceIndex ≠ targetIndex := by
    intro heq
    exact hdistinct (congrArg Fin.val heq)
  let word : CanonicalLabelWord (p ^ exponent) system.1 :=
    ⟨labels, hlength, hbound⟩
  have hstep := (denseClearColumnAtProgram_valid_solution_iff
    p exponent source target system hvalid hrow sourceIndex
      targetIndex rfl rfl hne word).2
  have hscalar : ((denseClearColumnAtProgram p exponent).run
      ((source, target), system)).1 =
        (denseClearColumnAt p exponent source target system).1 := by
    rw [denseClearColumnAtProgram_run p exponent source target
      system hvalid hrow hsource htarget]
  rw [hscalar] at hstep
  have hlabel : inverseColumnReplayLabelStep (p ^ exponent)
      labels (false,
        (((denseClearColumnAt p exponent source target
          system).1, source), target)) =
      (columnForwardNumericWordEquiv (p ^ exponent) system.1
        hvalid.1 sourceIndex targetIndex
        ((denseClearColumnAt p exponent source target system).1 :
          ZMod (p ^ exponent)) hne word).val := by
    change (cyclicColumnForwardFramedWordProgram
      (p ^ exponent)).run
        ((((denseClearColumnAt p exponent source target
          system).1, source), target), labels) = _
    rw [cyclicColumnForwardFramedWordProgram_run_eq
      (p ^ exponent) system.1
      (denseClearColumnAt p exponent source target system).1
      hvalid.1 sourceIndex targetIndex hne labels hlength hbound]
    exact columnForwardWord_eq_numericEquiv
      (p ^ exponent) system.1 hvalid.1 sourceIndex targetIndex
      (denseClearColumnAt p exponent source target system).1
      hne word
  change DenseSystemSolution (p ^ exponent)
      ((denseClearColumnAtProgram p exponent).run
        ((source, target), system)).2 labels ↔
    DenseSystemSolution (p ^ exponent) system
      (inverseColumnReplayLabelStep (p ^ exponent) labels
        (false, (((denseClearColumnAt p exponent source target
          system).1, source), target)))
  rw [hlabel]
  simpa only [word, Subtype.coe_mk] using hstep

/-- The selected column swap in a successful pivot carries the
same old-coordinate label map as its printed replay entry. -/
theorem densePivotRelocate_replay_solution_iff
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent)
    (labels : List ℕ)
    (hlength : labels.length = system.1)
    (hbound : ∀ label ∈ labels, label < p ^ exponent) :
    let relocated := (densePivotRelocateProgram p exponent).run
      (start, system)
    DenseSystemSolution (p ^ exponent) relocated.2 labels ↔
      DenseSystemSolution (p ^ exponent) system
        (inverseColumnReplayLabelStep (p ^ exponent) labels
          (true, ((0, relocated.1.2.2.1), start))) := by
  have hselection :
      ((densePivotRelocateProgram p exponent).run
        (start, system)).1 =
      (densePivotSelectProgram p exponent).run
        (start, system) := by
    rw [densePivotRelocateProgram_run]
    rfl
  change DenseSystemSolution (p ^ exponent)
      ((densePivotRelocateProgram p exponent).run
        (start, system)).2 labels ↔
    DenseSystemSolution (p ^ exponent) system
      (inverseColumnReplayLabelStep (p ^ exponent) labels
        (true, ((0,
          ((densePivotRelocateProgram p exponent).run
            (start, system)).1.2.2.1), start)))
  rw [hselection]
  have h := densePivotRelocateProgram_solution_iff
    p exponent start system hvalid hfound labels hlength hbound
  simpa only [inverseColumnReplayLabelStep,
    ↓reduceIte] using h

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
