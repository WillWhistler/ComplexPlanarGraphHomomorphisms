module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnInverseReplayMembership
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnSolverIntegration
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotColumnReplayProgram

/-!
# Surjectivity of the recorded Smith label transcript

Every recorded swap and shear is a bijection on canonical label
words. This supplies the converse direction needed when a replayed
coset is tested at an arbitrary original-coordinate label word.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A valid recorded operation has a canonical preimage for every
canonical output label word. -/
theorem inverseColumnReplayLabelStep_surjective
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (entry : DensePivotReplayEntry)
    (hentry : InverseColumnReplayEntryValid count entry)
    (labels : List ℕ)
    (hlength : labels.length = count)
    (hbound : ∀ value ∈ labels, value < modulus) :
    ∃ prior : List ℕ,
      prior.length = count ∧
      (∀ value ∈ prior, value < modulus) ∧
      inverseColumnReplayLabelStep modulus prior entry = labels := by
  rcases entry with ⟨tag, ⟨⟨scalar, source⟩, target⟩⟩
  obtain ⟨hsource, htarget, hdistinct⟩ := hentry
  let sourceIndex : Fin count := ⟨source, hsource⟩
  let targetIndex : Fin count := ⟨target, htarget⟩
  by_cases htag : tag
  · let prior := swapNatFramedList.run
      ((source, target), labels)
    have hperm := swapNatFramedList_perm source target labels
      (by rw [hlength]; exact hsource)
      (by rw [hlength]; exact htarget)
    refine ⟨prior, hperm.length_eq.trans hlength,
      (fun value hvalue => hbound value
        (hperm.mem_iff.mp hvalue)), ?_⟩
    simp only [inverseColumnReplayLabelStep, htag,
      ↓reduceIte]
    exact swapNatFramedList_twice count labels hlength
      sourceIndex targetIndex
  · have hne : sourceIndex ≠ targetIndex := by
      intro heq
      exact hdistinct htag (congrArg Fin.val heq)
    let shear := columnForwardNumericWordEquiv modulus count
      hpositive sourceIndex targetIndex (scalar : ZMod modulus)
        hne
    let word : CanonicalLabelWord modulus count :=
      ⟨labels, hlength, hbound⟩
    let prior := shear.symm word
    refine ⟨prior.val, prior.property.1, prior.property.2, ?_⟩
    simp only [inverseColumnReplayLabelStep, htag]
    rw [cyclicColumnForwardFramedWordProgram_eq_numericEquiv
      modulus count scalar hpositive sourceIndex targetIndex
        hne prior]
    exact congrArg Subtype.val (shear.apply_symm_apply word)

/-- A valid supplied transcript is surjective on canonical label
words at its fixed declared width. -/
theorem inverseColumnReplayLabels_surjective
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (entries : List DensePivotReplayEntry)
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid count entry)
    (labels : List ℕ)
    (hlength : labels.length = count)
    (hbound : ∀ value ∈ labels, value < modulus) :
    ∃ prior : List ℕ,
      prior.length = count ∧
      (∀ value ∈ prior, value < modulus) ∧
      stateAfter
        (fun pair : List ℕ × DensePivotReplayEntry =>
          inverseColumnReplayLabelStep modulus pair.1 pair.2)
        prior entries = labels := by
  induction entries using List.reverseRecOn generalizing labels with
  | nil => exact ⟨labels, hlength, hbound, rfl⟩
  | @append_singleton previous entry ih =>
      have hprev : ∀ item ∈ previous,
          InverseColumnReplayEntryValid count item := by
        intro item hitem
        exact hentries item (by simp [hitem])
      obtain ⟨middle, hmiddleLength, hmiddleBound,
        hlast⟩ := inverseColumnReplayLabelStep_surjective
          modulus count hpositive entry
          (hentries entry (by simp)) labels hlength hbound
      obtain ⟨prior, hpriorLength, hpriorBound,
        hfirst⟩ := ih hprev middle hmiddleLength hmiddleBound
      refine ⟨prior, hpriorLength, hpriorBound, ?_⟩
      rw [stateAfter_append_singleton, hfirst]
      exact hlast

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
