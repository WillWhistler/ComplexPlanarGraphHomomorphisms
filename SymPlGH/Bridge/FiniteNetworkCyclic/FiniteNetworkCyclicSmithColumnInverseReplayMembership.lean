module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnInverseReplayFold

/-!
# Membership transport under an inverse Smith column step

The same physical operation acts on a canonical label word and on
every row of a printed coset. The exact membership theorem identifies
the resulting affine solution set before transcript replay is used by
the diagonal solver.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Apply the recorded inverse column operation to a label word. -/
noncomputable def inverseColumnReplayLabelStep
    (modulus : ℕ) (labels : List ℕ)
    (entry : Bool × ((ℕ × ℕ) × ℕ)) : List ℕ :=
  if entry.1 then
    swapNatFramedList.run ((entry.2.1.2, entry.2.2), labels)
  else
    (cyclicColumnForwardFramedWordProgram modulus).run
      (entry.2, labels)

/-- A coordinate transposition on a physically framed list is its
own inverse when both coordinates are present. -/
theorem swapNatFramedList_twice
    (count : ℕ) (labels : List ℕ)
    (hlength : labels.length = count)
    (first second : Fin count) :
    swapNatFramedList.run
      ((first.val, second.val),
        swapNatFramedList.run
          ((first.val, second.val), labels)) = labels := by
  let once := swapNatFramedList.run
    ((first.val, second.val), labels)
  have honce : once.length = count := by
    simp [once, swapNatFramedList_run, hlength]
  apply List.ext_getElem
  · simp [swapNatFramedList_run, hlength]
  · intro index hleft hright
    let coordinate : Fin count := ⟨index, by simpa [hlength] using hright⟩
    have houter := swapNatFramedList_coordinate once count
      honce first second coordinate
    have hinner := swapNatFramedList_coordinate labels count
      hlength first second (Equiv.swap first second coordinate)
    have hinvolution :
        (Equiv.swap first second)
          (Equiv.swap first second coordinate) = coordinate :=
      Equiv.swap_apply_self first second coordinate
    rw [hinner, hinvolution] at houter
    simpa [once, coordinate, List.getElem?_eq_getElem hleft,
      List.getElem?_eq_getElem hright] using houter

/-- The paired label and coset step preserves exact affine
membership. Swap entries ignore their scalar field. -/
theorem inverseColumnReplayStep_contains_iff
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (labels : List ℕ)
    (hlength : labels.length = coset.1)
    (hbound : ∀ value ∈ labels, value < modulus)
    (entry : Bool × ((ℕ × ℕ) × ℕ))
    (hentry : InverseColumnReplayEntryValid coset.1 entry) :
    CosetContains modulus
        (inverseColumnReplayStep modulus coset entry)
        (inverseColumnReplayLabelStep modulus labels entry) ↔
      CosetContains modulus coset labels := by
  rcases entry with ⟨tag, ⟨⟨scalar, source⟩, target⟩⟩
  obtain ⟨hsource, htarget, hdistinct⟩ := hentry
  let sourceIndex : Fin coset.1 := ⟨source, hsource⟩
  let targetIndex : Fin coset.1 := ⟨target, htarget⟩
  by_cases htag : tag
  · simp only [inverseColumnReplayStep,
      inverseColumnReplayLabelStep, htag, ↓reduceIte]
    have hswap := swapCosetColumns_contains_iff
      modulus coset hvalid sourceIndex targetIndex
        (swapNatFramedList.run ((source, target), labels))
    change CosetContains modulus
      (swapCosetColumns source target coset)
      (swapNatFramedList.run ((source, target), labels)) ↔
      CosetContains modulus coset labels
    rw [hswap]
    have hdouble := swapNatFramedList_twice coset.1 labels
      hlength sourceIndex targetIndex
    change swapNatFramedList.run
      ((source, target), swapNatFramedList.run
        ((source, target), labels)) = labels at hdouble
    rw [hdouble]
  · have hne : sourceIndex ≠ targetIndex := by
      intro heq
      exact hdistinct htag (congrArg Fin.val heq)
    simp only [inverseColumnReplayStep,
      inverseColumnReplayLabelStep, htag]
    exact cyclicColumnForwardCosetProgram_contains_iff
      modulus scalar coset hvalid sourceIndex targetIndex hne
        labels hlength hbound

/-- A canonical label word remains canonical after the same
recorded operation. -/
theorem inverseColumnReplayLabelStep_valid
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (labels : List ℕ)
    (hlength : labels.length = coset.1)
    (hbound : ∀ value ∈ labels, value < modulus)
    (entry : Bool × ((ℕ × ℕ) × ℕ))
    (hentry : InverseColumnReplayEntryValid coset.1 entry) :
    (inverseColumnReplayLabelStep modulus labels entry).length = coset.1 ∧
      ∀ value ∈ inverseColumnReplayLabelStep modulus labels entry,
        value < modulus := by
  rcases entry with ⟨tag, ⟨⟨scalar, source⟩, target⟩⟩
  obtain ⟨hsource, htarget, hdistinct⟩ := hentry
  let sourceIndex : Fin coset.1 := ⟨source, hsource⟩
  let targetIndex : Fin coset.1 := ⟨target, htarget⟩
  by_cases htag : tag
  · simp only [inverseColumnReplayLabelStep, htag, ↓reduceIte]
    have hperm := swapNatFramedList_perm source target labels
      (by rw [hlength]; exact hsource)
      (by rw [hlength]; exact htarget)
    exact ⟨hperm.length_eq.trans hlength,
      fun value hvalue => hbound value (hperm.mem_iff.mp hvalue)⟩
  · have hne : sourceIndex ≠ targetIndex := by
      intro heq
      exact hdistinct htag (congrArg Fin.val heq)
    simp only [inverseColumnReplayLabelStep, htag]
    rw [cyclicColumnForwardFramedWordProgram_run_eq
      modulus coset.1 scalar hvalid.1 sourceIndex targetIndex
      hne labels hlength hbound]
    exact ⟨columnBackwardWord_length modulus coset.1 hvalid.1
        sourceIndex targetIndex (-(scalar : ZMod modulus))
        hne labels,
      columnBackwardWord_bound modulus coset.1 hvalid.1
        sourceIndex targetIndex (-(scalar : ZMod modulus))
        hne labels⟩

/-- Any valid supplied transcript keeps one canonical test word at
the same declared width. This does not require printing a coset. -/
theorem inverseColumnReplayLabels_valid
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (labels : List ℕ)
    (hlength : labels.length = coset.1)
    (hbound : ∀ value ∈ labels, value < modulus)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ)))
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid coset.1 entry) :
    (stateAfter
      (fun pair : List ℕ × (Bool × ((ℕ × ℕ) × ℕ)) =>
        inverseColumnReplayLabelStep modulus pair.1 pair.2)
      labels entries).length = coset.1 ∧
      ∀ value ∈ stateAfter
        (fun pair : List ℕ × (Bool × ((ℕ × ℕ) × ℕ)) =>
          inverseColumnReplayLabelStep modulus pair.1 pair.2)
        labels entries,
        value < modulus := by
  induction entries using List.reverseRecOn with
  | nil => exact ⟨hlength, hbound⟩
  | @append_singleton previous entry ih =>
      have hprev : ∀ item ∈ previous,
          InverseColumnReplayEntryValid coset.1 item := by
        intro item hitem
        exact hentries item (by simp [hitem])
      obtain ⟨hpreviousLength, hpreviousBound⟩ := ih hprev
      rw [stateAfter_append_singleton]
      exact inverseColumnReplayLabelStep_valid modulus coset hvalid
        _ hpreviousLength hpreviousBound entry
        (hentries entry (by simp))

/-- Pair the coset and one test label during semantic transcript
replay. The physical program prints the coset alone. -/
noncomputable def inverseColumnReplayPairStep
    (modulus : ℕ) (state : CosetWord × List ℕ)
    (entry : Bool × ((ℕ × ℕ) × ℕ)) :
    CosetWord × List ℕ :=
  (inverseColumnReplayStep modulus state.1 entry,
    inverseColumnReplayLabelStep modulus state.2 entry)

/-- Membership, canonicality, and width survive a complete supplied
inverse transcript. -/
theorem inverseColumnReplayPairFold_correct
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (labels : List ℕ)
    (hlength : labels.length = coset.1)
    (hbound : ∀ value ∈ labels, value < modulus)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ)))
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid coset.1 entry) :
    let result := stateAfter
      (fun pair : (CosetWord × List ℕ) ×
        (Bool × ((ℕ × ℕ) × ℕ)) =>
        inverseColumnReplayPairStep modulus pair.1 pair.2)
      (coset, labels) entries
    CosetValid modulus result.1 ∧
      result.1.1 = coset.1 ∧
      result.2.length = coset.1 ∧
      (∀ value ∈ result.2, value < modulus) ∧
      (CosetContains modulus result.1 result.2 ↔
        CosetContains modulus coset labels) := by
  induction entries using List.reverseRecOn with
  | nil => exact ⟨hvalid, rfl, hlength, hbound, Iff.rfl⟩
  | @append_singleton previous entry ih =>
      have hprev : ∀ item ∈ previous,
          InverseColumnReplayEntryValid coset.1 item := by
        intro item hitem
        exact hentries item (by simp [hitem])
      obtain ⟨hcurrent, hwidth, hlabelWidth, hlabelBound,
        hmembership⟩ := ih hprev
      let current := stateAfter
        (fun pair : (CosetWord × List ℕ) ×
          (Bool × ((ℕ × ℕ) × ℕ)) =>
          inverseColumnReplayPairStep modulus pair.1 pair.2)
        (coset, labels) previous
      have hentry : InverseColumnReplayEntryValid current.1.1 entry := by
        rw [hwidth]
        exact hentries entry (by simp)
      have hstepValid := inverseColumnReplayStep_valid_ofEntry
        modulus current.1 hcurrent entry hentry
      have hstepLabels := inverseColumnReplayLabelStep_valid
        modulus current.1 hcurrent current.2
        (hlabelWidth.trans hwidth.symm) hlabelBound entry hentry
      have hstepMember := inverseColumnReplayStep_contains_iff
        modulus current.1 hcurrent current.2
        (hlabelWidth.trans hwidth.symm) hlabelBound entry hentry
      rw [stateAfter_append_singleton]
      exact ⟨hstepValid,
        (inverseColumnReplayStep_count modulus current.1 entry).trans
          hwidth,
        hstepLabels.1.trans hwidth,
        hstepLabels.2,
        hstepMember.trans hmembership⟩

/-- The paired semantic fold's first projection is the same coset
fold run by the source-paid physical program. -/
theorem inverseColumnReplayPairFold_coset
    (modulus : ℕ) (coset : CosetWord)
    (labels : List ℕ)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ))) :
    (stateAfter
      (fun pair : (CosetWord × List ℕ) ×
        (Bool × ((ℕ × ℕ) × ℕ)) =>
        inverseColumnReplayPairStep modulus pair.1 pair.2)
      (coset, labels) entries).1 =
      foldWords (inverseColumnReplayStepProgram modulus).run
        (coset, entries) := by
  induction entries using List.reverseRecOn with
  | nil => rfl
  | @append_singleton previous entry ih =>
      rw [stateAfter_append_singleton]
      rw [foldWords_eq_stateAfter,
        stateAfter_append_singleton]
      simp only [inverseColumnReplayPairStep,
        inverseColumnReplayStepProgram_run]
      exact congrArg
        (fun previousCoset =>
          inverseColumnReplayStep modulus previousCoset entry) ih

/-- The costed inverse replay coset has exact membership for every
label transported through the same complete transcript. -/
theorem inverseColumnReplaySourceFold_contains_iff
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (labels : List ℕ)
    (hlength : labels.length = coset.1)
    (hbound : ∀ value ∈ labels, value < modulus)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ)))
    (hentries : ∀ entry ∈ entries,
      InverseColumnReplayEntryValid coset.1 entry) :
    let result := stateAfter
      (fun pair : (CosetWord × List ℕ) ×
        (Bool × ((ℕ × ℕ) × ℕ)) =>
        inverseColumnReplayPairStep modulus pair.1 pair.2)
      (coset, labels) entries
    CosetContains modulus
        ((inverseColumnReplaySourceFold modulus).run
          (coset, entries)) result.2 ↔
      CosetContains modulus coset labels := by
  have hresult := inverseColumnReplayPairFold_correct
    modulus coset hvalid labels hlength hbound entries hentries
  rw [inverseColumnReplaySourceFold_exact modulus coset entries
    hvalid hentries]
  rw [← inverseColumnReplayPairFold_coset modulus coset labels entries]
  exact hresult.2.2.2.2

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
