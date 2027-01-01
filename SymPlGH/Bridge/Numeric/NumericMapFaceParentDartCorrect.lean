module

public import SymPlGH.Bridge.Numeric.NumericMapFaceParentDartProgram
public import SymPlGH.Bridge.Numeric.NumericMapFaceFirstArrivalParent

/-!
# Correctness of the source-paid parent crossing

Connectivity supplies a rank-decreasing incoming original dart for
every nonroot face. The parent-dart program scans the complete indexed
crossing row and therefore returns an actual such dart. Its printed
before and after face IDs match the original map's physical dart.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

/-- The root has rank zero, so no original crossing can be selected
as a rank-decreasing parent for it. -/
theorem numericMapFaceParentDartProgram_root
    (code : MapCode) (hwell : code.WellFormed)
    (root : NumericFace code) :
    numericMapFaceParentDartProgram.run
      (((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing), root.val.val),
        root.val.val) = none := by
  let tables := (numericSuccessorTable code.rotation,
    numericSuccessorTable code.pairing)
  have hrootRank : numericMapFaceFirstArrivalProgram.run
      ((tables, root.val.val), root.val.val) = 0 := by
    rw [numericMapFaceFirstArrivalProgram_mapCode
      code hwell root root]
    exact numericMapFaceFirstArrival_root code hwell root
  rw [numericMapFaceParentDartProgram_run]
  have hfiltered :
      (numericMapFaceCrossingIndexedProgram.run tables).filter
        (numericMapFaceParentCandidate
          tables root.val.val root.val.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro item _
    simp [numericMapFaceParentCandidate, hrootRank]
  rw [hfiltered]
  rfl

/-- The costed scan returns an actual original parent dart from a
strictly lower-ranked original face. -/
theorem numericMapFaceParentDartProgram_nonroot
    (code : MapCode) (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (root face : NumericFace code) (hne : face ≠ root) :
    ∃ dart : Fin code.dartCount,
      numericMapFaceParentDartProgram.run
        (((numericSuccessorTable code.rotation,
            numericSuccessorTable code.pairing), root.val.val),
          face.val.val) =
        some (dart.val,
          ((numericFaceBefore code hwell dart).val.val,
            face.val.val)) ∧
      numericFaceAfter code hwell dart = face ∧
      numericMapFaceFirstArrival code hwell root
          (numericFaceBefore code hwell dart) <
        numericMapFaceFirstArrival code hwell root face := by
  let tables := (numericSuccessorTable code.rotation,
    numericSuccessorTable code.pairing)
  let indexed := numericMapFaceCrossingIndexedProgram.run tables
  let selected := indexed.filter
    (numericMapFaceParentCandidate tables root.val.val face.val.val)
  obtain ⟨parent, parentDart, hbefore, hafter, hrank⟩ :=
    numericMapFaceFirstArrival_parent
      code hwell hconnected root face hne
  have hindexed :
      (parentDart.val, (parent.val.val, face.val.val)) ∈ indexed := by
    change _ ∈ numericMapFaceCrossingIndexedProgram.run tables
    rw [numericMapFaceCrossingIndexedProgram_mapCode code hwell]
    apply List.mem_ofFn.mpr
    refine ⟨parentDart, ?_⟩
    simp [hbefore, hafter]
  have hcandidate : numericMapFaceParentCandidate
      tables root.val.val face.val.val
        (parentDart.val, (parent.val.val, face.val.val)) = true := by
    simp only [numericMapFaceParentCandidate,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨trivial, ?_⟩
    rw [numericMapFaceFirstArrivalProgram_mapCode
      code hwell root parent,
      numericMapFaceFirstArrivalProgram_mapCode
        code hwell root face]
    exact hrank
  have hselected :
      (parentDart.val, (parent.val.val, face.val.val)) ∈ selected :=
    List.mem_filter.mpr ⟨hindexed, hcandidate⟩
  cases hrow : selected with
  | nil =>
      rw [hrow] at hselected
      exact (List.not_mem_nil hselected).elim
  | cons item rest =>
      rcases item with ⟨dartId, before, after⟩
      have hfound : numericMapFaceParentDartProgram.run
          ((tables, root.val.val), face.val.val) =
          some (dartId, (before, after)) := by
        rw [numericMapFaceParentDartProgram_run]
        change selected[0]? = _
        rw [hrow]
        rfl
      obtain ⟨hprinted, hafterEq, hrankPrinted⟩ :=
        numericMapFaceParentDartProgram_some
          tables root.val.val face.val.val dartId before after hfound
      obtain ⟨dart, hdartId, hbeforeId, hafterId⟩ :=
        (numericMapFaceCrossingIndexedProgram_mem_iff
          code hwell dartId before after).mp hprinted
      have hafterFace : numericFaceAfter code hwell dart = face := by
        apply Subtype.ext
        apply Fin.ext
        exact hafterId.trans hafterEq
      refine ⟨dart, ?_, hafterFace, ?_⟩
      · simpa only [tables, ← hdartId,
          ← hbeforeId, hafterEq] using hfound
      · have hrankActual :
            numericMapFaceFirstArrivalProgram.run
              ((tables, root.val.val),
                (numericFaceBefore code hwell dart).val.val) <
              numericMapFaceFirstArrivalProgram.run
                ((tables, root.val.val), face.val.val) := by
          simpa only [hbeforeId] using hrankPrinted
        rw [numericMapFaceFirstArrivalProgram_mapCode
          code hwell root (numericFaceBefore code hwell dart),
          numericMapFaceFirstArrivalProgram_mapCode
            code hwell root face] at hrankActual
        exact hrankActual

end SymPlGH.Bridge
