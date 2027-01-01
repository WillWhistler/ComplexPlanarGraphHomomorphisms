module

public import SymPlGH.Problem.CaiChen.CaiChenPrefixExtensionProgram
public import SymPlGH.Problem.CaiChen.CaiChenTypeSplitInterface

/-!
# Pinned next values and nonempty child types

The next-value scanner has an exact relation-theoretic specification.
For `ComputeType`, its output must instead be read as the set of
children with nonempty row-class type. This module proves that bridge
for a physically printed complete target row, using the same prefix
convention as the semantic type interface.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Core

/-- A tuple agreeing with the target before `index` and taking `value` there has the child prefix
    of the target at that value. -/
theorem childPrefix_of_pinned
    {d n : ℕ}
    (target tuple : Fin n → Fin d)
    (index : Fin n) (value : Fin d)
    (hfixed : ∀ j : Fin n,
      j.val < index.val → tuple j = target j)
    (hvalue : tuple index = value) :
    (List.ofFn tuple).take (index.val + 1) =
      (List.ofFn target).take index.val ++
        [value] := by
  have hpre :
      (List.ofFn tuple).take index.val =
      (List.ofFn target).take index.val :=
    ofFn_take_eq_of_prefix tuple target
      index.val hfixed
  have htake := List.take_succ_eq_append_getElem
    (l := List.ofFn tuple)
    (i := index.val)
    (by simpa only [List.length_ofFn] using index.isLt)
  simpa [hpre, hvalue] using htake

private theorem pinned_of_childPrefix
    {d n : ℕ}
    (target tuple : Fin n → Fin d)
    (index : Fin n) (value : Fin d)
    (hchild :
      (List.ofFn tuple).take (index.val + 1) =
        (List.ofFn target).take index.val ++
          [value]) :
    (∀ j : Fin n,
      j.val < index.val → tuple j = target j) ∧
      tuple index = value := by
  let pre := (List.ofFn target).take index.val
  have hpreLength : pre.length = index.val := by
    simp [pre, index.isLt.le]
  have hpre :
      (List.ofFn tuple).take index.val = pre := by
    have htaken := congrArg
      (List.take index.val) hchild
    simpa [pre, hpreLength, List.take_take,
      List.take_left] using htaken
  have hfixed :=
    (ofFn_take_eq_iff_prefix_agrees
      tuple target index.val).1 hpre
  have hlast := congrArg
    (fun row : List (Fin d) =>
      row[index.val]?) hchild
  have hvalue : tuple index = value := by
    simpa [List.getElem?_take,
      List.getElem?_ofFn, index.isLt,
      pre, hpreLength] using hlast
  exact ⟨hfixed, hvalue⟩

/-- The possible value at the next position of a pinned relation is
exactly a child prefix with a nonempty row-class type. This identity
is independent of the actual class labels. -/
theorem pinnedNext_iff_childType_nonempty
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (target : Fin n → Fin d)
    (index : Fin n) (value : Fin d) :
    (∃ tuple : Fin n → Fin d,
      MalTsevPinnedPrefix relation target
        index.val tuple ∧
      tuple index = value) ↔
    ∃ classId : Fin d,
      classId ∈ prefixType relation label
        ((List.ofFn target).take index.val ++
          [value]) := by
  constructor
  · rintro ⟨tuple, ⟨hrelation,
        hfixed⟩, hvalue⟩
    refine ⟨label tuple,
      (mem_prefixType_iff relation label
        ((List.ofFn target).take index.val ++
          [value]) (label tuple)).2 ?_⟩
    refine ⟨tuple, hrelation, ?_, rfl⟩
    simpa using childPrefix_of_pinned target tuple
      index value hfixed hvalue
  · rintro ⟨classId, hclass⟩
    obtain ⟨tuple, hrelation, hprefix,
      _⟩ :=
      (mem_prefixType_iff relation label
        ((List.ofFn target).take index.val ++
          [value]) classId).1 hclass
    have hchild :
        (List.ofFn tuple).take
          (index.val + 1) =
        (List.ofFn target).take index.val ++
          [value] := by
      simpa [List.length_take, index.isLt.le]
        using hprefix
    obtain ⟨hfixed, hvalue⟩ :=
      pinned_of_childPrefix target tuple
        index value hchild
    exact ⟨tuple, ⟨hrelation,
      hfixed⟩, hvalue⟩

/-- The physical, source-paid pinned-frame scanner prints precisely
the supported next values as recognized by nonempty child types. -/
theorem pinnedFrameNextValuesProgram_childTypes
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (label : (Fin n → Fin d) → Fin d)
    (target : Fin n → Fin d)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (index : Fin n) (value : Fin d) :
    value ∈ (pinnedFrameNextValuesProgram d
      default operation).run
        ((markers, rows),
          (index.val, List.ofFn target)) ↔
    ∃ classId : Fin d,
      classId ∈ prefixType relation label
        ((List.ofFn target).take index.val ++
          [value]) := by
  rw [pinnedFrameNextValuesProgram_exact
    default operation hmalTsev relation
    hpreserves target markers hlen rows hrows
    hframe index value]
  exact pinnedNext_iff_childType_nonempty
    relation label target index value

end SymPlGH.Problem.CaiChen
