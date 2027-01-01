module

public import SymPlGH.Problem.CaiChen.CaiChenUnionPrefixWitnessProgram
public import SymPlGH.Problem.CaiChen.CaiChenPinnedChildTypes
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Extending one union-class anchor

A physical anchor row, a coordinate and a requested value determine
the child prefix used in Cai–Chen's union construction. The supplied
constituent frames pay for the complete extension of that prefix.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

abbrev F_caiChenUnionAnchorExtensionProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenUnionAnchorExtensionProgram (d : ℕ) := listBitEncoding (F_caiChenUnionAnchorExtensionProgram d)
abbrev Rows_caiChenUnionAnchorExtensionProgram (d : ℕ) := listBitEncoding (Row_caiChenUnionAnchorExtensionProgram d)
abbrev Markers_caiChenUnionAnchorExtensionProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenUnionAnchorExtensionProgram (d : ℕ) := List Unit × List (List (Fin d))
abbrev CaiChenUnionAnchorExtensionProgram.StateEncoding (d : ℕ) :=
  prodBitEncoding Markers_caiChenUnionAnchorExtensionProgram (Rows_caiChenUnionAnchorExtensionProgram d)
open CaiChenUnionAnchorExtensionProgram
abbrev CaiChenUnionAnchorExtensionProgram.States (d : ℕ) :=
  listBitEncoding (StateEncoding d)
abbrev CaiChenUnionAnchorExtensionProgram.Anchor (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenUnionAnchorExtensionProgram d)
abbrev CaiChenUnionAnchorExtensionProgram.Request (d : ℕ) :=
  prodBitEncoding (Anchor d) (F_caiChenUnionAnchorExtensionProgram d)
abbrev Input_caiChenUnionAnchorExtensionProgram (d : ℕ) :=
  prodBitEncoding (Request d) (States d)

/-- Extend the anchor's earlier prefix by the requested value,
searching the supplied constituent frames in their physical order. -/
noncomputable def unionAnchorExtensionProgram
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (((ℕ × List (Fin d)) × Fin d) × List (State_caiChenUnionAnchorExtensionProgram d))
      (Option (List (Fin d)))
      (Input_caiChenUnionAnchorExtensionProgram d) (optionBitEncoding (Row_caiChenUnionAnchorExtensionProgram d)) := by
  let In := Input_caiChenUnionAnchorExtensionProgram d
  let Q := Request d
  let A := Anchor d
  let request : Program _ _ In Q :=
    projectFirst Q (States d)
  let states : Program _ _ In (States d) :=
    projectSecond Q (States d)
  let anchor : Program _ _ In A :=
    (projectFirst A (F_caiChenUnionAnchorExtensionProgram d)).comp request
  let value : Program _ _ In (F_caiChenUnionAnchorExtensionProgram d) :=
    (projectSecond A (F_caiChenUnionAnchorExtensionProgram d)).comp request
  let earlier : Program _ _ In (Row_caiChenUnionAnchorExtensionProgram d) :=
    (takeFramedList (F_caiChenUnionAnchorExtensionProgram d)).comp anchor
  let child : Program _ _ In (Row_caiChenUnionAnchorExtensionProgram d) :=
    (appendFramedList (F_caiChenUnionAnchorExtensionProgram d)).comp
      (earlier.fanout ((singletonFramedList (F_caiChenUnionAnchorExtensionProgram d)).comp value))
  exact (unionPrefixWitnessProgram d fallback operation).comp
    (child.fanout states)

/-- The anchor extension program extends the union states at the anchor. -/
@[simp] theorem unionAnchorExtensionProgram_run
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (index : ℕ) (anchor : List (Fin d))
    (value : Fin d) (states : List (State_caiChenUnionAnchorExtensionProgram d)) :
    (unionAnchorExtensionProgram d fallback operation).run
      (((index, anchor), value), states) =
      (unionPrefixWitnessProgram d fallback operation).run
        (anchor.take index ++ [value], states) := by
  rfl

/-- The child prefix is well formed for every typed anchor and
requested value. Its witness tuple is used only to certify the
physical length of the request. -/
private theorem anchorChild_typed
    {d n : ℕ} (anchor : Fin n → Fin d)
    (index : Fin n) (value : Fin d) :
    ∃ target : Fin n → Fin d,
      (List.ofFn target).take
        ((List.ofFn anchor).take index.val ++ [value]).length =
          (List.ofFn anchor).take index.val ++ [value] := by
  let target := Function.update anchor index value
  have hfixed : ∀ j : Fin n,
      j.val < index.val → target j = anchor j := by
    intro j hj
    have hne : j ≠ index := by
      intro heq
      subst j
      omega
    simp [target, hne]
  have hvalue : target index = value := by
    simp [target]
  refine ⟨target, ?_⟩
  have hchild := childPrefix_of_pinned anchor target
    index value hfixed hvalue
  simpa [List.length_take, index.isLt.le] using hchild

/-- In a Mal'tsev relation, the physical child prefix of a fixed
anchor extends exactly the co-prefix class of its coordinate value. -/
theorem unionAnchor_childPrefix_iff_coPrefixAt
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (anchor : Fin n → Fin d) (hanchor : relation anchor)
    (index : Fin n) (value : Fin d) :
    (∃ tuple : Fin n → Fin d,
      relation tuple ∧
      (List.ofFn tuple).take (index.val + 1) =
        (List.ofFn anchor).take index.val ++ [value]) ↔
      CoPrefixAt relation index (anchor index) value := by
  constructor
  · rintro ⟨tuple, htuple, hchild⟩
    have htype : value ∈ prefixType relation
        (fun _ => value)
          ((List.ofFn anchor).take index.val ++ [value]) :=
      (mem_prefixType_iff relation (fun _ => value)
        ((List.ofFn anchor).take index.val ++ [value])
        value).2 ⟨tuple, htuple, by
          simpa [List.length_take, index.isLt.le]
            using hchild, rfl⟩
    obtain ⟨other, ⟨hother, hfixed⟩, hvalue⟩ :=
      (pinnedNext_iff_childType_nonempty relation
        (fun _ => value) anchor index value).2
          ⟨value, htype⟩
    exact ⟨anchor, other, hanchor, hother, rfl,
      hvalue, by
        intro earlier hearier
        exact (hfixed earlier
          (Fin.lt_def.mp hearier)).symm⟩
  · intro hpair
    obtain ⟨tuple, htuple, hvalue, hfixed⟩ :=
      coPrefixAt_transport operation hmalTsev relation
        hpreserves index (anchor index) value anchor
        hanchor rfl hpair
    exact ⟨tuple, htuple,
      childPrefix_of_pinned anchor tuple index value
        (fun j hj => hfixed j (Fin.lt_def.mpr hj)) hvalue⟩

/-- A successful physical query prints a complete related row with
exactly the anchor's earlier prefix and the requested next value. -/
theorem unionAnchorExtensionProgram_sound
    {d n : ℕ} (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : State_caiChenUnionAnchorExtensionProgram d → (Fin n → Fin d) → Prop)
    (states : List (State_caiChenUnionAnchorExtensionProgram d))
    (hstates : ∀ state ∈ states,
      state.1.length = n ∧
      (∀ candidate ∈ state.2,
        candidate.length = n) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun tuple => List.ofFn tuple ∈ state.2))
    (anchor : Fin n → Fin d)
    (index : Fin n) (value : Fin d)
    (row : List (Fin d))
    (houtput :
      (unionAnchorExtensionProgram d fallback operation).run
        (((index.val, List.ofFn anchor), value), states) =
          some row) :
    row.length = n ∧
      (∃ state ∈ states,
        relation state (malTsevRowTuple fallback n row)) ∧
      row.take (index.val + 1) =
        (List.ofFn anchor).take index.val ++ [value] := by
  obtain ⟨target, htyped⟩ :=
    anchorChild_typed anchor index value
  have h := unionPrefixWitnessProgram_sound
    fallback operation hmalTsev relation
    ((List.ofFn anchor).take index.val ++ [value])
    target htyped states hstates row (by
      simpa only [unionAnchorExtensionProgram_run]
        using houtput)
  simpa [List.length_take, index.isLt.le] using h

/-- The costed anchor-extension query succeeds exactly for values
in the anchor's co-prefix class in the union relation. Preservation
of the union is an explicit hypothesis; constituent preservation
alone does not imply it. -/
theorem unionAnchorExtensionProgram_isSome_iff
    {d n : ℕ} (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : State_caiChenUnionAnchorExtensionProgram d → (Fin n → Fin d) → Prop)
    (states : List (State_caiChenUnionAnchorExtensionProgram d))
    (hstates : ∀ state ∈ states,
      state.1.length = n ∧
      (∀ candidate ∈ state.2,
        candidate.length = n) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun tuple => List.ofFn tuple ∈ state.2))
    (hunionPreserves : PreservesRelation operation
      (fun tuple => ∃ state ∈ states, relation state tuple))
    (anchor : Fin n → Fin d)
    (hanchor : ∃ state ∈ states, relation state anchor)
    (index : Fin n) (value : Fin d) :
    (∃ row : List (Fin d),
      (unionAnchorExtensionProgram d fallback operation).run
        (((index.val, List.ofFn anchor), value), states) =
          some row) ↔
      CoPrefixAt
        (fun tuple => ∃ state ∈ states, relation state tuple)
        index (anchor index) value := by
  let union : (Fin n → Fin d) → Prop :=
    fun tuple => ∃ state ∈ states, relation state tuple
  let pre := (List.ofFn anchor).take index.val ++ [value]
  obtain ⟨target, htyped⟩ :=
    anchorChild_typed anchor index value
  have hquery := unionPrefixWitnessProgram_isSome_iff
    fallback operation hmalTsev relation pre target
      htyped states hstates
  have hsemantic := unionAnchor_childPrefix_iff_coPrefixAt
    operation hmalTsev union hunionPreserves anchor
      hanchor index value
  rw [unionAnchorExtensionProgram_run]
  calc
    (∃ row : List (Fin d),
      (unionPrefixWitnessProgram d fallback operation).run
        (pre, states) = some row) ↔
        ∃ state ∈ states,
          ∃ tuple : Fin n → Fin d,
            relation state tuple ∧
            (List.ofFn tuple).take pre.length = pre := hquery
    _ ↔ ∃ tuple : Fin n → Fin d,
          union tuple ∧
          (List.ofFn tuple).take (index.val + 1) =
            (List.ofFn anchor).take index.val ++ [value] := by
      constructor
      · rintro ⟨state, hstate, tuple, hrelation,
          hprefix⟩
        exact ⟨tuple, ⟨state, hstate,
          hrelation⟩, by
            simpa [pre, List.length_take,
              index.isLt.le] using hprefix⟩
      · rintro ⟨tuple, ⟨state, hstate,
          hrelation⟩, hprefix⟩
        exact ⟨state, hstate, tuple, hrelation,
          by simpa [pre, List.length_take,
            index.isLt.le] using hprefix⟩
    _ ↔ CoPrefixAt union index (anchor index) value :=
      hsemantic

end SymPlGH.Problem.CaiChen
