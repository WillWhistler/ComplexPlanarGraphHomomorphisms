module

public import SymPlGH.Problem.CaiChen.CaiChenFrameNextValueProgram
public import SymPlGH.Complexity.Structured.MalTsevProjectedWitnessFilter
public import SymPlGH.Complexity.Structured.MalTsevFirstPinAvailableSemantic
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.MalTsevPrefixPinFoldCorrect
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentSwapCoPrefix

/-!
# Source-paid projected values of a pinned frame

The adjacent-swap frame construction needs a unary projection and
a two-coordinate projection filtered at the anchor's old second
colour. These programs compose the fixed-arity projected
witness closure with the physical row scanner. The input is already
a frame of the pinned relation; the prefix-pin fold is a separate
source-paid component.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenProjectedGroupValuesProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenProjectedGroupValuesProgram (d : ℕ) := listBitEncoding (F_caiChenProjectedGroupValuesProgram d)
abbrev Rows_caiChenProjectedGroupValuesProgram (d : ℕ) := listBitEncoding (Row_caiChenProjectedGroupValuesProgram d)
abbrev Indices_caiChenProjectedGroupValuesProgram := listBitEncoding natBitEncoding
abbrev CaiChenProjectedGroupValuesProgram.Projection (d : ℕ) :=
  prodBitEncoding Indices_caiChenProjectedGroupValuesProgram (Rows_caiChenProjectedGroupValuesProgram d)
open CaiChenProjectedGroupValuesProgram
abbrev Pin_caiChenProjectedGroupValuesProgram (d : ℕ) :=
  prodBitEncoding natBitEncoding (F_caiChenProjectedGroupValuesProgram d)
abbrev MatchedInput (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding (Projection d) (Pin_caiChenProjectedGroupValuesProgram d))
      natBitEncoding

/-- List the requested coordinate values represented by the bounded
fixed-arity projected closure of a supplied physical frame. -/
noncomputable def boundedProjectedValuesProgram
    (d projectedArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List ℕ × List (List (Fin d))) × ℕ)
      (List (Fin d))
      (prodBitEncoding (Projection d) natBitEncoding)
      (Row_caiChenProjectedGroupValuesProgram d) := by
  let In := prodBitEncoding (Projection d)
    natBitEncoding
  let projection : Program _
      (List ℕ × List (List (Fin d)))
      In (Projection d) :=
    projectFirst (Projection d) natBitEncoding
  let outputIndex : Program _ ℕ In
      natBitEncoding :=
    projectSecond (Projection d) natBitEncoding
  let witnesses : Program _
      (List (List (Fin d))) In (Rows_caiChenProjectedGroupValuesProgram d) :=
    (malTsevProjectedWitnessBoundedProgram d
      projectedArity default operation).comp projection
  exact (frameNextValuesProgram d).comp
    (outputIndex.fanout witnesses)

/-- The projected values program computes the projected values. -/
@[simp] theorem boundedProjectedValuesProgram_run
    (d projectedArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (rows : List (List (Fin d)))
    (outputIndex : ℕ) :
    (boundedProjectedValuesProgram d projectedArity
      default operation).run
        ((indices, rows), outputIndex) =
      (frameNextValuesProgram d).run
        (outputIndex,
          (malTsevProjectedWitnessBoundedProgram d
            projectedArity default operation).run
              (indices, rows)) := by
  rfl

/-- Scan the two-coordinate bounded closure, retaining only full
rows with a specified value at one coordinate. The result lists
values at another coordinate. Every scan and singleton constructor
is a standard-TM2 program. -/
noncomputable def boundedProjectedMatchedValuesProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (((List ℕ × List (List (Fin d))) ×
          (ℕ × Fin d)) × ℕ)
      (List (Fin d))
      (MatchedInput d) (Row_caiChenProjectedGroupValuesProgram d) := by
  let In := MatchedInput d
  let CoreInput :=
    prodBitEncoding (Projection d) (Pin_caiChenProjectedGroupValuesProgram d)
  let core : Program _
      ((List ℕ × List (List (Fin d))) ×
        (ℕ × Fin d)) In CoreInput :=
    projectFirst CoreInput natBitEncoding
  let projection : Program _
      (List ℕ × List (List (Fin d)))
      In (Projection d) :=
    (projectFirst (Projection d) (Pin_caiChenProjectedGroupValuesProgram d)).comp core
  let pin : Program _ (ℕ × Fin d)
      In (Pin_caiChenProjectedGroupValuesProgram d) :=
    (projectSecond (Projection d) (Pin_caiChenProjectedGroupValuesProgram d)).comp core
  let fixedIndex : Program _ ℕ In
      natBitEncoding :=
    (projectFirst natBitEncoding (F_caiChenProjectedGroupValuesProgram d)).comp pin
  let fixedValue : Program _ (Fin d)
      In (F_caiChenProjectedGroupValuesProgram d) :=
    (projectSecond natBitEncoding (F_caiChenProjectedGroupValuesProgram d)).comp pin
  let outputIndex : Program _ ℕ In
      natBitEncoding :=
    projectSecond CoreInput natBitEncoding
  let indices : Program _ (List ℕ)
      In Indices_caiChenProjectedGroupValuesProgram :=
    (singletonFramedList natBitEncoding).comp
      fixedIndex
  let allowed : Program _
      (List (List (Fin d))) In (Rows_caiChenProjectedGroupValuesProgram d) :=
    (singletonFramedList (Row_caiChenProjectedGroupValuesProgram d)).comp
      ((singletonFramedList (F_caiChenProjectedGroupValuesProgram d)).comp
        fixedValue)
  let witnesses : Program _
      (List (List (Fin d))) In (Rows_caiChenProjectedGroupValuesProgram d) :=
    (malTsevProjectedWitnessBoundedProgram d
      2 default operation).comp projection
  let matched : Program _
      (List (List (Fin d))) In (Rows_caiChenProjectedGroupValuesProgram d) :=
    (malTsevFilterProjectedWitnessesProgram d
      default).comp
        ((indices.fanout allowed).fanout witnesses)
  exact (frameNextValuesProgram d).comp
    (outputIndex.fanout matched)

/-- The matched values program computes the matched projected values. -/
@[simp] theorem boundedProjectedMatchedValuesProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (rows : List (List (Fin d)))
    (fixedIndex : ℕ) (fixedValue : Fin d)
    (outputIndex : ℕ) :
    (boundedProjectedMatchedValuesProgram d
      default operation).run
        (((indices, rows),
          (fixedIndex, fixedValue)), outputIndex) =
      (frameNextValuesProgram d).run
        (outputIndex,
          (malTsevFilterProjectedWitnessesProgram d
            default).run
              (([fixedIndex], [[fixedValue]]),
                (malTsevProjectedWitnessBoundedProgram d
                  2 default operation).run
                    (indices, rows))) := by
  rfl

/-- The projected rows are sound. -/
theorem boundedProjectedRows_sound
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (frames : List (Fin n → Fin d))
    (hframes : ∀ tuple ∈ frames, relation tuple)
    (indices : List ℕ)
    (row : List (Fin d))
    (hrow : row ∈
      (malTsevProjectedWitnessBoundedProgram d
        indices.length default operation).run
          (indices, frames.map List.ofFn)) :
    ∃ tuple : Fin n → Fin d,
      row = List.ofFn tuple ∧ relation tuple := by
  apply malTsevProjectedWitnessRounds_sound
    default operation relation hpreserves
    indices (d ^ indices.length)
    (frames.map List.ofFn)
  · intro source hsource
    obtain ⟨original, horiginal, rfl⟩ :=
      List.mem_map.mp hsource
    exact ⟨original, rfl,
      hframes original horiginal⟩
  · simpa using hrow

/-- One-coordinate projected closure recovers exactly the attainable
values from a supplied frame of a preserved Mal'tsev relation. -/
theorem boundedProjectedUnaryValues_exact
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation
      (fun tuple => tuple ∈ frames))
    (index : Fin n) (value : Fin d) :
    value ∈ (boundedProjectedValuesProgram d 1
      default operation).run
        (([index.val], frames.map List.ofFn),
          index.val) ↔
      ∃ tuple : Fin n → Fin d,
        relation tuple ∧ tuple index = value := by
  rw [boundedProjectedValuesProgram_run,
    mem_frameNextValuesProgram_run]
  constructor
  · rintro ⟨row, hrow, hcell⟩
    obtain ⟨tuple, rfl, htuple⟩ :=
      boundedProjectedRows_sound default operation
        relation hpreserves frames hframe.subset
          [index.val] row (by simpa using hrow)
    exact ⟨tuple, htuple, by simpa using hcell⟩
  · rintro ⟨tuple, htuple, hvalue⟩
    have hindices :
        ∀ coordinate ∈ [index.val],
          coordinate < n := by
      intro coordinate hcoordinate
      simp only [List.mem_singleton] at hcoordinate
      simp [hcoordinate]
    have hkey := projectedWitnessBounded_covers_relation
      default operation hmalTsev relation hpreserves
        frames hframe [index.val] hindices
        tuple htuple
    obtain ⟨row, hrow, heq⟩ :=
      List.mem_map.mp hkey
    have hrow' : row ∈
        (malTsevProjectedWitnessBoundedProgram d
          1 default operation).run
            ([index.val], frames.map List.ofFn) := by
      simpa using hrow
    obtain ⟨witness, rfl, _⟩ :=
      boundedProjectedRows_sound default operation
        relation hpreserves frames hframe.subset
          [index.val] row (by simpa using hrow')
    have hwitness : witness index = value := by
      simp only [malTsevProjectedKey,
        List.map_cons, List.map_nil,
        List.getElem?_ofFn, index.isLt] at heq
      exact (List.cons.inj heq).1.trans hvalue
    refine ⟨List.ofFn witness, hrow', ?_⟩
    simp [hwitness]

/-- Two-coordinate projected closure, filtered at the anchor's old
second colour, recovers exactly the related first-coordinate values
with that same second colour. The supplied frame is already pinned
to any required earlier prefix. -/
theorem boundedProjectedMatchedValues_exact
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation
      (fun tuple => tuple ∈ frames))
    (left right : Fin n)
    (fixedValue candidate : Fin d) :
    candidate ∈
      (boundedProjectedMatchedValuesProgram d
        default operation).run
          ((([left.val, right.val],
              frames.map List.ofFn),
              (right.val, fixedValue)), left.val) ↔
      ∃ tuple : Fin n → Fin d,
        relation tuple ∧ tuple left = candidate ∧
          tuple right = fixedValue := by
  rw [boundedProjectedMatchedValuesProgram_run,
    malTsevFilterProjectedWitnessesProgram_run,
    mem_frameNextValuesProgram_run]
  constructor
  · rintro ⟨row, hrow, hcell⟩
    obtain ⟨hsource, haccepted⟩ :=
      List.mem_filter.mp hrow
    obtain ⟨tuple, rfl, htuple⟩ :=
      boundedProjectedRows_sound default operation
        relation hpreserves frames hframe.subset
          [left.val, right.val] row
            (by simpa using hsource)
    have hfixed : tuple right = fixedValue := by
      have hkey := of_decide_eq_true haccepted
      simpa [malTsevProjectedKey, right.isLt] using hkey
    exact ⟨tuple, htuple,
      by simpa using hcell, hfixed⟩
  · rintro ⟨tuple, htuple, hleft, hright⟩
    have hindices :
        ∀ coordinate ∈ [left.val, right.val],
          coordinate < n := by
      intro coordinate hcoordinate
      simp only [List.mem_cons, List.not_mem_nil,
        or_false] at hcoordinate
      rcases hcoordinate with h | h
      · simp [h]
      · simp [h]
    have hkey := projectedWitnessBounded_covers_relation
      default operation hmalTsev relation hpreserves
        frames hframe [left.val, right.val] hindices
        tuple htuple
    obtain ⟨row, hrow, heq⟩ :=
      List.mem_map.mp hkey
    have hrow' : row ∈
        (malTsevProjectedWitnessBoundedProgram d
          2 default operation).run
            ([left.val, right.val],
              frames.map List.ofFn) := by
      simpa using hrow
    obtain ⟨witness, rfl, _⟩ :=
      boundedProjectedRows_sound default operation
        relation hpreserves frames hframe.subset
          [left.val, right.val] row
            (by simpa using hrow')
    have hpair :
        [witness left, witness right] =
          [tuple left, tuple right] := by
      simpa [malTsevProjectedKey,
        left.isLt, right.isLt] using heq
    have hwitnessLeft :
        witness left = candidate :=
      (List.cons.inj hpair).1.trans hleft
    have hwitnessRight :
        witness right = fixedValue :=
      (List.cons.inj
        (List.cons.inj hpair).2).1.trans hright
    have hfiltered :
        List.ofFn witness ∈
          malTsevFilterProjectedWitnesses default
            [right.val] [[fixedValue]]
              ((malTsevProjectedWitnessBoundedProgram
                d 2 default operation).run
                  ([left.val, right.val],
                    frames.map List.ofFn)) := by
      apply List.mem_filter.mpr
      refine ⟨hrow', ?_⟩
      simp [malTsevProjectedKey, right.isLt,
        hwitnessRight]
    refine ⟨List.ofFn witness, hfiltered, ?_⟩
    simp [hwitnessLeft]

/-- A pinned source frame makes the unary projected-value program
print exactly one new-order co-prefix class. The prefix pin is an
explicit relation hypothesis here; its physical construction is
supplied separately by `malTsevPrefixPinFoldProgram`. -/
theorem boundedProjectedUnaryValues_swapGroup
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (hanchor : relation anchor)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame
      (MalTsevPinnedPrefix relation anchor left.val)
        (fun tuple => tuple ∈ frames))
    (candidate : Fin d) :
    candidate ∈
      (boundedProjectedValuesProgram d 1
        default operation).run
          (([right.val], frames.map List.ofFn),
            right.val) ↔
      CoPrefixAt
        (SwappedRelation relation left right)
          left (anchor right) candidate := by
  rw [boundedProjectedUnaryValues_exact
    default operation hmalTsev
    (MalTsevPinnedPrefix relation anchor left.val)
    (malTsevPinnedPrefix_preserves operation
      hmalTsev relation hpreserves anchor left.val)
    frames hframe right candidate]
  rw [adjacentSwap_unaryGroup_iff
    operation hmalTsev relation hpreserves
      left right hnext anchor hanchor candidate]
  constructor
  · rintro ⟨tuple, ⟨htuple, hprefix⟩, hvalue⟩
    exact ⟨tuple, htuple,
      (fun earlier hearier =>
        hprefix earlier (Fin.lt_def.mp hearier)),
      hvalue⟩
  · rintro ⟨tuple, htuple, hprefix, hvalue⟩
    exact ⟨tuple, ⟨htuple,
      (fun earlier hearier =>
        hprefix earlier (Fin.lt_def.mpr hearier))⟩,
      hvalue⟩

/-- The filtered binary projected-value program prints exactly the
same-old-`b` new-order co-prefix class. Its exactness comes from the
supplied pinned frame and Mal'tsev preservation, not a class-label
oracle. -/
theorem boundedProjectedMatchedValues_swapGroup
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (hanchor : relation anchor)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame
      (MalTsevPinnedPrefix relation anchor left.val)
        (fun tuple => tuple ∈ frames))
    (candidate : Fin d) :
    candidate ∈
      (boundedProjectedMatchedValuesProgram d
        default operation).run
          ((([left.val, right.val],
              frames.map List.ofFn),
              (right.val, anchor right)),
            left.val) ↔
      CoPrefixAt
        (SwappedRelation relation left right)
          right (anchor left) candidate := by
  rw [boundedProjectedMatchedValues_exact
    default operation hmalTsev
    (MalTsevPinnedPrefix relation anchor left.val)
    (malTsevPinnedPrefix_preserves operation
      hmalTsev relation hpreserves anchor left.val)
    frames hframe left right (anchor right) candidate]
  rw [adjacentSwap_binaryGroup_iff
    operation hmalTsev relation hpreserves
      left right hnext anchor hanchor candidate]
  constructor
  · rintro ⟨tuple, ⟨htuple, hprefix⟩,
      hvalue, hsecond⟩
    exact ⟨tuple, htuple,
      (fun earlier hearier =>
        hprefix earlier (Fin.lt_def.mp hearier)),
      hvalue, hsecond⟩
  · rintro ⟨tuple, htuple, hprefix,
      hvalue, hsecond⟩
    exact ⟨tuple, ⟨htuple,
      (fun earlier hearier =>
        hprefix earlier (Fin.lt_def.mpr hearier))⟩,
      hvalue, hsecond⟩

end SymPlGH.Problem.CaiChen
