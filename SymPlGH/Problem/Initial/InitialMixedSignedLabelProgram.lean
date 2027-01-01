module

public import SymPlGH.Problem.Initial.InitialMixedSignedLabels

/-!
# Print the common entrance slot at each original signed occurrence

The original signed flags keep their literal dart numbers. Both
side lists use the same fixed finite slot alphabet.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.RightCarryLabel SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (leftWide : 1 < period)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (rightBase : NativeSourceUnit period phasePeriod)

abbrev NatBits_initialMixedSignedLabelProgram := natBitEncoding
abbrev FlagBits_initialMixedSignedLabelProgram := exteriorSiteFlagBits
abbrev InitialMixedSignedLabelProgram.EntryBits := prodBitEncoding FlagBits_initialMixedSignedLabelProgram NatBits_initialMixedSignedLabelProgram
open InitialMixedSignedLabelProgram
abbrev RowBits_initialMixedSignedLabelProgram := listBitEncoding EntryBits
abbrev RowsBits_initialMixedSignedLabelProgram := listBitEncoding RowBits_initialMixedSignedLabelProgram
local notation "Tag" => RightCarryLabel period phasePeriod
local notation "offset" => Fintype.card (Tag)
local notation "base" => leftMirrorBase leftWide divides

def shiftRightTag (count : ℕ) : Program (ExteriorSiteFlag × ℕ) (ExteriorSiteFlag × ℕ) EntryBits EntryBits :=
  (projectFirst FlagBits_initialMixedSignedLabelProgram NatBits_initialMixedSignedLabelProgram).fanout (add.comp ((constant EntryBits NatBits_initialMixedSignedLabelProgram count).fanout
      (projectSecond FlagBits_initialMixedSignedLabelProgram NatBits_initialMixedSignedLabelProgram)))

private theorem shiftRightTag_run (count : ℕ) (entry : ExteriorSiteFlag × ℕ) :
    (shiftRightTag count).run entry = (entry.1,count+entry.2) := by
  simp only [shiftRightTag,Program.fanout_run,Program.comp_run,projectFirst_run,projectSecond_run,constant_run,add_run]

/-- The two costed original vertex rows now share the same
literal left-plus-right slot numbering. -/
def fieldedInitialMixedSignedLabelProgram : Program (FieldedNonzeroConnectedInput D.residuePalette)
    (List (List (ExteriorSiteFlag × ℕ)) × List (List (ExteriorSiteFlag × ℕ)))
    (fieldedNonzeroConnectedInputBits D.residuePalette) (prodBitEncoding RowsBits_initialMixedSignedLabelProgram RowsBits_initialMixedSignedLabelProgram) :=
  let left := fieldedInitialLeftSignedArmRosterProgram D leftWide divides twoPower
  let right := fieldedInitialRightSignedArmRosterProgram divides twoPower rightBase D
  left.fanout ((mapFramedList (mapFramedList (shiftRightTag (offset)))).comp right)

variable (x : FieldedNonzeroConnectedInput D.residuePalette)
local notation "graph" => x.val.val.val.val.graph
local notation "number" => initialMixedSignedKindNumber period phasePeriod
local notation "kind" => initialMixedSignedKind D x divides twoPower (base) rightBase
local notation "result" => (fieldedInitialMixedSignedLabelProgram D leftWide divides twoPower rightBase).run x

/-- The printed left entry keeps the original dart and the actual
shared slot of its signed original ribbon. -/
theorem fieldedInitialMixedSignedLabelProgram_left (v : Fin (graph).val.leftVertices)
    (j : Fin (checkerboardArmWord (checkerboardPrintedSiteRow graph (.inl v))).length) :
    let e := initialLeftSiteSignedRail D x v j
    ((result).1[v.val]?).bind (·[j.val]?) =
      some (checkerboardArmAt graph (publicBlockEdgeDart graph e.1.val e.2),((number) ((kind) e)).val) := by
  intro e
  simp only [fieldedInitialMixedSignedLabelProgram,Program.fanout_run]
  rw [fieldedInitialLeftSignedArmRosterProgram_at,initialMixedSignedKind_left]
  rfl

/-- The printed right entry keeps the same original dart and its
numeral in the right half of the shared fixed alphabet. -/
theorem fieldedInitialMixedSignedLabelProgram_right (v : Fin (graph).val.rightVertices)
    (j : Fin (initialRightSiteArmCount D x v)) :
    let e := initialRightSiteSignedRail D x v j
    ((result).2[v.val]?).bind (·[j.val]?) =
      some (checkerboardArmAt graph (publicBlockEdgeDart graph e.1.val e.2),((number) ((kind) e)).val) := by
  intro e
  simp only [fieldedInitialMixedSignedLabelProgram,Program.fanout_run,Program.comp_run,mapFramedList_run,
    List.getElem?_map,Option.bind_map,Function.comp_def]
  have known := fieldedInitialRightSignedArmRosterProgram_at D x v divides twoPower rightBase j
  let rows := (fieldedInitialRightSignedArmRosterProgram divides twoPower rightBase D).run x
  change ((rows[v.val]?).bind fun row => (row[j.val]?).map (shiftRightTag (offset)).run) = _
  have move : (rows[v.val]?.bind fun row => (row[j.val]?).map (shiftRightTag (offset)).run) =
      ((rows[v.val]?).bind (·[j.val]?)).map (shiftRightTag (offset)).run := by
    cases rows[v.val]? <;> rfl
  rw [move,known,Option.map_some,shiftRightTag_run,initialMixedSignedKind_right]
  rfl

end SymPlGH.Record
