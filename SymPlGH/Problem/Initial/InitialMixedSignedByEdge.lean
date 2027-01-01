module

public import SymPlGH.Problem.Initial.InitialMixedSignedLabelProgram
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketRoster
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Read the fixed signed labels in original edge occurrence order

The original two vertex bands already print every signed dart and
its source-one slot. Joining by the original dart number gives the
two directed comparison slots for each compact negative-edge rank.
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

abbrev N_initialMixedSignedByEdge := natBitEncoding
abbrev Flag_initialMixedSignedByEdge := exteriorSiteFlagBits
abbrev Entry_initialMixedSignedByEdge := prodBitEncoding Flag_initialMixedSignedByEdge N_initialMixedSignedByEdge
abbrev InitialMixedSignedByEdge.Entries := listBitEncoding Entry_initialMixedSignedByEdge
open InitialMixedSignedByEdge
abbrev Rows_initialMixedSignedByEdge := listBitEncoding Entries
abbrev Keys_initialMixedSignedByEdge := listBitEncoding N_initialMixedSignedByEdge
abbrev InitialMixedSignedByEdge.RowPair := prodBitEncoding N_initialMixedSignedByEdge N_initialMixedSignedByEdge
abbrev PairRows := listBitEncoding RowPair
abbrev I_initialMixedSignedByEdge := fieldedNonzeroConnectedInputBits D.residuePalette

/-- Reuse the original dense map to enumerate its actual negative edges. -/
def fieldedInitialSignedEdgeRosterProgram : Program (FieldedNonzeroConnectedInput D.residuePalette) (List ℕ)
    (I_initialMixedSignedByEdge D) Keys_initialMixedSignedByEdge :=
  let seed := fieldedNonzeroConnectedSeedProgram D.residuePalette
  let numbered := (seededCheckerboardMapProgram.restrictInput
      (predicate := HasEvenCheckerboardLaw D.residuePalette)).comp seed
  numberedCheckerboardNegativeRosterProgram.comp ((projectFirst checkerboardMapBits N_initialMixedSignedByEdge).comp numbered)

private def armAddress (e : ExteriorSiteFlag × ℕ) : ℕ := e.1.2.2

def armAddressProgram : Program (ExteriorSiteFlag × ℕ) ℕ Entry_initialMixedSignedByEdge N_initialMixedSignedByEdge :=
  (projectSecond boolBitEncoding N_initialMixedSignedByEdge).comp ((projectSecond N_initialMixedSignedByEdge (prodBitEncoding boolBitEncoding N_initialMixedSignedByEdge)).comp
      (projectFirst Flag_initialMixedSignedByEdge N_initialMixedSignedByEdge))

private theorem armAddressProgram_run (e : ExteriorSiteFlag × ℕ) : armAddressProgram.run e = armAddress e := rfl

private def slotAtDart (rows : List (ExteriorSiteFlag × ℕ)) (d : ℕ) : ℕ :=
  (rows[(rows.map armAddress).idxOf d]?.getD ((0,false,0),0)).2

def slotAtDartProgram : Program (List (ExteriorSiteFlag × ℕ) × ℕ) ℕ
    (prodBitEncoding Entries N_initialMixedSignedByEdge) N_initialMixedSignedByEdge :=
  let rows := projectFirst Entries N_initialMixedSignedByEdge
  let key := projectSecond Entries N_initialMixedSignedByEdge
  let keys := (mapFramedList armAddressProgram).comp rows
  let index := (firstIndexFramedList N_initialMixedSignedByEdge).comp (key.fanout keys)
  (projectSecond Flag_initialMixedSignedByEdge N_initialMixedSignedByEdge).comp ((selectFramedListGetD Entry_initialMixedSignedByEdge ((0,false,0),0)).comp (index.fanout rows))

private theorem slotAtDartProgram_run (rows : List (ExteriorSiteFlag × ℕ)) (d : ℕ) :
    slotAtDartProgram.run (rows,d) = slotAtDart rows d := by
  simp only [slotAtDartProgram,slotAtDart,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    mapFramedList_run, firstIndexFramedList_run, selectFramedListGetD_run, show armAddressProgram.run =
        armAddress from funext armAddressProgram_run]

private def slotsAtEdge (rows : List (ExteriorSiteFlag × ℕ)) (e : ℕ) : ℕ × ℕ :=
  (slotAtDart rows (2*e),slotAtDart rows (2*e+1))

def slotsAtEdgeProgram : Program (List (ExteriorSiteFlag × ℕ) × ℕ) (ℕ × ℕ)
    (prodBitEncoding Entries N_initialMixedSignedByEdge) RowPair :=
  let rows := projectFirst Entries N_initialMixedSignedByEdge
  let e := projectSecond Entries N_initialMixedSignedByEdge
  let even := add.comp (e.fanout e)
  let odd := add.comp (even.fanout (constant (prodBitEncoding Entries N_initialMixedSignedByEdge) N_initialMixedSignedByEdge 1))
  (slotAtDartProgram.comp (rows.fanout even)).fanout (slotAtDartProgram.comp (rows.fanout odd))

private theorem slotsAtEdgeProgram_run (rows : List (ExteriorSiteFlag × ℕ)) (e : ℕ) :
    slotsAtEdgeProgram.run (rows,e) = slotsAtEdge rows e := by
  simp only [slotsAtEdgeProgram,slotsAtEdge,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    add_run,constant_run,slotAtDartProgram_run,two_mul]

/-- The two slots for each original negative edge, in original
false-then-true order. They retain the literal occurrence names. -/
def fieldedInitialMixedSignedByEdgeProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette) (List (ℕ × ℕ)) (I_initialMixedSignedByEdge D) PairRows :=
  let arms := fieldedInitialMixedSignedLabelProgram D leftWide divides twoPower rightBase
  let flatten := flattenFramedList Entry_initialMixedSignedByEdge
  let getLeft := (flatten.comp (projectFirst Rows_initialMixedSignedByEdge Rows_initialMixedSignedByEdge)).comp arms
  let getRight := (flatten.comp (projectSecond Rows_initialMixedSignedByEdge Rows_initialMixedSignedByEdge)).comp arms
  let all := (appendFramedList Entry_initialMixedSignedByEdge).comp (getLeft.fanout getRight)
  (retainedWordRow slotsAtEdgeProgram).comp (all.fanout (fieldedInitialSignedEdgeRosterProgram D))

variable (x : FieldedNonzeroConnectedInput D.residuePalette)

local notation "graph" => x.val.val.val.val.graph
local notation "source" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "Wire" => PublicNegativeEdge graph (source).success × Bool
local notation "kind" => initialMixedSignedKind D x divides twoPower (leftMirrorBase leftWide divides) rightBase
local notation "num" => initialMixedSignedKindNumber period phasePeriod
local notation "arms" => (fieldedInitialMixedSignedLabelProgram D leftWide divides twoPower rightBase).run x

private theorem fieldedInitialSignedEdgeRosterProgram_run :
    (fieldedInitialSignedEdgeRosterProgram D).run x = publicNegativeRoster graph := by
  simp only [fieldedInitialSignedEdgeRosterProgram,Program.comp_run,Program.restrictInput_run,projectFirst_run,
    seededCheckerboardMapProgram_exact,fieldedNonzeroConnectedSeedProgram_source,publicNegativeRoster]

private theorem fieldedInitialMixedSignedByEdgeProgram_run :
    let rows := (arms).1.flatten ++ (arms).2.flatten
    (fieldedInitialMixedSignedByEdgeProgram D leftWide divides twoPower rightBase).run x =
      (publicNegativeRoster graph).map (slotsAtEdge rows) := by
  intro rows
  simp only [fieldedInitialMixedSignedByEdgeProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,appendFramedList_run,flattenFramedList_run,retainedWordRow_run,
    fieldedInitialSignedEdgeRosterProgram_run]
  exact List.map_congr_left (fun e _ => slotsAtEdgeProgram_run rows e)

private theorem fixed_site_words {A : Type} {n : ℕ} (rows : List (List A))
    (size : rows.length = n) (width : Fin n → ℕ) (read : ∀ i, Fin (width i) → A)
    (rowWidth : ∀ i : Fin n, (rows.get (i.cast size.symm)).length = width i)
    (exactAt : ∀ (i : Fin n) (j : Fin (width i)),
      (rows[i.val]?).bind (·[j.val]?) = some (read i j)) :
    rows = List.ofFn (fun i => List.ofFn (read i)) := by
  apply List.ext_getElem
  · rw [size,List.length_ofFn]
  · intro i hrow _
    rw [List.getElem_ofFn]
    let v : Fin n := ⟨i,size ▸ hrow⟩
    apply List.ext_getElem
    · rw [List.length_ofFn]
      exact rowWidth v
    · intro k krow kcols
      rw [List.getElem_ofFn]
      have visible : rows[i]? = some rows[i] := List.getElem?_eq_getElem hrow
      have row := exactAt v ⟨k,by simpa only [List.length_ofFn] using kcols⟩
      change (rows[i]?).bind (·[k]?) = _ at row
      rw [visible,Option.bind_some,List.getElem?_eq_getElem krow] at row
      exact Option.some.inj row

private def printedOriginalArm (e : Wire) : ExteriorSiteFlag × ℕ :=
  (checkerboardArmAt graph (publicBlockEdgeDart graph e.1.val e.2),((num) ((kind) e)).val)

private theorem printed_signed_arm_length (last : NativeSourceUnit period phasePeriod) (row : List ExteriorSiteFlag) :
    ((rightSignedArmRosterProgram divides twoPower last).run row).length = (checkerboardArmWord row).length := by
  rw [rightSignedArmRosterProgram_run,List.length_map,List.length_range,List.length_reverse]

private theorem mixed_signed_left_rows :
    (arms).1 = List.ofFn (fun v => List.ofFn (fun j => printedOriginalArm D leftWide divides twoPower rightBase x
      (initialLeftSiteSignedRail D x v j))) := by
  have raw : (arms).1 = List.ofFn (fun v : Fin (graph).val.leftVertices =>
      (rightSignedArmRosterProgram divides twoPower (leftMirrorBase leftWide divides)).run
        (checkerboardPrintedSiteRow graph (.inl v))) := by
    simp only [fieldedInitialMixedSignedLabelProgram,Program.fanout_run,fieldedInitialLeftSignedArmRosterProgram_exact]
  apply fixed_site_words (arms).1 (by first | rw [raw,List.length_ofFn] | (rw [raw]; dsimp only; rw [List.length_ofFn]))
    (fun v => (checkerboardArmWord (checkerboardPrintedSiteRow graph (.inl v))).length)
  · intro v
    have word : ((arms).1).get (v.cast (by first | rw [raw,List.length_ofFn] | (rw [raw]; dsimp only; rw [List.length_ofFn]))) =
        (rightSignedArmRosterProgram divides twoPower (leftMirrorBase leftWide divides)).run
          (checkerboardPrintedSiteRow graph (.inl v)) := by
      simp only [List.get_eq_getElem,Fin.val_cast,raw,List.getElem_ofFn,Fin.eta]
    rw [word,printed_signed_arm_length]
  · exact fieldedInitialMixedSignedLabelProgram_left D leftWide divides twoPower rightBase x

private theorem mixed_signed_right_rows :
    (arms).2 = List.ofFn (fun v => List.ofFn (fun j => printedOriginalArm D leftWide divides twoPower rightBase x
      (initialRightSiteSignedRail D x v j))) := by
  have raw := fieldedInitialRightSignedArmRosterProgram_exact divides twoPower rightBase D x
  have size : (arms).2.length = (graph).val.rightVertices := by
    simp only [fieldedInitialMixedSignedLabelProgram,Program.fanout_run,Program.comp_run,mapFramedList_run,
      List.length_map,raw,List.length_ofFn]
  apply fixed_site_words (arms).2 size (initialRightSiteArmCount D x)
  · intro v
    simp only [fieldedInitialMixedSignedLabelProgram,Program.fanout_run,Program.comp_run,mapFramedList_run,
      List.get_eq_getElem, Fin.val_cast, List.getElem_map, List.length_map, raw, List.getElem_ofFn, Fin.eta,
          printed_signed_arm_length]
    rfl
  · exact fieldedInitialMixedSignedLabelProgram_right D leftWide divides twoPower rightBase x

local notation "printed" => printedOriginalArm D leftWide divides twoPower rightBase x

private theorem mem_initialMixedSignedArmRows (entry : ExteriorSiteFlag × ℕ) :
    entry ∈ (arms).1.flatten ++ (arms).2.flatten ↔ ∃ e : Wire, entry = printed e := by
  rw [mixed_signed_left_rows,mixed_signed_right_rows,List.mem_append]
  constructor
  · rintro (seen | seen)
    · obtain ⟨row,inRows,inRow⟩ := List.mem_flatten.mp seen
      obtain ⟨v,rfl⟩ := List.mem_ofFn.mp inRows
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp inRow
      exact ⟨initialLeftSiteSignedRail D x v j,rfl⟩
    · obtain ⟨row,inRows,inRow⟩ := List.mem_flatten.mp seen
      obtain ⟨v,rfl⟩ := List.mem_ofFn.mp inRows
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp inRow
      exact ⟨initialRightSiteSignedRail D x v j,rfl⟩
  · rintro ⟨e,rfl⟩
    obtain ⟨⟨v,j⟩,rfl⟩ := (initialMixedOriginalArmIndex D x).symm.surjective e
    cases v with
    | inl v =>
      left
      exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨v,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
    | inr v =>
      right
      exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨v,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

private theorem printedOriginalArm_dart_injective : Function.Injective (armAddress ∘ printed) := by
  intro a b same
  have dart : publicBlockEdgeDart graph a.1.val a.2 = publicBlockEdgeDart graph b.1.val b.2 := Fin.ext same
  have pair : (a.1.val,a.2) = (b.1.val,b.2) := (publicOldDartChart graph).injective dart
  exact Prod.ext (Subtype.ext (congrArg (fun p : Fin (graph).val.edges.length × Bool => p.1) pair))
    (congrArg (fun p : Fin (graph).val.edges.length × Bool => p.2) pair)

set_option maxHeartbeats 600000 in
private theorem mixed_signed_slot_at_dart (e : Wire) :
    slotAtDart ((arms).1.flatten ++ (arms).2.flatten) (armAddress (printed e)) = ((num) ((kind) e)).val := by
  let rows := (arms).1.flatten ++ (arms).2.flatten
  let keys := rows.map armAddress
  let i := keys.idxOf (armAddress (printed e))
  have found : i < keys.length := List.idxOf_lt_length_iff.mpr
    (List.mem_map.mpr ⟨printed e, (mem_initialMixedSignedArmRows D leftWide divides twoPower rightBase x _).mpr
        ⟨e, rfl⟩, rfl⟩)
  have fits : i < rows.length := by simpa only [keys,List.length_map] using found
  have address : armAddress (rows[i]'fits) = armAddress (printed e) := by
    have read : (rows.map armAddress)[i]'found = armAddress (printed e) := List.getElem_idxOf found
    rw [List.getElem_map] at read
    exact read
  obtain ⟨u,row⟩ := (mem_initialMixedSignedArmRows D leftWide divides twoPower rightBase x _).mp
    (List.getElem_mem fits)
  have same : u = e := printedOriginalArm_dart_injective D leftWide divides twoPower rightBase x
    ((congrArg armAddress row).symm.trans address)
  change (rows[i]?.getD ((0,false,0),0)).2 = _
  first | rw [List.getElem?_eq_getElem fits,Option.getD_some,row,same] | (rw [List.getElem?_eq_getElem fits, Option.getD_some, row]; dsimp only; rw [same])
  rfl

set_option maxHeartbeats 400000 in
/-- Every emitted pair uses the two actual signed slot labels of
the same original negative edge, in its original compact rank order. -/
theorem fieldedInitialMixedSignedByEdgeProgram_exact :
    (fieldedInitialMixedSignedByEdgeProgram D leftWide divides twoPower rightBase).run x =
      List.ofFn (fun i =>
        let e := (publicNegativeEdgeRank graph (source).success).symm i
        (((num) ((kind) (e,false))).val,((num) ((kind) (e,true))).val)) := by
  rw [fieldedInitialMixedSignedByEdgeProgram_run]
  let rows := (arms).1.flatten ++ (arms).2.flatten
  apply List.ext_getElem
  · simp only [List.length_map,List.length_ofFn]
  · intro n h _
    rw [List.getElem_map,List.getElem_ofFn]
    let i : Fin (publicNegativeRoster graph).length := ⟨n,by simpa only [List.length_map] using h⟩
    let e := (publicNegativeEdgeRank graph (source).success).symm i
    have original : (publicNegativeRoster graph)[n]'i.isLt = e.val.val := by
      have rank : (publicNegativeRoster graph).idxOf e.val.val = n :=
        congrArg Fin.val ((publicNegativeEdgeRank graph (source).success).apply_symm_apply i)
      have read := List.getElem_idxOf (xs := publicNegativeRoster graph) (x := e.val.val) (by rw [rank]; exact i.isLt)
      simpa only [rank] using read
    change slotsAtEdge rows ((publicNegativeRoster graph)[n]'i.isLt) =
      (((num) ((kind) (e,false))).val,((num) ((kind) (e,true))).val)
    rw [original]
    have named (b : Bool) : armAddress (printed (e,b)) = 2*e.val.val+b.toNat :=
      publicBlockEdgeDart_val graph e.val b
    have even := mixed_signed_slot_at_dart D leftWide divides twoPower rightBase x (e,false)
    have odd := mixed_signed_slot_at_dart D leftWide divides twoPower rightBase x (e,true)
    rw [named false,Bool.toNat_false,Nat.add_zero] at even
    rw [named true,Bool.toNat_true] at odd
    exact Prod.ext even odd

end SymPlGH.Record
