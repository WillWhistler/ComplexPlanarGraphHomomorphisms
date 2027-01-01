module

public import SymPlGH.Bridge.XZZSelectedIndexListProgram
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# Source-paid XZZ exponent-word schedule

The input has one physical unit marker per source degree. Every
candidate exponent pair comes from frames of that input plus one
constant frame. A bounded filter retains precisely the pairs with
sum at most the degree, and each output word is cut from the input
markers. Thus the quadratic number of rows and their unary payloads
are paid for by the source input length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev U_xZZExplicitExponentWordsProgram := listBitEncoding unitBitEncoding
abbrev N_xZZExplicitExponentWordsProgram := natBitEncoding
abbrev XZZExplicitExponentWordsProgram.NN := prodBitEncoding N_xZZExplicitExponentWordsProgram N_xZZExplicitExponentWordsProgram
open XZZExplicitExponentWordsProgram
abbrev XZZExplicitExponentWordsProgram.W := (List Unit × List Unit) × List Unit
abbrev XZZExplicitExponentWordsProgram.WE := prodBitEncoding (prodBitEncoding U_xZZExplicitExponentWordsProgram U_xZZExplicitExponentWordsProgram) U_xZZExplicitExponentWordsProgram
abbrev XZZExplicitExponentWordsProgram.WL := listBitEncoding WE

/-- The physical marker list supplies indices from zero through its
length, including the final endpoint. -/
noncomputable def xzzPhysicalExponentIndexRangeProgram :
    Program (List Unit) (List ℕ) U_xZZExplicitExponentWordsProgram (listBitEncoding N_xZZExplicitExponentWordsProgram) := by
  let padded : Program (List Unit) (List Unit) U_xZZExplicitExponentWordsProgram U_xZZExplicitExponentWordsProgram :=
    (consFramedList unitBitEncoding).comp
      ((constant U_xZZExplicitExponentWordsProgram unitBitEncoding ()).fanout
        (Program.identity U_xZZExplicitExponentWordsProgram))
  exact ((mapFramedList (projectFirst N_xZZExplicitExponentWordsProgram unitBitEncoding)).comp
    (enumerateFramedList unitBitEncoding)).comp padded

/-- The exponent range lists `0, …, n`. -/
@[simp] theorem xzzPhysicalExponentIndexRangeProgram_run
    (markers : List Unit) :
    xzzPhysicalExponentIndexRangeProgram.run markers =
      List.range (markers.length + 1) := by
  simp [xzzPhysicalExponentIndexRangeProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    List.range_succ_eq_map, Function.comp_def, projectFirst]
  have h : (List.finRange markers.length).map
      (fun index : Fin markers.length => index.val) =
        List.range markers.length :=
    List.map_coe_finRange_eq_range
  simpa only [List.map_map, Function.comp_def, Nat.succ_eq_add_one]
    using congrArg (List.map Nat.succ) h

/-- Both free exponents are drawn from physical source-paid frames. -/
noncomputable def xzzPhysicalExponentPairProgram :
    Program (List Unit) (List (ℕ × ℕ)) U_xZZExplicitExponentWordsProgram
      (listBitEncoding NN) :=
  (cartesianFramedList N_xZZExplicitExponentWordsProgram N_xZZExplicitExponentWordsProgram).comp
    (xzzPhysicalExponentIndexRangeProgram.fanout
      xzzPhysicalExponentIndexRangeProgram)

/-- The exponent pair program lists all pairs of exponents. -/
@[simp] theorem xzzPhysicalExponentPairProgram_run
    (markers : List Unit) :
    xzzPhysicalExponentPairProgram.run markers =
      (List.range (markers.length + 1)) ×ˢ
        (List.range (markers.length + 1)) := by
  simp [xzzPhysicalExponentPairProgram, SProd.sprod,
    List.product, List.flatMap_def]

/-- Retain a pair exactly when the third exponent is nonnegative. -/
noncomputable def xzzExponentPairWithinMarkersProgram :
    Program (List Unit × (ℕ × ℕ)) Bool
      (prodBitEncoding U_xZZExplicitExponentWordsProgram NN) boolBitEncoding := by
  let markers := projectFirst U_xZZExplicitExponentWordsProgram NN
  let pair := projectSecond U_xZZExplicitExponentWordsProgram NN
  let left := (projectFirst N_xZZExplicitExponentWordsProgram N_xZZExplicitExponentWordsProgram).comp pair
  let right := (projectSecond N_xZZExplicitExponentWordsProgram N_xZZExplicitExponentWordsProgram).comp pair
  let total := add.comp (left.fanout right)
  let bound := successor.comp
    ((lengthFramedList unitBitEncoding).comp markers)
  exact lessThan.comp (total.fanout bound)

/-- The pair test checks that the two exponents sum to at most `n`. -/
@[simp] theorem xzzExponentPairWithinMarkersProgram_run
    (markers : List Unit) (left right : ℕ) :
    xzzExponentPairWithinMarkersProgram.run
        (markers, (left, right)) =
      decide (left + right ≤ markers.length) := by
  simp [xzzExponentPairWithinMarkersProgram]

/-- The filtered row-major pair list, with all output frames charged
to the source marker list. -/
noncomputable def xzzPhysicalExponentFilteredPairsProgram :
    Program (List Unit) (List (ℕ × ℕ)) U_xZZExplicitExponentWordsProgram
      (listBitEncoding NN) :=
  retainedFramedFilter U_xZZExplicitExponentWordsProgram NN xzzPhysicalExponentPairProgram
    xzzExponentPairWithinMarkersProgram

/-- The filtered pairs program returns the pairs of numbers from `0` to `n` with sum at most `n`,
    where `n` is the number of markers. -/
@[simp] theorem xzzPhysicalExponentFilteredPairsProgram_run
    (markers : List Unit) :
    xzzPhysicalExponentFilteredPairsProgram.run markers =
      ((List.range (markers.length + 1)) ×ˢ
        (List.range (markers.length + 1))).filter
          (fun pair => pair.1 + pair.2 ≤ markers.length) := by
  simp only [xzzPhysicalExponentFilteredPairsProgram,
    retainedFramedFilter_run,
    xzzPhysicalExponentPairProgram_run]
  congr 1

/-- Cut the three unary exponent words from one physical marker list. -/
noncomputable def xzzExponentWordOfPairProgram :
    Program (List Unit × (ℕ × ℕ)) W
      (prodBitEncoding U_xZZExplicitExponentWordsProgram NN) WE := by
  let markers := projectFirst U_xZZExplicitExponentWordsProgram NN
  let pair := projectSecond U_xZZExplicitExponentWordsProgram NN
  let left := (projectFirst N_xZZExplicitExponentWordsProgram N_xZZExplicitExponentWordsProgram).comp pair
  let right := (projectSecond N_xZZExplicitExponentWordsProgram N_xZZExplicitExponentWordsProgram).comp pair
  let total := add.comp (left.fanout right)
  let firstWord := (takeFramedList unitBitEncoding).comp
    (left.fanout markers)
  let secondWord := (takeFramedList unitBitEncoding).comp
    (right.fanout markers)
  let thirdWord := (dropVariableFramedList unitBitEncoding).comp
    (total.fanout markers)
  exact (firstWord.fanout secondWord).fanout thirdWord

/-- The exponent word of a pair takes the corresponding prefixes of the markers. -/
@[simp] theorem xzzExponentWordOfPairProgram_run
    (markers : List Unit) (left right : ℕ) :
    xzzExponentWordOfPairProgram.run
        (markers, (left, right)) =
      ((markers.take left, markers.take right),
        markers.drop (left + right)) := by
  simp [xzzExponentWordOfPairProgram]

/-- Print the complete physical exponent-word list from a unary
source degree. -/
noncomputable def xzzExplicitExponentWordsFromMarkersProgram :
    Program (List Unit) (List W) U_xZZExplicitExponentWordsProgram WL :=
  (retainedWordRow xzzExponentWordOfPairProgram).comp
    ((Program.identity U_xZZExplicitExponentWordsProgram).fanout
      xzzPhysicalExponentFilteredPairsProgram)

/-- The exponent words program lists the exponent words of the filtered pairs. -/
@[simp] theorem xzzExplicitExponentWordsFromMarkersProgram_run
    (markers : List Unit) :
    xzzExplicitExponentWordsFromMarkersProgram.run markers =
      (((List.range (markers.length + 1)) ×ˢ
        (List.range (markers.length + 1))).filter
          (fun pair => pair.1 + pair.2 ≤ markers.length)).map
        (fun pair =>
          ((markers.take pair.1, markers.take pair.2),
            markers.drop (pair.1 + pair.2))) := by
  simp [xzzExplicitExponentWordsFromMarkersProgram]

private def wordOfDegreeThreeIndex (n : ℕ)
    (index : DegreeThreeIndex n) : W :=
  ((List.replicate index.val.1.val (),
      List.replicate index.val.2.val ()),
    List.replicate (n - index.val.1.val - index.val.2.val) ())

private theorem explicitExponentWords_as_indexMap (n : ℕ) :
    List.ofFn (xzzExplicitExponentWords n) =
      (explicitDegreeThreeIndices n).map
        (wordOfDegreeThreeIndex n) := by
  change List.ofFn (fun column : Fin (explicitDegreeThreeIndices n).length =>
      wordOfDegreeThreeIndex n
        ((explicitDegreeThreeIndices n).get column)) = _
  rw [List.ofFn_comp', List.ofFn_get]

private theorem filter_map_degree_three_words
    (n : ℕ)
    (pairs : List (Fin (n + 1) × Fin (n + 1))) :
    (pairs.filterMap (fun pair =>
        if h : pair.1.val + pair.2.val ≤ n then
          some (⟨pair, h⟩ : DegreeThreeIndex n)
        else none)).map (wordOfDegreeThreeIndex n) =
      (pairs.filter (fun pair =>
        pair.1.val + pair.2.val ≤ n)).map
          (fun pair =>
            ((List.replicate pair.1.val (),
                List.replicate pair.2.val ()),
              List.replicate
                (n - pair.1.val - pair.2.val) ())) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      by_cases h : pair.1.val + pair.2.val ≤ n <;>
        simp [h, ih, wordOfDegreeThreeIndex]

private theorem mapPairProduct
    {α β γ δ : Type*} (first : List α) (second : List β)
    (f : α → γ) (g : β → δ) :
    (first.map f) ×ˢ (second.map g) =
      (first ×ˢ second).map
        (fun pair => (f pair.1, g pair.2)) := by
  induction first with
  | nil => simp
  | cons entry rest ih =>
      simp [List.product_cons, List.map_append,
        List.map_map, ih, Function.comp_def]

private theorem filtered_map_transport
    {α β γ : Type*} (items : List α)
    (f : α → β) (predicate : β → Bool)
    (g : β → γ) :
    (items.filter (fun item => predicate (f item))).map
        (fun item => g (f item)) =
      ((items.map f).filter predicate).map g := by
  induction items with
  | nil => rfl
  | cons entry rest ih =>
      cases h : predicate (f entry) <;> simp [h, ih]

private theorem physical_words_of_valid_pair (n left right : ℕ)
    (h : left + right ≤ n) :
    (((List.replicate n ()).take left,
        (List.replicate n ()).take right),
      (List.replicate n ()).drop (left + right)) =
      ((List.replicate left (), List.replicate right ()),
        List.replicate (n - left - right) ()) := by
  have hl : left ≤ n := by omega
  have hr : right ≤ n := by omega
  have hsub : n - (left + right) = n - left - right := by
    omega
  rw [List.take_replicate, List.take_replicate,
    List.drop_replicate]
  simp [Nat.min_eq_left hl, Nat.min_eq_left hr, hsub]

/-- Printing from exactly `n` source markers returns the explicit
degree-three exponent rows used by the physical interpolation matrix. -/
theorem xzzExplicitExponentWordsFromMarkersProgram_explicit
    (n : ℕ) :
    xzzExplicitExponentWordsFromMarkersProgram.run
        (List.replicate n ()) =
      List.ofFn (xzzExplicitExponentWords n) := by
  rw [xzzExplicitExponentWordsFromMarkersProgram_run,
    explicitExponentWords_as_indexMap]
  simp only [List.length_replicate, explicitDegreeThreeIndices]
  rw [filter_map_degree_three_words]
  let pairs := (List.finRange (n + 1)) ×ˢ
    (List.finRange (n + 1))
  let toNat : Fin (n + 1) × Fin (n + 1) → ℕ × ℕ :=
    fun pair => (pair.1.val, pair.2.val)
  have hprod : pairs.map toNat =
      (List.range (n + 1)) ×ˢ
        (List.range (n + 1)) := by
    dsimp [pairs, toNat]
    rw [← mapPairProduct]
    simp only [List.map_coe_finRange_eq_range]
  have htransport := filtered_map_transport pairs toNat
    (fun pair => decide (pair.1 + pair.2 ≤ n))
    (fun pair =>
      ((List.replicate pair.1 (),
          List.replicate pair.2 ()),
        List.replicate (n - pair.1 - pair.2) ()))
  rw [hprod] at htransport
  have hphysical :
      (((List.range (n + 1)) ×ˢ
        (List.range (n + 1))).filter
          (fun pair => pair.1 + pair.2 ≤ n)).map
        (fun pair =>
          (((List.replicate n ()).take pair.1,
              (List.replicate n ()).take pair.2),
            (List.replicate n ()).drop (pair.1 + pair.2))) =
      (((List.range (n + 1)) ×ˢ
        (List.range (n + 1))).filter
          (fun pair => pair.1 + pair.2 ≤ n)).map
        (fun pair =>
          ((List.replicate pair.1 (),
              List.replicate pair.2 ()),
            List.replicate (n - pair.1 - pair.2) ())) := by
    apply List.map_congr_left
    intro pair hpair
    have hvalid : pair.1 + pair.2 ≤ n := by
      simpa using (List.mem_filter.mp hpair).2
    exact physical_words_of_valid_pair n pair.1 pair.2 hvalid
  exact hphysical.trans (by
    simpa only [pairs, toNat, SProd.sprod] using htransport.symm)

/-- Print both physical exponent schedules and then the exact
selected positions from two source-paid unary degree lists. -/
noncomputable def xzzSelectedPositionsFromMarkersProgram :
    Program (List Unit × List Unit) (List ℕ)
      (prodBitEncoding U_xZZExplicitExponentWordsProgram U_xZZExplicitExponentWordsProgram)
      (listBitEncoding N_xZZExplicitExponentWordsProgram) :=
  xzzSelectedPositionsFromWordsProgram.comp
    (xzzExplicitExponentWordsFromMarkersProgram.parallel
      xzzExplicitExponentWordsFromMarkersProgram)

/-- On marker lists of lengths `nCycle` and `nCross`, the selected positions program returns the
    explicit selected coefficient indices for those lengths. -/
theorem xzzSelectedPositionsFromMarkersProgram_explicit
    (nCycle nCross : ℕ) :
    xzzSelectedPositionsFromMarkersProgram.run
        (List.replicate nCycle (),
          List.replicate nCross ()) =
      (explicitSelectedCoefficientIndices nCycle nCross).map Fin.val := by
  simp only [xzzSelectedPositionsFromMarkersProgram,
    Program.comp_run, Program.parallel_run,
    xzzExplicitExponentWordsFromMarkersProgram_explicit]
  exact xzzSelectedPositionsFromWordsProgram_explicit
    nCycle nCross

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

private theorem flatten_fixed_unit_blocks {Edge : Type}
    (edges : List Edge) (width : ℕ) :
    (edges.map fun _ => List.replicate width ()).flatten =
      List.replicate (width * edges.length) () := by
  induction edges with
  | nil => simp
  | cons edge rest ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.length_cons, ih]
      calc
        List.replicate width () ++
            List.replicate (width * rest.length) () =
          List.replicate (width + width * rest.length) () :=
            (List.replicate_add width
              (width * rest.length) ()).symm
        _ = List.replicate (width * (rest.length + 1)) () := by
          congr 1
          simp [Nat.mul_succ, Nat.add_comm]

/-- Emit a fixed number of physical degree markers per source edge. -/
noncomputable def xzzFixedMarkersPerEdgeProgram
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (width : ℕ) :
    Program (List Edge) (List Unit)
      (listBitEncoding edgeEncoding) U_xZZExplicitExponentWordsProgram :=
  (flattenFramedList unitBitEncoding).comp
    (mapFramedList (constant edgeEncoding U_xZZExplicitExponentWordsProgram
      (List.replicate width ())))

/-- The markers program lists `width` markers per edge. -/
@[simp] theorem xzzFixedMarkersPerEdgeProgram_run
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (width : ℕ) (edges : List Edge) :
    (xzzFixedMarkersPerEdgeProgram edgeEncoding width).run
        edges = List.replicate (width * edges.length) () := by
  simp only [xzzFixedMarkersPerEdgeProgram,
    Program.comp_run, flattenFramedList_run,
    mapFramedList_run]
  have hfun :
      (constant edgeEncoding U_xZZExplicitExponentWordsProgram
        (List.replicate width ())).run =
      (fun _ : Edge => List.replicate width ()) := by
    funext edge
    simp
  rw [hfun]
  exact flatten_fixed_unit_blocks edges width

/-- From a physically framed source edge list, emit the two degrees
`4|E|` and `2|E|` as unary marker lists. -/
noncomputable def xzzSourceEdgeDegreeMarkersProgram
    {Edge : Type} (edgeEncoding : BitEncoding Edge) :
    Program (List Edge) (List Unit × List Unit)
      (listBitEncoding edgeEncoding)
      (prodBitEncoding U_xZZExplicitExponentWordsProgram U_xZZExplicitExponentWordsProgram) :=
  (xzzFixedMarkersPerEdgeProgram edgeEncoding 4).fanout
    (xzzFixedMarkersPerEdgeProgram edgeEncoding 2)

/-- The edge degree markers program writes the degree markers of the edges. -/
@[simp] theorem xzzSourceEdgeDegreeMarkersProgram_run
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (edges : List Edge) :
    (xzzSourceEdgeDegreeMarkersProgram edgeEncoding).run edges =
      (List.replicate (4 * edges.length) (),
        List.replicate (2 * edges.length) ()) := by
  simp [xzzSourceEdgeDegreeMarkersProgram]

/-- The complete source-paid selected-index printer from a framed
edge list, ready to feed the rational two-grid readout. -/
noncomputable def xzzSelectedPositionsFromEdgeFramesProgram
    {Edge : Type} (edgeEncoding : BitEncoding Edge) :
    Program (List Edge) (List ℕ)
      (listBitEncoding edgeEncoding)
      (listBitEncoding N_xZZExplicitExponentWordsProgram) :=
  xzzSelectedPositionsFromMarkersProgram.comp
    (xzzSourceEdgeDegreeMarkersProgram edgeEncoding)

/-- The selected positions program computes the selected positions. -/
theorem xzzSelectedPositionsFromEdgeFramesProgram_explicit
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (edges : List Edge) :
    (xzzSelectedPositionsFromEdgeFramesProgram edgeEncoding).run
        edges =
      (explicitSelectedCoefficientIndices
        (4 * edges.length) (2 * edges.length)).map Fin.val := by
  simp only [xzzSelectedPositionsFromEdgeFramesProgram,
    Program.comp_run, xzzSourceEdgeDegreeMarkersProgram_run]
  exact xzzSelectedPositionsFromMarkersProgram_explicit
    (4 * edges.length) (2 * edges.length)

/-- Enumerate the physical frames of one exponent-word list. -/
noncomputable def xzzExponentWordRowPositionsProgram :
    Program (List W) (List ℕ) WL
      (listBitEncoding N_xZZExplicitExponentWordsProgram) :=
  (mapFramedList (projectFirst N_xZZExplicitExponentWordsProgram WE)).comp
    (enumerateFramedList WE)

/-- The row positions program lists the positions of the exponent words. -/
@[simp] theorem xzzExponentWordRowPositionsProgram_run
    (words : List W) :
    xzzExponentWordRowPositionsProgram.run words =
      List.range words.length := by
  simp [xzzExponentWordRowPositionsProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    List.map_coe_finRange_eq_range, Function.comp_def]

/-- Ordered cap-length row pairs from two source-paid degree lists. -/
noncomputable def xzzCapGridFromMarkersProgram :
    Program (List Unit × List Unit) (List (ℕ × ℕ))
      (prodBitEncoding U_xZZExplicitExponentWordsProgram U_xZZExplicitExponentWordsProgram)
      (listBitEncoding NN) := by
  let cycle := (xzzExponentWordRowPositionsProgram.comp
    xzzExplicitExponentWordsFromMarkersProgram).comp
      (projectFirst U_xZZExplicitExponentWordsProgram U_xZZExplicitExponentWordsProgram)
  let cross := (xzzExponentWordRowPositionsProgram.comp
    xzzExplicitExponentWordsFromMarkersProgram).comp
      (projectSecond U_xZZExplicitExponentWordsProgram U_xZZExplicitExponentWordsProgram)
  exact (cartesianFramedList N_xZZExplicitExponentWordsProgram N_xZZExplicitExponentWordsProgram).comp
    (cycle.fanout cross)

/-- On marker lists of lengths `nCycle` and `nCross`, the cap grid program returns all pairs of
    indices of the explicit degree-three index lists of those lengths. -/
theorem xzzCapGridFromMarkersProgram_explicit
    (nCycle nCross : ℕ) :
    xzzCapGridFromMarkersProgram.run
        (List.replicate nCycle (),
          List.replicate nCross ()) =
      (List.range (explicitDegreeThreeIndices nCycle).length) ×ˢ
        (List.range (explicitDegreeThreeIndices nCross).length) := by
  simp only [xzzCapGridFromMarkersProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    xzzExponentWordRowPositionsProgram_run,
    xzzExplicitExponentWordsFromMarkersProgram_explicit,
    List.length_ofFn, cartesianFramedList_run]
  rfl

/-- Ordered physical cap-length query grid from one framed entry per
source edge. -/
noncomputable def xzzCapGridFromEdgeFramesProgram
    {Edge : Type} (edgeEncoding : BitEncoding Edge) :
    Program (List Edge) (List (ℕ × ℕ))
      (listBitEncoding edgeEncoding)
      (listBitEncoding NN) :=
  xzzCapGridFromMarkersProgram.comp
    (xzzSourceEdgeDegreeMarkersProgram edgeEncoding)

/-- The cap grid program computes the cap grid. -/
theorem xzzCapGridFromEdgeFramesProgram_explicit
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (edges : List Edge) :
    (xzzCapGridFromEdgeFramesProgram edgeEncoding).run edges =
      (List.range (explicitDegreeThreeIndices
        (4 * edges.length)).length) ×ˢ
      (List.range (explicitDegreeThreeIndices
        (2 * edges.length)).length) := by
  simp only [xzzCapGridFromEdgeFramesProgram,
    Program.comp_run, xzzSourceEdgeDegreeMarkersProgram_run]
  exact xzzCapGridFromMarkersProgram_explicit
    (4 * edges.length) (2 * edges.length)

/-- The printed natural cap pairs match the exact finite row pair
order used by the two-grid graph-answer list. -/
theorem xzzCapGridFromEdgeFramesProgram_finPairs
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (edges : List Edge) :
    (xzzCapGridFromEdgeFramesProgram edgeEncoding).run edges =
      (((List.finRange (explicitDegreeThreeIndices
          (4 * edges.length)).length).product
        (List.finRange (explicitDegreeThreeIndices
          (2 * edges.length)).length)).map
        (fun pair => (pair.1.val, pair.2.val))) := by
  rw [xzzCapGridFromEdgeFramesProgram_explicit]
  simpa only [SProd.sprod, List.map_coe_finRange_eq_range]
    using (mapPairProduct
      (List.finRange (explicitDegreeThreeIndices
        (4 * edges.length)).length)
      (List.finRange (explicitDegreeThreeIndices
        (2 * edges.length)).length)
      Fin.val Fin.val)

end SymPlGH.Bridge
