module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerOrientPrograms
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
import all Init.Data.List.Sort.Basic

/-!
# Programs for the weight lines of the vertices

Theorem 17.23 with Lemma 17.8: costed programs for `fieldLegOf`, `vertexLine`,
`vertexKey`, `vertexCountN`, the consumption order (an insertion sort, equal to the merge sort of
`CompilerScan` when the keys are distinct on the vertices) and `consumedLines`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Geometry Strand

abbrev CompilerLinePrograms.KI := prodBitEncoding natBitEncoding wctxBits
open CompilerLinePrograms

/-- `fieldLegOf`. -/
def fieldLegOfProgram : Program (ℕ × WCtx) ℕ KI natBitEncoding := by
  let lc := legCountProgram.comp (kPos.fanout kCtx)
  let isLeaf := andBoolProgram.comp (((ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp
    (equal.comp (kPos.fanout (constant KI natBitEncoding 0)))).fanout
      (equal.comp (lc.fanout (constant KI natBitEncoding 0))))
  let last := legPosProgram.comp (((kPos.fanout (subtract.comp (lc.fanout (constant KI natBitEncoding 1))))).fanout kCtx)
  exact (selectByBool natBitEncoding).comp (isLeaf.fanout ((upOfProgram.comp (kPos.fanout kCtx)).fanout last))

/-- The field-leg program computes the field leg of a vertex. -/
theorem fieldLegOfProgram_run (steps : List WalkStep) (u : ℕ) :
    fieldLegOfProgram.run (u, wctxOf steps) = fieldLegOf steps u := by
  have hc : (wctxOf steps).1 = steps := rfl
  simp only [fieldLegOfProgram, Program.comp_run, Program.fanout_run, kPos_run, kCtx_run, selectByBool_run,
    andBoolProgram_run, ofFiniteDomain_run, equal_run, constant_run, subtract_run, legCountProgram_run,
    upOfProgram_run, legPosProgram_run]
  unfold fieldLegOf
  by_cases h : u ≠ 0 ∧ legCount steps u = 0 <;> simp_all

/-- The field leg returned is at most the number of steps. -/
theorem fieldLegOfProgram_le (u : ℕ) (c : WCtx) : fieldLegOfProgram.run (u, c) ≤ c.1.length := by
  simp only [fieldLegOfProgram, Program.comp_run, Program.fanout_run, selectByBool_run]
  split_ifs
  · exact findPosition_le _ _ _
  · exact findPosition_le _ _ _

variable {N : ℕ} (hN : 0 < N)

/-- The residue modulo `N` as a letter index. -/
def residueProgram : Program ℕ (Fin N) natBitEncoding (finBitEncoding N) :=
  (selectFramedListGetD (finBitEncoding N) ⟨0, hN⟩).comp
    (((projectSecond natBitEncoding natBitEncoding).comp (naturalDivMod.comp
      ((Program.identity natBitEncoding).fanout (constant natBitEncoding natBitEncoding N)))).fanout
      (constant natBitEncoding (listBitEncoding (finBitEncoding N)) (List.finRange N)))

/-- The residue program computes the residue of a degree modulo `N`. -/
theorem residueProgram_run (d : ℕ) : (residueProgram hN).run d = residue hN d := by
  have h : d % N < (List.finRange N).length := by simpa using Nat.mod_lt d hN
  simp [residueProgram, residue, List.getElem?_eq_getElem h]

/-- Bits of a line letter. -/
abbrev lineBits (N : ℕ) : BitEncoding (LineLetter N) := prodBitEncoding (finBitEncoding N) boolBitEncoding

/-- `vertexLine`. -/
def vertexLineProgram : Program (ℕ × WCtx) (LineLetter N) KI (lineBits N) := by
  let deg := degreeAtProgram.comp (kPos.fanout kCtx)
  let r := (residueProgram hN).comp deg
  let even := (ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp (parity.comp deg)
  let o := (ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp
    (outNProgram.comp ((fieldLegOfProgram).fanout kCtx))
  exact r.fanout ((selectByBool boolBitEncoding).comp (even.fanout ((constant KI boolBitEncoding false).fanout o)))

/-- The vertex line program computes the weight line of a vertex. -/
theorem vertexLineProgram_run (steps : List WalkStep) (u : ℕ) :
    (vertexLineProgram hN).run (u, wctxOf steps) = vertexLine hN steps u := by
  have hl : fieldLegOf steps u ≤ steps.length := by
    rw [← fieldLegOfProgram_run]; exact fieldLegOfProgram_le u _
  simp only [vertexLineProgram, Program.comp_run, Program.fanout_run, kPos_run, kCtx_run, selectByBool_run,
    ofFiniteDomain_run, parity_run, constant_run, degreeAtProgram_run, residueProgram_run,
    fieldLegOfProgram_run]
  rw [outNProgram_run steps _ hl]
  unfold vertexLine
  by_cases h : degreeAt steps u % 2 = 0
  · simp [h]
  · have h' : degreeAt steps u % 2 = 1 := by omega
    simp [h']

/-! ## Sorting by a key over a bounded range -/

/-- The list `0, …, n - 1` sorted by a key with values below `B`, listing each key value in
turn. -/
def keyOrder (key : ℕ → ℕ) (n B : ℕ) : List ℕ :=
  (List.range B).flatMap fun t => (List.range n).filter fun u => key u = t

/-- **The bucket order is the merge sort**: listing the values of the key in turn gives the
stable merge sort of `0, …, n - 1` by the key. -/
theorem keyOrder_eq (key : ℕ → ℕ) (n B : ℕ) (hB : ∀ u < n, key u < B) :
    keyOrder key n B = (List.range n).mergeSort fun u v => decide (key u ≤ key v) := by
  let R : ℕ → ℕ → Prop := fun u v => key u < key v ∨ (key u = key v ∧ u ≤ v)
  have hperm : (keyOrder key n B).Perm (List.range n) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro u
      simp only [keyOrder, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨t, -, hu, -⟩; exact hu
      · intro hu; exact ⟨key u, hB u hu, hu, rfl⟩
    · rw [keyOrder, List.nodup_flatMap]
      refine ⟨fun t _ => (List.nodup_range).filter _, ?_⟩
      refine (List.nodup_range).pairwise_of_forall_ne ?_
      intro a _ b _ hab x hx hy
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      exact hab (hx.2.symm.trans hy.2)
    · exact List.nodup_range
  apply List.Perm.eq_of_pairwise (le := R)
  · intro a b _ _ h1 h2
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> omega
  · rw [keyOrder, List.pairwise_flatMap]
    refine ⟨fun t _ => ?_, ?_⟩
    · refine ((List.pairwise_lt_range (n := n)).filter _).imp_of_mem ?_
      intro u v hu hv huv
      simp only [List.mem_filter, decide_eq_true_eq] at hu hv
      exact Or.inr ⟨hu.2.trans hv.2.symm, huv.le⟩
    · refine (List.pairwise_lt_range (n := B)).imp ?_
      intro a b hab x hx y hy
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      exact Or.inl (by omega)
  · rw [← List.mergeSort_zipIdx, List.pairwise_map]
    have hs := List.pairwise_mergeSort
      (List.zipIdxLE_trans (le := fun u v => decide (key u ≤ key v))
        (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega))
      (List.zipIdxLE_total (le := fun u v => decide (key u ≤ key v))
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))
      ((List.range n).zipIdx)
    refine hs.imp_of_mem ?_
    rintro ⟨a, i⟩ ⟨b, j⟩ ha hb h
    rw [List.mem_mergeSort] at ha hb
    obtain ⟨-, ha⟩ := List.mem_zipIdx' ha
    obtain ⟨-, hb⟩ := List.mem_zipIdx' hb
    simp only [List.getElem_range] at ha hb
    subst ha hb
    simp only [List.zipIdxLE, decide_eq_true_eq] at h
    simp only [R]
    split_ifs at h with h1 h2 <;> simp at h <;> omega
  · exact hperm.trans (List.mergeSort_perm _ _).symm

/-- Flattening the singletons of the elements satisfying `P` filters by `P`. -/
theorem flatten_map_ite_singleton (P : ℕ → Prop) [DecidablePred P] (l : List ℕ) :
    (l.map fun j => if P j then [j] else []).flatten = l.filter fun j => P j := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : P x <;> simp [h, ih]

/-- The first components of a list indexed by position are `0, …, length - 1`. -/
theorem map_fst_mapIdx_pair {α : Type} (l : List α) :
    (l.mapIdx fun i x => (i, x)).map Prod.fst = List.range l.length := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp

/-- Counting positions whose entries satisfy `P` is counting the entries. -/
theorem filter_range_getD_length {α : Type} (l : List α) (d : α) (P : α → Bool) :
    ((List.range l.length).filter fun j => P (l.getD j d)).length = (l.filter P).length := by
  have hl : l = (List.range l.length).map fun j => l.getD j d := by
    apply List.ext_getElem (by simp)
    intro j h _
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  conv_rhs => rw [hl]
  rw [List.filter_map, List.length_map]
  rfl

/-! ## Indices of a list -/

/-- The indices `0, …, |l| - 1` of a list. -/
def indicesProgram {α : Type} (enc : BitEncoding α) : Program (List α) (List ℕ) (listBitEncoding enc) natsBits :=
  (mapFramedList (projectFirst natBitEncoding enc)).comp (enumerateFramedList enc)

/-- The indices program lists the positions `0, …, length - 1` of a list. -/
theorem indicesProgram_run {α : Type} (enc : BitEncoding α) (l : List α) :
    (indicesProgram enc).run l = List.range l.length := by
  simp only [indicesProgram, Program.comp_run, enumerateFramedList_run, mapFramedList_run]
  exact map_fst_mapIdx_pair l

/-! ## The key of a vertex and the consumption order -/

/-- The position of a leg is at most the number of steps. -/
theorem legPos_le (steps : List WalkStep) (u i : ℕ) : legPos steps u i ≤ steps.length := by
  unfold legPos; simpa using List.findIdx_le_length (p := fun j => decide (vertexAt steps j = u ∧
    isLegAt steps j = true ∧ legIndex steps j = i)) (xs := List.range steps.length)

/-- The up step of a vertex is at most the number of steps. -/
theorem upOf_le (steps : List WalkStep) (u : ℕ) : upOf steps u ≤ steps.length := by
  unfold upOf; simpa using List.findIdx_le_length (p := fun j => decide (vertexAt steps j = u ∧
    tagAt steps j = 1)) (xs := List.range steps.length)

/-- The down step into a vertex is at most the number of steps. -/
theorem downInto_le (steps : List WalkStep) (u : ℕ) : downInto steps u ≤ steps.length := by
  unfold downInto; simpa using List.findIdx_le_length (p := fun j => decide (tagAt steps j = 0 ∧
    childAt steps j = u)) (xs := List.range steps.length)

/-- Every vertex key is at most `2 * length + 1`. -/
theorem vertexKey_le (steps : List WalkStep) (u : ℕ) : vertexKey steps u ≤ 2 * steps.length + 1 := by
  have h1 := legPos_le steps u 1
  have h2 := upOf_le steps u
  have h3 := downInto_le steps u
  have h4 : fieldLegOf steps u ≤ steps.length := by
    unfold fieldLegOf; split_ifs
    · exact upOf_le _ _
    · exact legPos_le _ _ _
  unfold vertexKey
  split_ifs <;> omega

/-- `vertexKey`. -/
def vertexKeyProgram : Program (ℕ × WCtx) ℕ KI natBitEncoding := by
  let deg := degreeAtProgram.comp (kPos.fanout kCtx)
  let lc := legCountProgram.comp (kPos.fanout kCtx)
  let isZero := equal.comp (kPos.fanout (constant KI natBitEncoding 0))
  let notB := ofFiniteDomain boolBitEncoding boolBitEncoding (!·)
  let sel := fun (b : Program (ℕ × WCtx) Bool KI boolBitEncoding) (x y : Program (ℕ × WCtx) ℕ KI natBitEncoding) =>
    (selectByBool natBitEncoding).comp (b.fanout (x.fanout y))
  let dbl := fun (x : Program (ℕ × WCtx) ℕ KI natBitEncoding) => add.comp (x.fanout x)
  let lp1 := legPosProgram.comp ((kPos.fanout (constant KI natBitEncoding 1)).fanout kCtx)
  let up := upOfProgram.comp (kPos.fanout kCtx)
  let dn := downIntoProgram.comp (kPos.fanout kCtx)
  let twoLe := lessThan.comp ((constant KI natBitEncoding 1).fanout lc)
  let even := notB.comp (parity.comp deg)
  let leaf := andBoolProgram.comp ((notB.comp isZero).fanout (equal.comp (lc.fanout (constant KI natBitEncoding 0))))
  exact sel even (dbl (sel isZero (constant KI natBitEncoding 0) (sel twoLe lp1 up)))
    (sel leaf (successor.comp (dbl dn)) (dbl fieldLegOfProgram))

/-- The vertex key program computes the consumption key of a vertex. -/
theorem vertexKeyProgram_run (steps : List WalkStep) (u : ℕ) :
    vertexKeyProgram.run (u, wctxOf steps) = vertexKey steps u := by
  simp only [vertexKeyProgram, Program.comp_run, Program.fanout_run, kPos_run, kCtx_run, selectByBool_run,
    andBoolProgram_run, ofFiniteDomain_run, equal_run, constant_run, lessThan_run, add_run, successor_run,
    parity_run, degreeAtProgram_run, legCountProgram_run, legPosProgram_run, upOfProgram_run,
    downIntoProgram_run, fieldLegOfProgram_run]
  unfold vertexKey
  by_cases he : degreeAt steps u % 2 = 0
  · by_cases hz : u = 0
    · subst hz; simp [he]
    · by_cases hl : 2 ≤ legCount steps u
      · simp [he, hz, hl, show 1 < legCount steps u by omega]; omega
      · simp [he, hz, hl, show ¬ 1 < legCount steps u by omega]; omega
  · have ho : degreeAt steps u % 2 = 1 := by omega
    simp [ho]
    split_ifs <;> omega

/-- The vertices `0, …, vertexCountN - 1`: the root, then one vertex per down step. -/
def verticesProgram : Program WCtx (List ℕ) wctxBits natsBits :=
  (indicesProgram stepCodeBits).comp ((consFramedList stepCodeBits).comp
    ((constant wctxBits stepCodeBits (0, 0)).fanout
      ((filterFramedList (equal.comp ((projectFirst natBitEncoding natBitEncoding).fanout
        (constant stepCodeBits natBitEncoding 0)))).comp (projectFirst _ natsBits))))

/-- The vertices program lists all vertices of the walk. -/
theorem verticesProgram_run (steps : List WalkStep) :
    verticesProgram.run (wctxOf steps) = List.range (vertexCountN steps) := by
  simp only [verticesProgram, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run,
    filterFramedList_run, consFramedList_run, indicesProgram_run, List.length_cons]
  have e : vertexCountN steps = 1 + (steps.filter fun s => decide (s.1 = 0)).length := by
    unfold vertexCountN; rw [← filter_range_getD_length steps (0, 0)]; rfl
  rw [e, Nat.add_comm]
  congr 3

/-- The keys of the vertices. -/
def vertexKeysProgram : Program WCtx (List ℕ) wctxBits natsBits :=
  (retainedWordRow (vertexKeyProgram.comp ((projectSecond wctxBits natBitEncoding).fanout
    (projectFirst wctxBits natBitEncoding)))).comp ((Program.identity wctxBits).fanout verticesProgram)

/-- The vertex keys program lists the keys of all vertices. -/
theorem vertexKeysProgram_run (steps : List WalkStep) :
    vertexKeysProgram.run (wctxOf steps) = (List.range (vertexCountN steps)).map (vertexKey steps) := by
  simp only [vertexKeysProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
    verticesProgram_run, retainedWordRow_run, projectFirst_run, projectSecond_run, vertexKeyProgram_run]

/-- The bucket of one key value: the indices of the entries equal to it. -/
def bucketProgram : Program (List ℕ × ℕ) (List ℕ) (prodBitEncoding natsBits natBitEncoding) natsBits := by
  let cl : Program (ℕ × (ℕ × ℕ)) (List ℕ)
      (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)) natsBits :=
    (selectByBool natsBits).comp ((equal.comp (((projectSecond natBitEncoding natBitEncoding).comp
      (projectSecond _ _)).fanout (projectFirst _ _))).fanout
      (((singletonFramedList natBitEncoding).comp ((projectFirst natBitEncoding natBitEncoding).comp
        (projectSecond _ _))).fanout (constant _ natsBits [])))
  exact (flattenFramedList natBitEncoding).comp ((indexedRetainedWordRow cl).comp
    ((projectSecond natsBits natBitEncoding).fanout (projectFirst natsBits natBitEncoding)))

/-- The bucket program lists the indices whose key is `t`. -/
theorem bucketProgram_run (key : ℕ → ℕ) (n t : ℕ) :
    bucketProgram.run ((List.range n).map key, t) = (List.range n).filter fun u => key u = t := by
  simp only [bucketProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    indexedRetainedWordRow_run, flattenFramedList_run, selectByBool_run, equal_run, singletonFramedList_run,
    constant_run]
  rw [mapIdx_eq_map_range _ _ 0, List.length_map, List.length_range]
  rw [← flatten_map_ite_singleton]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  simp [List.getD_eq_getElem?_getD, hj']

/-- **The consumption order** of the vertices. -/
def consumptionOrderProgram : Program WCtx (List ℕ) wctxBits natsBits := by
  let steps := projectFirst (listBitEncoding stepCodeBits) natsBits
  let ts := (indicesProgram stepCodeBits).comp ((appendFramedList stepCodeBits).comp
    (steps.fanout ((appendFramedList stepCodeBits).comp
      (steps.fanout (constant wctxBits (listBitEncoding stepCodeBits) [(0, 0), (0, 0)])))))
  exact (flattenFramedList natBitEncoding).comp ((retainedWordRow bucketProgram).comp
    (vertexKeysProgram.fanout ts))

/-- The consumption order program computes the consumption order. -/
theorem consumptionOrderProgram_run (steps : List WalkStep) :
    consumptionOrderProgram.run (wctxOf steps) = consumptionOrder steps := by
  simp only [consumptionOrderProgram, Program.comp_run, Program.fanout_run, projectFirst_run, constant_run,
    appendFramedList_run, indicesProgram_run, vertexKeysProgram_run, retainedWordRow_run,
    flattenFramedList_run, bucketProgram_run]
  rw [consumptionOrder, ← keyOrder_eq (B := 2 * steps.length + 2)]
  · rw [keyOrder, List.flatMap, show (wctxOf steps).1 = steps from rfl]
    congr 2
    simp only [List.length_append, List.length_cons, List.length_nil]
    congr 1
    omega
  · intro u _
    have := vertexKey_le steps u
    omega

/-- `consumedLines`. -/
def consumedLinesProgram : Program WCtx (List (LineLetter N)) wctxBits (listBitEncoding (lineBits N)) :=
  (retainedWordRow ((vertexLineProgram hN).comp ((projectSecond wctxBits natBitEncoding).fanout
    (projectFirst wctxBits natBitEncoding)))).comp ((Program.identity wctxBits).fanout consumptionOrderProgram)

/-- The consumed lines program computes the lines consumed by the weights. -/
theorem consumedLinesProgram_run (steps : List WalkStep) :
    (consumedLinesProgram hN).run (wctxOf steps) = consumedLines hN steps := by
  simp only [consumedLinesProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
    consumptionOrderProgram_run, retainedWordRow_run, projectFirst_run, projectSecond_run,
    vertexLineProgram_run]
  rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord
