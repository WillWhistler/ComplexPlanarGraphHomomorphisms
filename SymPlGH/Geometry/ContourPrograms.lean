module

public import SymPlGH.Geometry.ContourTables
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Encoding.List
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram
public import SymPlGH.Source.Numeric.NumericOrbitTourProgram
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Geometry.ContourNoncrossing

/-!
# The contour program

See Section 17. A program of the structured interface computing
`contourCodeOfTables`, assembled from costed programs:

* the two tables read as maps on darts (`normRotProgram`, `normPairProgram`);
* the label scan for a spanning forest as a capped fold (`forestScanProgram`), whose states
  have lists of length the number of darts with entries at most that number;
* the contour table (`contourTableProgram`);
* for each root (`numericVertexRepresentatives` of the contour table) its walk
  (`numericOrbitTourProgram`), the length of the walk, and the cap orders of its off-tree and
  its tree darts by a stack scan run as a capped fold (`contourCapsProgram`).

On the tables of a well-formed planar map the program computes `contourCodeOfTables`
(`contourTablesProgram_run`), whose code is correct (`contourCorrect_ofTables`); hence
`mapContourProgram`, `nonempty_mapContourProgram` and `contourProgram`.
-/

@[expose] public section

namespace SymPlGH.Geometry

open SymPlGH.Complexity.Structured
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian

abbrev N_contourPrograms := natBitEncoding
abbrev B_contourPrograms := boolBitEncoding
abbrev LN_contourPrograms := listBitEncoding natBitEncoding
abbrev LB_contourPrograms := listBitEncoding boolBitEncoding
abbrev ContourPrograms.Tables := prodBitEncoding LN_contourPrograms LN_contourPrograms
open ContourPrograms

/-- The rotation row read as a map on darts. -/
noncomputable def normRotProgram : Program (List ℕ × List ℕ) (List ℕ) Tables LN_contourPrograms := by
  let n : Program _ ℕ Tables N_contourPrograms := (lengthFramedList N_contourPrograms).comp (projectFirst LN_contourPrograms LN_contourPrograms)
  let rows : Program _ (List (ℕ × ℕ)) Tables (listBitEncoding (prodBitEncoding N_contourPrograms N_contourPrograms)) :=
    (enumerateFramedList N_contourPrograms).comp (projectFirst LN_contourPrograms LN_contourPrograms)
  let client : Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding N_contourPrograms (prodBitEncoding N_contourPrograms N_contourPrograms)) N_contourPrograms := by
    let bound := projectFirst N_contourPrograms (prodBitEncoding N_contourPrograms N_contourPrograms)
    let entry := projectSecond N_contourPrograms (prodBitEncoding N_contourPrograms N_contourPrograms)
    let index := (projectFirst N_contourPrograms N_contourPrograms).comp entry
    let value := (projectSecond N_contourPrograms N_contourPrograms).comp entry
    exact (selectByBool N_contourPrograms).comp ((lessThan.comp (value.fanout bound)).fanout (value.fanout index))
  exact (retainedWordRow client).comp (n.fanout rows)

/-- `normRotProgram` computes `normRow`. -/
theorem normRotProgram_run (t : List ℕ × List ℕ) :
    normRotProgram.run t = normRow t.1.length t.1 := by
  simp only [normRotProgram, Program.comp_run, Program.fanout_run, retainedWordRow_run,
    enumerateFramedList_run, lengthFramedList_run, projectFirst_run, projectSecond_run,
    selectByBool_run, lessThan_run]
  apply List.ext_getElem (by simp [normRow])
  intro i h1 h2
  have hi : i < t.1.length := by simpa using h1
  simp [normRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- The pairing row read as a map on the darts of the rotation row. -/
noncomputable def normPairProgram : Program (List ℕ × List ℕ) (List ℕ) Tables LN_contourPrograms := by
  let ctx : Program _ (ℕ × List ℕ) Tables (prodBitEncoding N_contourPrograms LN_contourPrograms) :=
    ((lengthFramedList N_contourPrograms).comp (projectFirst LN_contourPrograms LN_contourPrograms)).fanout (projectSecond LN_contourPrograms LN_contourPrograms)
  let rows : Program _ (List (ℕ × ℕ)) Tables (listBitEncoding (prodBitEncoding N_contourPrograms N_contourPrograms)) :=
    (enumerateFramedList N_contourPrograms).comp (projectFirst LN_contourPrograms LN_contourPrograms)
  let client : Program ((ℕ × List ℕ) × (ℕ × ℕ)) ℕ
      (prodBitEncoding (prodBitEncoding N_contourPrograms LN_contourPrograms) (prodBitEncoding N_contourPrograms N_contourPrograms)) N_contourPrograms := by
    let c := projectFirst (prodBitEncoding N_contourPrograms LN_contourPrograms) (prodBitEncoding N_contourPrograms N_contourPrograms)
    let entry := projectSecond (prodBitEncoding N_contourPrograms LN_contourPrograms) (prodBitEncoding N_contourPrograms N_contourPrograms)
    let bound := (projectFirst N_contourPrograms LN_contourPrograms).comp c
    let row := (projectSecond N_contourPrograms LN_contourPrograms).comp c
    let index := (projectFirst N_contourPrograms N_contourPrograms).comp entry
    let value := (selectFramedListGetD N_contourPrograms 0).comp (index.fanout row)
    exact (selectByBool N_contourPrograms).comp ((lessThan.comp (value.fanout bound)).fanout (value.fanout index))
  exact (retainedWordRow client).comp (ctx.fanout rows)

/-- `normPairProgram` computes `normRow`. -/
theorem normPairProgram_run (t : List ℕ × List ℕ) :
    normPairProgram.run t = normRow t.1.length t.2 := by
  simp only [normPairProgram, Program.comp_run, Program.fanout_run, retainedWordRow_run,
    enumerateFramedList_run, lengthFramedList_run, projectFirst_run, projectSecond_run,
    selectByBool_run, lessThan_run, selectFramedListGetD_run]
  apply List.ext_getElem (by simp [normRow])
  intro i h1 h2
  simp [normRow, List.getD_eq_getElem?_getD]

abbrev ContourPrograms.ScanState := prodBitEncoding LB_contourPrograms LN_contourPrograms
abbrev Edge_contourPrograms := prodBitEncoding N_contourPrograms N_contourPrograms

/-- One step of the label scan. -/
noncomputable def forestStepProgram :
    Program ((List Bool × List ℕ) × (ℕ × ℕ)) (List Bool × List ℕ)
      (prodBitEncoding ScanState Edge_contourPrograms) ScanState := by
  let st := projectFirst ScanState Edge_contourPrograms
  let e := projectSecond ScanState Edge_contourPrograms
  let flags := (projectFirst LB_contourPrograms LN_contourPrograms).comp st
  let labs := (projectSecond LB_contourPrograms LN_contourPrograms).comp st
  let d := (projectFirst N_contourPrograms N_contourPrograms).comp e
  let p := (projectSecond N_contourPrograms N_contourPrograms).comp e
  let ld := (selectFramedListGetD N_contourPrograms 0).comp (d.fanout labs)
  let lp := (selectFramedListGetD N_contourPrograms 0).comp (p.fanout labs)
  let same := equal.comp (ld.fanout lp)
  let f1 := (setFramedList B_contourPrograms).comp ((d.fanout (constant _ B_contourPrograms true)).fanout flags)
  let f2 := (setFramedList B_contourPrograms).comp ((p.fanout (constant _ B_contourPrograms true)).fanout f1)
  let relabel : Program ((ℕ × ℕ) × ℕ) ℕ (prodBitEncoding (prodBitEncoding N_contourPrograms N_contourPrograms) N_contourPrograms) N_contourPrograms := by
    let pair := projectFirst (prodBitEncoding N_contourPrograms N_contourPrograms) N_contourPrograms
    let v := projectSecond (prodBitEncoding N_contourPrograms N_contourPrograms) N_contourPrograms
    let old := (projectFirst N_contourPrograms N_contourPrograms).comp pair
    let new := (projectSecond N_contourPrograms N_contourPrograms).comp pair
    exact (selectByBool N_contourPrograms).comp ((equal.comp (v.fanout old)).fanout (new.fanout v))
  let labs' := (retainedWordRow relabel).comp ((lp.fanout ld).fanout labs)
  exact (selectByBool ScanState).comp (same.fanout (st.fanout (f2.fanout labs')))

/-- `forestStepProgram` computes `forestStepL`. -/
theorem forestStepProgram_run (s : List Bool × List ℕ) (e : ℕ × ℕ) :
    forestStepProgram.run (s, e) = forestStepL s e := by
  simp only [forestStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, selectFramedListGetD_run, equal_run, setFramedList_run, constant_run,
    retainedWordRow_run, selectByBool_run, forestStepL, List.getD_eq_getElem?_getD]
  by_cases h : s.2[e.1]?.getD 0 = s.2[e.2]?.getD 0 <;> simp [h]

/-- Scan states with flag and label lists of length `n` and labels at most `n`. -/
def ScanBounded (n : ℕ) (s : List Bool × List ℕ) : Prop :=
  s.1.length = n ∧ s.2.length = n ∧ ∀ v ∈ s.2, v ≤ n

/-- A forest step keeps the scan bounded. -/
theorem forestStepL_bounded {n : ℕ} {s : List Bool × List ℕ} (hs : ScanBounded n s)
    (e : ℕ × ℕ) : ScanBounded n (forestStepL s e) := by
  have hget : ∀ i, s.2.getD i 0 ≤ n := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases h : s.2[i]? with
    | none => simp
    | some v => simpa using hs.2.2 v (List.mem_of_getElem? h)
  unfold forestStepL
  split_ifs
  · exact hs
  · refine ⟨by simp [hs.1], by simp [hs.2.1], fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    split_ifs
    · exact hget _
    · exact hs.2.2 w hw

/-- Folding forest steps keeps the scan bounded. -/
theorem foldl_forestStepL_bounded {n : ℕ} :
    ∀ (es : List (ℕ × ℕ)) (s : List Bool × List ℕ), ScanBounded n s →
      ScanBounded n (es.foldl forestStepL s)
  | [], _, hs => hs
  | e :: es, _, hs => foldl_forestStepL_bounded es _ (forestStepL_bounded hs e)

/-- A scan state bounded by `n ≤ bound` has size at most `16 * (bound + 1) ^ 2`. -/
theorem scanState_size_le {n bound : ℕ} {s : List Bool × List ℕ} (hs : ScanBounded n s)
    (hn : n ≤ bound) : ScanState.size s ≤ 16 * (bound + 1) ^ 2 := by
  have h1 : LB_contourPrograms.size s.1 ≤ 2 * (s.1.length * (1 + 1) + 1) :=
    listBitEncoding_size_le B_contourPrograms s.1 1 (fun v _ => by simp)
  have h2 : LN_contourPrograms.size s.2 ≤ 2 * (s.2.length * (n + 1) + 1) :=
    listBitEncoding_size_le N_contourPrograms s.2 n (fun v hv => by
      rw [natBitEncoding_size_eq_natSize]
      exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (hs.2.2 v hv))
  rw [hs.1] at h1
  rw [hs.2.1] at h2
  have hs' : ScanState.size s = 2 * LB_contourPrograms.size s.1 + 1 + LN_contourPrograms.size s.2 := prodBitEncoding_size LB_contourPrograms LN_contourPrograms s
  rw [hs']
  nlinarith

/-- **The label scan** on the two tables read as maps. -/
noncomputable def forestScanProgram : Program (List ℕ × List ℕ) (List Bool × List ℕ) Tables
    ScanState := by
  let cap := physicalMonomialBudget Tables 16 2
  let rot := projectFirst LN_contourPrograms LN_contourPrograms
  let initial : Program _ _ Tables ScanState :=
    ((mapFramedList (constant N_contourPrograms B_contourPrograms false)).comp rot).fanout (numericVertexAllIdentifiers.comp rot)
  let entries := (enumerateFramedList N_contourPrograms).comp (projectSecond LN_contourPrograms LN_contourPrograms)
  let folded := (cappedThreadFold ScanState Edge_contourPrograms forestStepProgram ([], [])).comp
    ((cap.fanout initial).fanout entries)
  exact (projectSecond unaryNatBitEncoding ScanState).comp folded

set_option backward.isDefEq.respectTransparency false in
/-- The forest scan program computes the forest scan. -/
theorem forestScanProgram_run (M : SymPlGH.Source.MapCode) :
    forestScanProgram.run (numericSuccessorTable M.rotation, numericSuccessorTable M.pairing) =
      forestScanL (numericSuccessorTable M.rotation) (numericSuccessorTable M.pairing) := by
  let rotN := numericSuccessorTable M.rotation
  let pairN := numericSuccessorTable M.pairing
  let bound := Tables.size (rotN, pairN)
  let init : List Bool × List ℕ := (rotN.map fun _ => false, numericVertexAllIdentifiers.run rotN)
  have hinit : ScanBounded M.dartCount init := by
    refine ⟨by simp [init, rotN, numericSuccessorTable], ?_, ?_⟩
    · simp [init, rotN, numericVertexAllIdentifiers_mapCode]
    · intro v hv
      simp only [init, rotN, numericVertexAllIdentifiers_mapCode, List.mem_ofFn] at hv
      obtain ⟨x, rfl⟩ := hv
      exact (permutationOrbitId M.rotation x).isLt.le
  have hn : M.dartCount ≤ bound := by
    have h0 : rotN.length = M.dartCount := by simp [rotN, numericSuccessorTable]
    have h1 : M.dartCount ≤ LN_contourPrograms.size rotN := h0 ▸ length_le_listBitEncodingSize N_contourPrograms rotN
    have h2 : bound = 2 * LN_contourPrograms.size rotN + 1 + LN_contourPrograms.size pairN := prodBitEncoding_size LN_contourPrograms LN_contourPrograms _
    omega
  have unwrap (consumed : List (ℕ × ℕ)) :
      SymPlGH.Complexity.TM2ThreadedListFold.stateAfter forestStepProgram.run init consumed =
        consumed.foldl forestStepL init := by
    unfold SymPlGH.Complexity.TM2ThreadedListFold.stateAfter
    congr 1
    funext st e
    exact forestStepProgram_run st e
  have fit (consumed remaining : List (ℕ × ℕ))
      (_ : pairN.mapIdx (fun d p => (d, p)) = consumed ++ remaining) :
      ScanState.size (SymPlGH.Complexity.TM2ThreadedListFold.stateAfter forestStepProgram.run
        init consumed) ≤ 16 * (bound + 1) ^ 2 := by
    rw [unwrap]
    exact scanState_size_le (foldl_forestStepL_bounded consumed init hinit) hn
  simp only [forestScanProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, physicalMonomialBudget_run, mapFramedList_run,
    enumerateFramedList_run]
  refine (congrArg Prod.snd
    (cappedThreadFold_run_of_prefixBound ScanState Edge_contourPrograms forestStepProgram ([], []) init _ _
      fit)).trans ?_
  change SymPlGH.Complexity.TM2ThreadedListFold.foldWords forestStepProgram.run
    (init, pairN.mapIdx fun d p => (d, p)) = _
  rw [SymPlGH.Complexity.TM2ThreadedListFold.foldWords_eq_stateAfter, unwrap]
  rfl

/-! ### The contour table -/

/-- Lookup in a list with a default value. -/
noncomputable def listGetDProgram :
    Program ((ℕ × ℕ) × List ℕ) ℕ (prodBitEncoding (prodBitEncoding N_contourPrograms N_contourPrograms) LN_contourPrograms) N_contourPrograms := by
  let q := projectFirst (prodBitEncoding N_contourPrograms N_contourPrograms) LN_contourPrograms
  let l := projectSecond (prodBitEncoding N_contourPrograms N_contourPrograms) LN_contourPrograms
  let i := (projectFirst N_contourPrograms N_contourPrograms).comp q
  let dflt := (projectSecond N_contourPrograms N_contourPrograms).comp q
  let inRange := lessThan.comp (i.fanout ((lengthFramedList N_contourPrograms).comp l))
  let value := (selectFramedListGetD N_contourPrograms 0).comp (i.fanout l)
  exact (selectByBool N_contourPrograms).comp (inRange.fanout (value.fanout dflt))

/-- The read program reads a list entry with a default. -/
theorem listGetDProgram_run (i dflt : ℕ) (l : List ℕ) :
    listGetDProgram.run ((i, dflt), l) = l.getD i dflt := by
  simp only [listGetDProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, lessThan_run, lengthFramedList_run, selectFramedListGetD_run,
    selectByBool_run, List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · simp [h]
  · simp [h]

abbrev ContourPrograms.FT := prodBitEncoding LB_contourPrograms Tables

/-- The contour table of flags and the two tables read as maps. -/
noncomputable def contourTableProgram :
    Program (List Bool × (List ℕ × List ℕ)) (List ℕ) FT LN_contourPrograms := by
  let rows := (enumerateFramedList N_contourPrograms).comp ((projectFirst LN_contourPrograms LN_contourPrograms).comp (projectSecond LB_contourPrograms Tables))
  let client : Program ((List Bool × (List ℕ × List ℕ)) × (ℕ × ℕ)) ℕ
      (prodBitEncoding FT (prodBitEncoding N_contourPrograms N_contourPrograms)) N_contourPrograms := by
    let ctx := projectFirst FT (prodBitEncoding N_contourPrograms N_contourPrograms)
    let entry := projectSecond FT (prodBitEncoding N_contourPrograms N_contourPrograms)
    let flags := (projectFirst LB_contourPrograms Tables).comp ctx
    let rot := (projectFirst LN_contourPrograms LN_contourPrograms).comp ((projectSecond LB_contourPrograms Tables).comp ctx)
    let pair := (projectSecond LN_contourPrograms LN_contourPrograms).comp ((projectSecond LB_contourPrograms Tables).comp ctx)
    let d := (projectFirst N_contourPrograms N_contourPrograms).comp entry
    let rd := (projectSecond N_contourPrograms N_contourPrograms).comp entry
    let fl := (selectFramedListGetD B_contourPrograms false).comp (d.fanout flags)
    let p := listGetDProgram.comp ((d.fanout d).fanout pair)
    let rp := listGetDProgram.comp ((p.fanout d).fanout rot)
    exact (selectByBool N_contourPrograms).comp (fl.fanout (rp.fanout rd))
  exact (retainedWordRow client).comp ((Program.identity FT).fanout rows)

/-- `contourTableProgram` computes `contourTableL`. -/
theorem contourTableProgram_run (flags : List Bool) (rotN pairN : List ℕ) :
    contourTableProgram.run (flags, (rotN, pairN)) = contourTableL flags rotN pairN := by
  simp only [contourTableProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
    retainedWordRow_run, enumerateFramedList_run, projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, listGetDProgram_run, selectByBool_run]
  apply List.ext_getElem (by simp [contourTableL])
  intro i h1 h2
  have hi : i < rotN.length := by simpa using h1
  simp [contourTableL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ### Cap orders by a stack -/

/-- One step of the stack scan; the state carries the pairing table, the stack and the caps
written so far in reverse. -/
def capStackStepL (s : List ℕ × (List ℕ × List ℕ)) (x : ℕ) : List ℕ × (List ℕ × List ℕ) :=
  if s.2.1.length = 0 then (s.1, (x :: s.2.1, s.2.2))
  else if x = s.1.getD (s.2.1.getD 0 0) (s.2.1.getD 0 0) then
    (s.1, (s.2.1.drop 1, s.2.1.getD 0 0 :: s.2.2))
  else (s.1, (x :: s.2.1, s.2.2))

/-- Folding cap stack steps computes the cap scan. -/
theorem foldl_capStackStepL (pairs : List ℕ) : ∀ (w st acc : List ℕ),
    w.foldl capStackStepL (pairs, (st, acc)) =
      (pairs, ((capScanN pairs st w).1, (capScanN pairs st w).2.reverse ++ acc))
  | [], st, acc => by cases st <;> simp [capScanN]
  | x :: w, [], acc => by
      have h : capStackStepL (pairs, ([], acc)) x = (pairs, ([x], acc)) := by simp [capStackStepL]
      rw [List.foldl_cons, h, foldl_capStackStepL pairs w [x] acc]
      simp [capScanN]
  | x :: w, t :: st, acc => by
      by_cases hx : x = pairs[t]?.getD t
      · have h : capStackStepL (pairs, (t :: st, acc)) x = (pairs, (st, t :: acc)) := by
          simp [capStackStepL, hx]
        rw [List.foldl_cons, h, foldl_capStackStepL pairs w st (t :: acc)]
        simp [capScanN, hx]
      · have h : capStackStepL (pairs, (t :: st, acc)) x = (pairs, (x :: t :: st, acc)) := by
          simp [capStackStepL, hx]
        rw [List.foldl_cons, h, foldl_capStackStepL pairs w (x :: t :: st) acc]
        simp [capScanN, hx]

/-- The stack and the caps of the scan come from the scanned word, and the scan does not
lengthen. -/
theorem capScanN_bound (pairs : List ℕ) : ∀ (st w : List ℕ),
    (∀ y ∈ (capScanN pairs st w).1 ++ (capScanN pairs st w).2, y ∈ st ∨ y ∈ w) ∧
      (capScanN pairs st w).1.length + (capScanN pairs st w).2.length ≤ st.length + w.length
  | st, [] => by cases st <;> simp [capScanN]
  | [], x :: w => by
      obtain ⟨h1, h2⟩ := capScanN_bound pairs [x] w
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [capScanN] at hy
        rcases h1 y hy with h | h
        · simp at h; simp [h]
        · simp [h]
      · simp only [capScanN]; simp at h2 ⊢; omega
  | t :: st, x :: w => by
      by_cases hx : x = pairs.getD t t
      · obtain ⟨h1, h2⟩ := capScanN_bound pairs st w
        refine ⟨fun y hy => ?_, ?_⟩
        · simp only [capScanN, hx, ↓reduceIte, List.mem_append, List.mem_cons] at hy
          rcases hy with hy | hy | hy
          · rcases h1 y (List.mem_append_left _ hy) with h | h <;> simp [h]
          · simp [hy]
          · rcases h1 y (List.mem_append_right _ hy) with h | h <;> simp [h]
        · simp only [capScanN, hx, ↓reduceIte, List.length_cons]; omega
      · obtain ⟨h1, h2⟩ := capScanN_bound pairs (x :: t :: st) w
        refine ⟨fun y hy => ?_, ?_⟩
        · simp only [capScanN, hx, ↓reduceIte] at hy
          rcases h1 y hy with h | h
          · simp at h; rcases h with h | h | h <;> simp [h]
          · simp [h]
        · simp only [capScanN, hx, ↓reduceIte]; simp at h2 ⊢; omega

abbrev CapSt := prodBitEncoding LN_contourPrograms (prodBitEncoding LN_contourPrograms LN_contourPrograms)

/-- One step of the stack scan. -/
noncomputable def capStackStepProgram :
    Program ((List ℕ × (List ℕ × List ℕ)) × ℕ) (List ℕ × (List ℕ × List ℕ))
      (prodBitEncoding CapSt N_contourPrograms) CapSt := by
  let s := projectFirst CapSt N_contourPrograms
  let x := projectSecond CapSt N_contourPrograms
  let pairs := (projectFirst LN_contourPrograms (prodBitEncoding LN_contourPrograms LN_contourPrograms)).comp s
  let rest := (projectSecond LN_contourPrograms (prodBitEncoding LN_contourPrograms LN_contourPrograms)).comp s
  let st := (projectFirst LN_contourPrograms LN_contourPrograms).comp rest
  let acc := (projectSecond LN_contourPrograms LN_contourPrograms).comp rest
  let empty := equal.comp (((lengthFramedList N_contourPrograms).comp st).fanout (constant _ N_contourPrograms 0))
  let t := (selectFramedListGetD N_contourPrograms 0).comp ((constant _ N_contourPrograms 0).fanout st)
  let mate := listGetDProgram.comp ((t.fanout t).fanout pairs)
  let isMate := equal.comp (x.fanout mate)
  let push := pairs.fanout (((consFramedList N_contourPrograms).comp (x.fanout st)).fanout acc)
  let pop := pairs.fanout (((dropFirstFramedList N_contourPrograms).comp st).fanout
    ((consFramedList N_contourPrograms).comp (t.fanout acc)))
  let inner := (selectByBool CapSt).comp (isMate.fanout (pop.fanout push))
  exact (selectByBool CapSt).comp (empty.fanout (push.fanout inner))

/-- `capStackStepProgram` computes `capStackStepL`. -/
theorem capStackStepProgram_run (s : List ℕ × (List ℕ × List ℕ)) (x : ℕ) :
    capStackStepProgram.run (s, x) = capStackStepL s x := by
  simp only [capStackStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, lengthFramedList_run, constant_run, selectFramedListGetD_run,
    listGetDProgram_run, consFramedList_run, dropFirstFramedList_run, selectByBool_run, capStackStepL,
    List.getD_eq_getElem?_getD]
  by_cases h1 : s.2.1.length = 0 <;> simp [h1]

/-! ### The code of the contour walks -/

abbrev CIn := prodBitEncoding FT N_contourPrograms
abbrev Entry_contourPrograms := prodBitEncoding N_contourPrograms (prodBitEncoding N_contourPrograms (prodBitEncoding LN_contourPrograms LN_contourPrograms))

/-- The cap state size is quadratically bounded. -/
theorem capState_size_le {n bound : ℕ} (pairs st acc : List ℕ) (hp : LN_contourPrograms.size pairs ≤ bound)
    (hn : n ≤ bound) (hst : st.length ≤ n) (hacc : acc.length ≤ n) (hst' : ∀ y ∈ st, y ≤ n)
    (hacc' : ∀ y ∈ acc, y ≤ n) :
    CapSt.size (pairs, (st, acc)) ≤ 16 * (bound + 1) ^ 2 := by
  have hb : ∀ l : List ℕ, l.length ≤ n → (∀ y ∈ l, y ≤ n) → LN_contourPrograms.size l ≤ 2 * (n * (n + 1) + 1) :=
    fun l hl hy => (listBitEncoding_size_le N_contourPrograms l n (fun v hv => by
      rw [natBitEncoding_size_eq_natSize]
      exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (hy v hv))).trans
        (by have := Nat.mul_le_mul_right (n + 1) hl; omega)
  have h1 := hb st hst hst'
  have h2 := hb acc hacc hacc'
  have e1 : CapSt.size (pairs, (st, acc)) =
      2 * LN_contourPrograms.size pairs + 1 + (2 * LN_contourPrograms.size st + 1 + LN_contourPrograms.size acc) := by
    rw [prodBitEncoding_size, prodBitEncoding_size]
  rw [e1]
  nlinarith

/-- The caps of the darts of the walk from a root whose flag is `b`. -/
noncomputable def contourCapsProgram (b : Bool) :
    Program ((List Bool × (List ℕ × List ℕ)) × ℕ) (List ℕ) CIn LN_contourPrograms := by
  let ctx := projectFirst FT N_contourPrograms
  let r := projectSecond FT N_contourPrograms
  let pairs := (projectSecond LN_contourPrograms LN_contourPrograms).comp ((projectSecond LB_contourPrograms Tables).comp ctx)
  let table := (projectFirst LN_contourPrograms LN_contourPrograms).comp ((projectSecond LB_contourPrograms Tables).comp ctx)
  let tour := numericOrbitTourProgram.comp (table.fanout r)
  let pred : Program (((List Bool × (List ℕ × List ℕ)) × ℕ) × ℕ) Bool
      (prodBitEncoding CIn N_contourPrograms) B_contourPrograms := by
    let fl := (projectFirst LB_contourPrograms Tables).comp ((projectFirst FT N_contourPrograms).comp (projectFirst CIn N_contourPrograms))
    let x := projectSecond CIn N_contourPrograms
    let g := (selectFramedListGetD B_contourPrograms false).comp (x.fanout fl)
    exact (selectByBool B_contourPrograms).comp (g.fanout ((constant _ B_contourPrograms b).fanout (constant _ B_contourPrograms (!b))))
  let word := retainedFramedFilter CIn N_contourPrograms tour pred
  let cap := physicalMonomialBudget CIn 16 2
  let initial := pairs.fanout ((constant _ LN_contourPrograms []).fanout (constant _ LN_contourPrograms []))
  let folded := (cappedThreadFold CapSt N_contourPrograms capStackStepProgram ([], ([], []))).comp
    ((cap.fanout initial).fanout word)
  exact (reverseFramedList N_contourPrograms).comp ((projectSecond LN_contourPrograms LN_contourPrograms).comp
    ((projectSecond LN_contourPrograms (prodBitEncoding LN_contourPrograms LN_contourPrograms)).comp
      ((projectSecond unaryNatBitEncoding CapSt).comp folded)))

/-- Filtering by flag selection with bit `b` keeps the entries whose flag equals `b`. -/
theorem filter_flagSelect_eq (flags : List Bool) (b : Bool) (w : List ℕ) :
    w.filter (fun x => if flags[x]?.getD false = true then b else !b) =
      w.filter (fun x => flags.getD x false == b) := by
  congr 1
  funext x
  rw [List.getD_eq_getElem?_getD]
  cases flags[x]?.getD false <;> cases b <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The contour caps program computes the cap scan of the orbit tour. -/
theorem contourCapsProgram_run (b : Bool) (flags : List Bool) (table pairs : List ℕ) (r : ℕ)
    (htour : ∀ x ∈ numericOrbitTour table r, x < pairs.length)
    (hlen : (numericOrbitTour table r).length ≤ pairs.length) :
    (contourCapsProgram b).run ((flags, (table, pairs)), r) =
      (capScanN pairs [] ((numericOrbitTour table r).filter
        fun x => flags.getD x false == b)).2 := by
  let n := pairs.length
  let bound := CIn.size ((flags, (table, pairs)), r)
  let w := (numericOrbitTour table r).filter fun x => flags.getD x false == b
  have hp : LN_contourPrograms.size pairs ≤ bound := by
    have e1 : bound = 2 * FT.size (flags, (table, pairs)) + 1 + N_contourPrograms.size r :=
      prodBitEncoding_size FT N_contourPrograms _
    have e2 : FT.size (flags, (table, pairs)) = 2 * LB_contourPrograms.size flags + 1 + Tables.size (table, pairs) :=
      prodBitEncoding_size LB_contourPrograms Tables _
    have e3 : Tables.size (table, pairs) = 2 * LN_contourPrograms.size table + 1 + LN_contourPrograms.size pairs :=
      prodBitEncoding_size LN_contourPrograms LN_contourPrograms _
    omega
  have hn : n ≤ bound := (length_le_listBitEncodingSize N_contourPrograms pairs).trans hp
  have hw : w.Sublist (numericOrbitTour table r) := List.filter_sublist
  have fit (consumed remaining : List ℕ) (hc : w = consumed ++ remaining) :
      CapSt.size (SymPlGH.Complexity.TM2ThreadedListFold.stateAfter capStackStepProgram.run
        (pairs, ([], [])) consumed) ≤ 16 * (bound + 1) ^ 2 := by
    have unwrap : SymPlGH.Complexity.TM2ThreadedListFold.stateAfter capStackStepProgram.run
        (pairs, ([], [])) consumed = consumed.foldl capStackStepL (pairs, ([], [])) := by
      unfold SymPlGH.Complexity.TM2ThreadedListFold.stateAfter
      congr 1
      funext st e
      exact capStackStepProgram_run st e
    rw [unwrap, foldl_capStackStepL]
    have hsub : consumed.Sublist (numericOrbitTour table r) :=
      (List.sublist_append_left consumed remaining).trans (hc ▸ hw)
    obtain ⟨hmem, hlen'⟩ := capScanN_bound pairs [] consumed
    have hcl : consumed.length ≤ n := hsub.length_le.trans hlen
    have hel : ∀ y ∈ (capScanN pairs [] consumed).1 ++ (capScanN pairs [] consumed).2, y ≤ n :=
      fun y hy => by
        rcases hmem y hy with h | h
        · simp at h
        · exact (htour y (hsub.subset h)).le
    simp only [List.length_nil, Nat.zero_add] at hlen'
    exact capState_size_le pairs _ _ hp hn (by omega) (by simp; omega)
      (fun y hy => hel y (List.mem_append_left _ hy))
      (fun y hy => hel y (List.mem_append_right _ (by simpa using hy)))
  simp only [contourCapsProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, physicalMonomialBudget_run, retainedFramedFilter_run,
    numericOrbitTourProgram_run, selectFramedListGetD_run, constant_run, selectByBool_run,
    reverseFramedList_run]
  rw [filter_flagSelect_eq]
  refine (congrArg (fun z => z.2.2.2.reverse)
    (cappedThreadFold_run_of_prefixBound CapSt N_contourPrograms capStackStepProgram ([], ([], [])) (pairs, ([], []))
      _ w fit)).trans ?_
  change (SymPlGH.Complexity.TM2ThreadedListFold.foldWords capStackStepProgram.run
    ((pairs, ([], [])), w)).2.2.reverse = _
  rw [SymPlGH.Complexity.TM2ThreadedListFold.foldWords_eq_stateAfter]
  unfold SymPlGH.Complexity.TM2ThreadedListFold.stateAfter
  have : (fun s e => capStackStepProgram.run (s, e)) = capStackStepL := by
    funext s e; exact capStackStepProgram_run s e
  rw [this, foldl_capStackStepL]
  simp [w, List.getD_eq_getElem?_getD]

/-- The entry of the code for one root: the root, the length of its walk and the caps of its
off-tree and tree darts. -/
noncomputable def contourRootEntryProgram :
    Program ((List Bool × (List ℕ × List ℕ)) × ℕ) (ℕ × ℕ × List ℕ × List ℕ) CIn Entry_contourPrograms := by
  let ctx := projectFirst FT N_contourPrograms
  let r := projectSecond FT N_contourPrograms
  let table := (projectFirst LN_contourPrograms LN_contourPrograms).comp ((projectSecond LB_contourPrograms Tables).comp ctx)
  let len := (lengthFramedList N_contourPrograms).comp (numericOrbitTourProgram.comp (table.fanout r))
  exact r.fanout (len.fanout ((contourCapsProgram false).fanout (contourCapsProgram true)))

/-- The code of the contour walks from the flags, the contour table and the pairing table. -/
noncomputable def contourWalkCodeProgram :
    Program (List Bool × (List ℕ × List ℕ)) ContourCode FT contourCodeBits := by
  let flags := projectFirst LB_contourPrograms Tables
  let table := (projectFirst LN_contourPrograms LN_contourPrograms).comp (projectSecond LB_contourPrograms Tables)
  let reps := numericVertexRepresentatives.comp table
  exact flags.fanout ((retainedWordRow contourRootEntryProgram).comp ((Program.identity FT).fanout reps))

/-- `contourWalkCodeProgram` computes `contourCodeFrom`. -/
theorem contourWalkCodeProgram_run (flags : List Bool) (table pairs : List ℕ)
    (hv : ∀ r ∈ numericVertexRepresentatives.run table,
      (∀ x ∈ numericOrbitTour table r, x < pairs.length) ∧
        (numericOrbitTour table r).length ≤ pairs.length) :
    contourWalkCodeProgram.run (flags, (table, pairs)) = contourCodeFrom flags table pairs := by
  simp only [contourWalkCodeProgram, contourRootEntryProgram, Program.comp_run, Program.fanout_run,
    Program.identity_run, projectFirst_run, projectSecond_run, retainedWordRow_run,
    lengthFramedList_run, numericOrbitTourProgram_run, contourCodeFrom]
  congr 1
  apply List.map_congr_left
  intro r hr
  obtain ⟨h1, h2⟩ := hv r hr
  rw [contourCapsProgram_run false flags table pairs r h1 h2, contourCapsProgram_run true flags table pairs r h1 h2]
  have e1 : (fun x => flags.getD x false == false) = fun x => !flags.getD x false := by
    funext x; cases flags.getD x false <;> rfl
  have e2 : (fun x => flags.getD x false == true) = fun x => flags.getD x false := by
    funext x; cases flags.getD x false <;> rfl
  rw [e1, e2]

/-- The roots of a table are darts. -/
theorem lt_of_mem_numericVertexRepresentatives (table : List ℕ) (r : ℕ)
    (hr : r ∈ numericVertexRepresentatives.run table) : r < table.length := by
  rw [numericVertexRepresentatives_run] at hr
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hr
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (List.mem_filter.1 hab).1
  simp only [List.getElem_mapIdx, Prod.mk.injEq] at he
  simp only [List.length_mapIdx, numericVertexAllIdentifiers_run] at hi
  rw [← he.1]
  exact hi

/-- The walk of a permutation table from a dart stays among the darts and visits each at most
once. -/
theorem numericOrbitTour_bounds {n : ℕ} (c : Equiv.Perm (Fin n)) (r : ℕ) (hr : r < n) :
    (∀ x ∈ numericOrbitTour (numericSuccessorTable c) r, x < n) ∧
      (numericOrbitTour (numericSuccessorTable c) r).length ≤ n := by
  have h := tour_eq_walk c ⟨r, hr⟩
  have hnd := (tour_facts c ⟨r, hr⟩).2.2.1
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [h] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.isLt
  · have := hnd.length_le_card
    simpa using this

/-- **The contour code program** on the two tables. -/
noncomputable def contourTablesProgram :
    Program (List ℕ × List ℕ) ContourCode Tables contourCodeBits := by
  let rotN := normRotProgram
  let pairN := normPairProgram
  let scan := forestScanProgram.comp (rotN.fanout pairN)
  let flags := (projectFirst LB_contourPrograms LN_contourPrograms).comp scan
  let table := contourTableProgram.comp (flags.fanout (rotN.fanout pairN))
  exact contourWalkCodeProgram.comp (flags.fanout (table.fanout pairN))

/-- `contourTablesProgram` computes `contourCodeOfTables`. -/
theorem contourTablesProgram_run (t : List ℕ × List ℕ) (ht : PlanarTables t) :
    contourTablesProgram.run t = contourCodeOfTables t := by
  have hM := ht.2.1
  simp only [contourTablesProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    normRotProgram_run, normPairProgram_run, contourTableProgram_run]
  rw [normRow_rotation, normRow_pairing, forestScanProgram_run]
  unfold contourCodeOfTables
  simp only
  rw [normRow_rotation, normRow_pairing]
  apply contourWalkCodeProgram_run
  rw [forestScanL_eq, contourTableL_eq]
  obtain ⟨hs, -⟩ := forestScan_spec hM
  have hcf : contourStep (mapOfTables t) (forestScan (mapOfTables t)).1 =
      contourPerm (mapOfTables t) hM _ hs.closed :=
    funext fun d => (contourPerm_apply (mapOfTables t) hM _ hs.closed d).symm
  rw [hcf]
  intro r hr
  have hr' := lt_of_mem_numericVertexRepresentatives _ r hr
  simp only [numericSuccessorTable, List.length_ofFn] at hr' ⊢
  exact numericOrbitTour_bounds _ r hr'

/-- **The contour program on tables**: a polynomial-time program whose code is correct on
the tables of every well-formed planar map. -/
noncomputable def mapContourProgram : MapContourProgram where
  program := contourTablesProgram.restrictInput
  correct t := by
    rw [Program.restrictInput_run, contourTablesProgram_run t.val t.property]
    exact contourCorrect_ofTables t.val t.property

end SymPlGH.Geometry
