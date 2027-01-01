module

public import SymPlGH.Evaluation.Odd.Record.PhaseTargetAssembly
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintRaw
public import SymPlGH.Evaluation.Odd.Record.InsertStepFacts
public import SymPlGH.Util.SharedFacts

/-!
# The coordinates of a product of block spinors as a program

See Section 15.

The coordinate of the product of block spinors at a list of basis indices (`listProductValue`) is the
product of the block coordinates at the indices of their positions, with the Koszul sign of carrying the
concatenated positions to the order of the word. Over fixed tables (the odd basis indices of the site
types and the coordinates of the spinors at every list of indices in range), it is computed by
`valueProgram`: the positions of the blocks, the letters and indices read there, the Koszul count of the
positions (`CheckProgram.routeProgram`), and the product of the table entries at the blocks
(`CheckProgram.blockProgram`). `valueProgram_run`: its value is `listProductValue` when the blocks fit the
word and the indices are in range. `productValuesProgramAt`: the program of the two coordinates at the
pairs of the record (`ProductValuesProgramAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList RawProductPair rawProductPairBits Block positions
  signOf BlocksFit OverlapValid)
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BlE" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

namespace ProductValues

variable {L' : ExactFieldPresentation} {S : SiteAlphabet}

/-! ## The fixed tables -/

/-- The index lists in range of a list of site types. -/
def idxLists (S : SiteAlphabet) : List (Fin S.types) → List (List ℕ)
  | [] => [[]]
  | t :: ts => (List.range (S.spin t)).flatMap fun k => (idxLists S ts).map (k :: ·)

/-- Every list of indices bounded by the spins of the types is an index list of the types. -/
theorem mem_idxLists : ∀ {ts : List (Fin S.types)} {l : List ℕ},
    List.Forall₂ (fun k t => k < S.spin t) l ts → l ∈ idxLists S ts
  | [], _, h => by cases h; simp [idxLists]
  | t :: ts, l, h => by
    cases h with
    | cons hk hrest =>
      simp only [idxLists, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨_, hk, _, mem_idxLists hrest, rfl⟩

/-- The odd basis indices of the site types. -/
def oddKeys (S : SiteAlphabet) : List (ℕ × ℕ) :=
  (List.finRange S.types).flatMap fun t =>
    ((List.range (S.spin t)).filter fun k => decide (S.parity t k = 1)).map fun k => (t.val, k)

/-- A key `(t, k)` is an odd key exactly when the parity of `k` at `t` is one. -/
theorem mem_oddKeys (t : Fin S.types) {k : ℕ} (hk : k < S.spin t) :
    (t.val, k) ∈ oddKeys S ↔ S.parity t k = 1 := by
  simp only [oddKeys, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨t', ⟨k', ⟨-, hp⟩, h1, rfl⟩⟩
    obtain rfl : t' = t := Fin.ext h1
    exact hp
  · intro hp
    exact ⟨t, k, ⟨hk, hp⟩, rfl, rfl⟩

/-- **The fixed tables of the coordinates**: the odd basis indices and the spinor coordinates at every list
of indices in range. -/
def tables (spinors : SpinorList L' S) : CheckTables L'.toValueCodecPresentation.K where
  gWord := []
  gCol := []
  oddKeys := oddKeys S
  entryKeys := (List.finRange spinors.size).flatMap fun j =>
    (idxLists S (spinors.sites j)).map fun l => (j.val, (l, l))
  entryVal key := if h : key.1 < spinors.size then spinors.coeff ⟨key.1, h⟩ key.2.1 else 0
  codes := []

/-! ## The program -/

/-- **The coordinate of a product of block spinors** from the word of site types, the blocks and the indices
(all as naturals). -/
def valueProgram (spinors : SpinorList L' S) :
    Program (List ℕ × (List (ℕ × List ℕ) × List ℕ)) L'.K (prodBitEncoding NL (prodBitEncoding BlE NL))
      L'.toValueCodecPresentation.bitEncoding := by
  let Q := L'.toValueCodecPresentation
  let I := prodBitEncoding NL (prodBitEncoding BlE NL)
  let w : Program (List ℕ × (List (ℕ × List ℕ) × List ℕ)) (List ℕ) I NL := projectFirst NL (prodBitEncoding BlE NL)
  let bl : Program (List ℕ × (List (ℕ × List ℕ) × List ℕ)) (List (ℕ × List ℕ)) I BlE :=
    (projectFirst BlE NL).comp (projectSecond NL (prodBitEncoding BlE NL))
  let ix : Program (List ℕ × (List (ℕ × List ℕ) × List ℕ)) (List ℕ) I NL :=
    (projectSecond BlE NL).comp (projectSecond NL (prodBitEncoding BlE NL))
  let sq := (mapFramedList (projectFirst NB NL)).comp bl
  let ln := (mapFramedList ((lengthFramedList NB).comp (projectSecond NB NL))).comp bl
  let ord := (flattenFramedList NB).comp ((mapFramedList (projectSecond NB NL)).comp bl)
  let u := (mapFramedList (selectFramedListGetD NB 0)).comp ((attachRetainedToFramedList NB NL).comp (ord.fanout w))
  let y := (mapFramedList (selectFramedListGetD NB 0)).comp ((attachRetainedToFramedList NB NL).comp (ord.fanout ix))
  let cnt := (CheckProgram.routeProgram (oddKeys S)).comp (u.fanout (ord.fanout y))
  let pr := (CheckProgram.blockProgram Q (tables spinors)).comp (sq.fanout (ln.fanout (y.fanout y)))
  exact Q.multiplicationProgram.comp (((CheckProgram.signProgram Q).comp cnt).fanout pr)

/-- The blocks as naturals. -/
def blocksNat {m : ℕ} (blocks : List (Block m)) : List (ℕ × List ℕ) := blocks.map fun b => (b.1.val, b.2)

/-- Splitting the mapped flattened blocks by their lengths gives the blocks mapped. -/
theorem splitLengths_flatMap {α : Type} (g : ℕ → α) :
    ∀ blocks : List (ℕ × List ℕ),
      (blocks.map fun b => b.2.length).splitLengths (((blocks.map Prod.snd).flatten).map g) =
        blocks.map fun b => b.2.map g
  | [] => rfl
  | b :: bs => by
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.splitLengths_cons]
    rw [List.take_append_of_le_length (by simp), List.drop_append_of_le_length (by simp),
      List.take_of_length_le (by simp), List.drop_of_length_le (by simp), List.nil_append,
      splitLengths_flatMap g bs]

/-- A product in `ZMod 2` is one exactly when both factors are. -/
theorem zmod_two_mul_eq (a b : ZMod 2) :
    a * b = if decide (a = 1) = true ∧ decide (b = 1) = true then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Zipping two maps of a list is the map to pairs. -/
alias zip_map_map := SymPlGH.Shared.zip_map_self

/-- A position of a fitting block carries the site type of its spinor. -/
theorem fit_get {spinors : SpinorList L' S} {word : List (Fin S.types)} {blocks : List (Block spinors.size)}
    (hfit : BlocksFit spinors word blocks) {b : Block spinors.size} (hb : b ∈ blocks) {r : ℕ}
    (hr : r < b.2.length) :
    ∃ hr' : r < (spinors.sites b.1).length, word[b.2[r]]? = some (spinors.sites b.1)[r] := by
  have hmap := congrArg (fun l : List (Option (Fin S.types)) => l[r]?) (hfit.2 b hb)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hr, Option.map_some] at hmap
  by_cases hr' : r < (spinors.sites b.1).length
  · rw [List.getElem?_eq_getElem hr', Option.map_some] at hmap
    exact ⟨hr', Option.some.inj hmap⟩
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hr')] at hmap
    simp at hmap

/-- **The value of the program is the coordinate of the product** when the blocks fit the word and the
indices are in range. -/
theorem valueProgram_run (spinors : SpinorList L' S) (word : List (Fin S.types))
    (blocks : List (Block spinors.size)) (idx : List ℕ) (hfit : BlocksFit spinors word blocks)
    (hidx : ∀ q (hq : q < word.length), idx.getD q 0 < S.spin word[q]) :
    (valueProgram spinors).run (word.map Fin.val, (blocksNat blocks, idx)) =
      listProductValue spinors word blocks idx := by
  classical
  have hpos : ∀ q ∈ positions blocks, q < word.length := by
    intro q hq
    obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.mp hq
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hqb
    obtain ⟨hr', h⟩ := fit_get hfit hb hr
    by_contra hlt
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
    exact absurd h (by simp)
  have hpar : ∀ q ∈ positions blocks,
      decide (((Option.map Fin.val word[q]?).getD 0, idx[q]?.getD 0) ∈ oddKeys S) =
        decide ((if h : q < word.length then S.parity word[q] (idx[q]?.getD 0) else 0) = 1) := by
    intro q hq
    have hq' := hpos q hq
    simp only [hq', ↓reduceDIte, List.getElem?_eq_getElem hq', Option.map_some, Option.getD_some]
    rw [decide_eq_decide]
    exact mem_oddKeys word[q] (by rw [← List.getD_eq_getElem?_getD]; exact hidx q hq')
  have hord : ((blocksNat blocks).map Prod.snd).flatten = positions blocks := by
    simp [blocksNat, positions, List.flatMap, Function.comp_def]
  simp only [valueProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, flattenFramedList_run, attachRetainedToFramedList_run,
    Presentation.multiplicationProgram_run, List.map_map]
  rw [CheckProgram.routeProgram_run (oddKeys S) (tables spinors) rfl,
    CheckProgram.blockProgram_run _ (tables spinors) _ _ _ _ (by simp), CheckProgram.signProgram_run]
  have e1 : (projectSecond NB NL).run = (Prod.snd : ℕ × List ℕ → List ℕ) := rfl
  have e2 : (projectFirst NB NL).run = (Prod.fst : ℕ × List ℕ → ℕ) := rfl
  have e3 : ((lengthFramedList NB).comp (projectSecond NB NL)).run = fun b : ℕ × List ℕ => b.2.length := rfl
  have e4 : ∀ l : List ℕ, ((selectFramedListGetD NB 0).run ∘ fun entry => (entry, l)) =
      fun q => l[q]?.getD 0 := fun l => rfl
  rw [e1, e2, e3, e4, e4, hord]
  unfold listProductValue
  rw [← sgn_natCast]
  congr 1
  · -- the Koszul sign
    change Overlap.sgn L'.K _ = Overlap.sgn L'.K _
    congr 1
    unfold CheckTables.routeCount
    rw [cast_length_filter_pairsBelow, Finset.sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    have ha := List.getElem_mem (l := positions blocks) a.2
    have hb := List.getElem_mem (l := positions blocks) b.2
    simp only [CheckTables.par, tables, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem a.2, List.getElem?_eq_getElem b.2, Option.map_some, Option.getD_some]
    rw [hpar _ ha, hpar _ hb, zmod_two_mul_eq]
    simp only [Fin.lt_def]
    split_ifs <;> simp_all
  · -- the product of the block coordinates
    rw [← hord, splitLengths_flatMap, zip_map_map, zip_map_map]
    simp only [blocksNat, List.map_map]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    simp only [Function.comp_apply, CheckTables.entry, tables]
    have hmem : (b.1.val, (b.2.map fun q => idx[q]?.getD 0, b.2.map fun q => idx[q]?.getD 0)) ∈
        (List.finRange spinors.size).flatMap fun j =>
          (idxLists S (spinors.sites j)).map fun l => (j.val, (l, l)) := by
      refine List.mem_flatMap.mpr ⟨b.1, List.mem_finRange _, List.mem_map.mpr ⟨_, mem_idxLists ?_, rfl⟩⟩
      rw [List.forall₂_iff_get]
      refine ⟨?_, fun r hr1 hr2 => ?_⟩
      · obtain ⟨hl, -⟩ := (List.forall₂_iff_get).mp (List.forall₂_iff_get.mpr (by
          refine ⟨?_, fun _ _ _ => trivial⟩
          have := congrArg List.length (hfit.2 b hb)
          simpa using this) : List.Forall₂ (fun _ _ => True) b.2 (spinors.sites b.1))
        simpa using hl
      · simp only [List.get_eq_getElem, List.getElem_map]
        have hr : r < b.2.length := by simpa using hr1
        obtain ⟨hr', h⟩ := fit_get hfit hb hr
        have hq := hpos _ (List.mem_flatMap.mpr ⟨b, hb, List.getElem_mem hr⟩)
        rw [List.getElem?_eq_getElem hq] at h
        have h' := Option.some.inj h
        rw [← List.getD_eq_getElem?_getD]
        have := hidx _ hq
        rw [h'] at this
        exact this
    simp only [hmem, ↓reduceIte, b.1.2, ↓reduceDIte, List.getD_eq_getElem?_getD]
    rfl

/-- The program of the two coordinates of a raw pair at two index lists. -/
def pairValuesProgram (spinors : SpinorList L' S) :
    Program (RawProductPair S spinors.size × (List ℕ × List ℕ)) (L'.K × L'.K)
      (prodBitEncoding (rawProductPairBits S spinors.size) (prodBitEncoding NL NL))
      (prodBitEncoding L'.toValueCodecPresentation.bitEncoding L'.toValueCodecPresentation.bitEncoding) := by
  let WB := listBitEncoding (finBitEncoding S.types)
  let BB := listBitEncoding (prodBitEncoding (finBitEncoding spinors.size) NL)
  let I := prodBitEncoding (rawProductPairBits S spinors.size) (prodBitEncoding NL NL)
  let raw : Program (RawProductPair S spinors.size × (List ℕ × List ℕ)) (RawProductPair S spinors.size) I
      (rawProductPairBits S spinors.size) := projectFirst _ _
  let ii := (projectFirst NL NL).comp (projectSecond (rawProductPairBits S spinors.size) (prodBitEncoding NL NL))
  let ii' := (projectSecond NL NL).comp (projectSecond (rawProductPairBits S spinors.size) (prodBitEncoding NL NL))
  let wN := (mapFramedList (TreePrint.finToNatProgram S.types)).comp ((projectFirst WB (prodBitEncoding BB BB)).comp raw)
  let toNat := mapFramedList ((TreePrint.finToNatProgram spinors.size).parallel (Program.identity NL))
  let bA := toNat.comp ((projectFirst BB BB).comp ((projectSecond WB (prodBitEncoding BB BB)).comp raw))
  let bB := toNat.comp ((projectSecond BB BB).comp ((projectSecond WB (prodBitEncoding BB BB)).comp raw))
  exact ((valueProgram spinors).comp (wN.fanout (bA.fanout ii))).fanout
    ((valueProgram spinors).comp (wN.fanout (bB.fanout ii')))

/-- Running the pair values program computes the coordinates of the product of the block spinors. -/
theorem pairValuesProgram_run (spinors : SpinorList L' S) (raw : RawProductPair S spinors.size)
    (i i' : List ℕ) :
    (pairValuesProgram spinors).run (raw, (i, i')) =
      ((valueProgram spinors).run (raw.1.map Fin.val, (blocksNat raw.2.1, i)),
        (valueProgram spinors).run (raw.1.map Fin.val, (blocksNat raw.2.2, i'))) := by
  unfold pairValuesProgram
  rfl

end ProductValues

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The coordinates of the two block products at the pairs of the record are a program**
(Section 15), at the inputs whose word of pieces is live. -/
theorem productValuesProgramAt {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}
    (Rl : P.Realizes V E) : ProductValuesProgramAt Rl := by
  refine ⟨ProductValues.pairValuesProgram P.spinors, fun x _ _ hl s s' => ?_⟩
  have hword : (P.overlapInput x).1 = (Rl.pieceWord x).map Rl.siteOf := Rl.pair_word x
  have hidx : ∀ (t : WordIdx V.spin (Rl.pieceWord x)) q (hq : q < (P.overlapInput x).1.length),
      (wordIdxNats t).getD q 0 < P.sites.spin (P.overlapInput x).1[q] := by
    intro t q hq
    have hq' : q < (Rl.pieceWord x).length := by simpa [hword] using hq
    have h1 : (P.overlapInput x).1[q] = Rl.siteOf (Rl.pieceWord x)[q] := by
      simp only [hword, List.getElem_map]
    rw [h1, Rl.spin_eq _ (hl _ (List.getElem_mem _))]
    exact getD_wordIdxNats_lt t q hq'
  rw [ProductValues.pairValuesProgram_run,
    ProductValues.valueProgram_run _ _ _ _ (P.overlapValid x).1.1 (hidx s),
    ProductValues.valueProgram_run _ _ _ _ (P.overlapValid x).2.1 (hidx s')]
  rfl

end SymPlGH.Evaluation.Odd.Record
