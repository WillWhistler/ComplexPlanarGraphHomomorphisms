module

public import SymPlGH.Evaluation.Odd.Record.OverlapAt
public import SymPlGH.Evaluation.Odd.Overlap.Programs.Statement
public import SymPlGH.Complexity.Structured.GuardedCertifiedProgram
public import SymPlGH.Complexity.Structured.FramedListEqual
public import SymPlGH.Complexity.Structured.Option

/-!
# The overlap of the record pairs as a program, from (Section 15)

See Section 15.

Lemma 15.21 as a program (`Overlap.OverlapProgram`) reads valid raw pairs only. A guard decides validity
(`coverB`: no repeated position, as many positions as letters, every position on the word, and the letters
under every block those of its spinor; `coverB_iff`), and the guarded program returns the overlap on valid pairs
(`exists_guardedCertifiedProgram`). At the pairs of the record, which are valid, the overlap is `pairOverlap` when
the word of pieces is live (`pairOverlap_eq_overlapValue`), which gives `OverlapProgramAt` from
`Overlap.OverlapPartExists` (`overlapProgramAt_of_part`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList RawProductPair rawProductPairBits Block positions
  BlocksFit BlocksCover OverlapValid overlapValue)
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

namespace ProductValues

variable {L' : ExactFieldPresentation} {S : SiteAlphabet}

/-- **The validity test of a block list** on a word (as naturals): no repeated position, as many positions
as letters, every position on the word, and the letters under each block those of its spinor. -/
def coverB (w : List ℕ) (bl : List (ℕ × List ℕ)) (sitesN : ℕ → List ℕ) : Bool :=
  let ord := (bl.map Prod.snd).flatten
  ((List.range ord.length).all fun i => ord.idxOf (ord.getD i 0) == i) &&
    (ord.length == w.length) && (ord.all fun q => decide (q < w.length)) &&
    (bl.all fun b => b.2.map (fun q => w.getD q 0) == sitesN b.1)

/-- The letters of the spinors, as naturals. -/
def sitesNat (spinors : SpinorList L' S) (j : ℕ) : List ℕ :=
  if h : j < spinors.size then (spinors.sites ⟨j, h⟩).map Fin.val else []

/-- A list in which every entry's first index is its position has no duplicates. -/
theorem nodup_of_idxOf {l : List ℕ} (h : ∀ i (hi : i < l.length), l.idxOf l[i] = i) : l.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  apply Fin.ext
  rw [← h i i.2, ← h j j.2]
  have hij' : l[i.val] = l[j.val] := hij
  rw [hij']

/-- **The validity test decides the cover.** -/
theorem coverB_iff (spinors : SpinorList L' S) (word : List (Fin S.types)) (X : List (Block spinors.size)) :
    coverB (word.map Fin.val) (blocksNat X) (sitesNat spinors) = true ↔ BlocksCover spinors word X := by
  have hord : ((blocksNat X).map Prod.snd).flatten = positions X := by
    simp [blocksNat, positions, List.flatMap, Function.comp_def]
  unfold coverB
  simp only [hord, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq,
    List.length_map]
  constructor
  · rintro ⟨⟨⟨hnd, hlen⟩, hlt⟩, hfit⟩
    have hnodup : (positions X).Nodup := nodup_of_idxOf fun i hi => by
      have := hnd i hi
      rwa [List.getD_eq_getElem _ _ hi] at this
    have hfitX : BlocksFit spinors word X := by
      refine ⟨hnodup, fun b hb => ?_⟩
      have hbm := hfit (b.1.val, b.2) (List.mem_map.mpr ⟨b, hb, rfl⟩)
      simp only [sitesNat, b.1.2, ↓reduceDIte] at hbm
      apply List.ext_getElem
      · have := congrArg List.length hbm
        simpa using this
      · intro r h1 h2
        have hr : r < b.2.length := by simpa using h1
        have hq : b.2[r] < word.length := hlt _ (List.mem_flatMap.mpr ⟨b, hb, List.getElem_mem hr⟩)
        have := congrArg (fun l => l[r]?) hbm
        simp only [List.getElem?_map, List.getElem?_eq_getElem hr, Option.map_some] at this
        have hr' : r < (spinors.sites b.1).length := by simpa using h2
        rw [List.getElem?_eq_getElem hr', Option.map_some] at this
        have hv := Option.some.inj this
        rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map] at hv
        simp only [List.getElem_map, List.getElem?_eq_getElem hq]
        exact congrArg some (Fin.ext hv)
    refine ⟨hfitX, fun p => ⟨fun hp => hlt p hp, fun hp => ?_⟩⟩
    have hsub : (positions X).toFinset ⊆ Finset.range word.length := fun q hq =>
      Finset.mem_range.mpr (hlt q (List.mem_toFinset.mp hq))
    have hcard : (positions X).toFinset.card = (Finset.range word.length).card := by
      rw [List.toFinset_card_of_nodup hnodup, Finset.card_range, hlen]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    have : p ∈ (positions X).toFinset := by rw [heq]; exact Finset.mem_range.mpr hp
    exact List.mem_toFinset.mp this
  · intro hcov
    refine ⟨⟨⟨fun i hi => ?_, length_positions_of_cover spinors word X hcov⟩,
      fun q hq => (hcov.2 q).mp hq⟩, fun b hb => ?_⟩
    · rw [List.getD_eq_getElem _ _ hi]
      exact hcov.1.1.idxOf_getElem i hi
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      simp only [sitesNat, b'.1.2, ↓reduceDIte]
      apply List.ext_getElem
      · have := congrArg List.length (hcov.1.2 b' hb')
        simpa using this
      · intro r h1 h2
        have hr : r < b'.2.length := by simpa using h1
        obtain ⟨hr', h⟩ := fit_get hcov.1 hb' hr
        have hq : b'.2[r] < word.length := by
          by_contra hlt
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
          exact absurd h (by simp)
        rw [List.getElem?_eq_getElem hq] at h
        simp only [List.getElem_map]
        rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map, Option.some.inj h]

/-- Folding conjunction over a mapped list is the conjunction of the start value with `l.all p`. -/
theorem foldl_and_map {α : Type} (p : α → Bool) : ∀ (l : List α) (b : Bool),
    (l.map p).foldl (fun acc v => acc && v) b = (b && l.all p)
  | [], b => by simp
  | a :: l, b => by
    simp only [List.map_cons, List.foldl_cons, List.all_cons]
    rw [foldl_and_map p l]
    simp [Bool.and_assoc]

/-- The program `allBoolFramedListProgram` on a mapped list computes `l.all p`. -/
theorem allBool_map {α : Type} (p : α → Bool) (l : List α) :
    allBoolFramedListProgram.run (l.map p) = l.all p := by
  rw [allBoolFramedListProgram_run, foldl_and_map]
  simp

local notation "BlE" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-- **The validity test as a program.** -/
def coverProgram (sitesN : ℕ → List ℕ) (m : ℕ) :
    Program (List ℕ × List (ℕ × List ℕ)) Bool (prodBitEncoding NL BlE) BB := by
  let I := prodBitEncoding NL BlE
  let w : Program (List ℕ × List (ℕ × List ℕ)) (List ℕ) I NL := projectFirst NL BlE
  let bl : Program (List ℕ × List (ℕ × List ℕ)) (List (ℕ × List ℕ)) I BlE := projectSecond NL BlE
  let ord := (flattenFramedList NB).comp ((mapFramedList (projectSecond NB NL)).comp bl)
  let p1 : Program (ℕ × List ℕ) Bool (prodBitEncoding NB NL) BB :=
    (SymPlGH.Complexity.Structured.equal).comp (((firstIndexFramedList NB).comp ((selectFramedListGetD NB 0).fanout
      (projectSecond NB NL))).fanout (projectFirst NB NL))
  let c1 := allBoolFramedListProgram.comp ((mapFramedList p1).comp
    ((attachRetainedToFramedList NB NL).comp (((CheckProgram.rangeOf NB).comp ord).fanout ord)))
  let c2 := (SymPlGH.Complexity.Structured.equal).comp (((lengthFramedList NB).comp ord).fanout ((lengthFramedList NB).comp w))
  let p3 : Program (ℕ × List ℕ) Bool (prodBitEncoding NB NL) BB :=
    lessThan.comp ((projectFirst NB NL).fanout ((lengthFramedList NB).comp (projectSecond NB NL)))
  let c3 := allBoolFramedListProgram.comp ((mapFramedList p3).comp
    ((attachRetainedToFramedList NB NL).comp (ord.fanout w)))
  let table : Program ℕ (List ℕ) NB NL :=
    fixedFiniteValueTableProgram NB NL (List.range m) sitesN []
  let lettersAt : Program (List ℕ × List ℕ) (List ℕ) (prodBitEncoding NL NL) NL :=
    (mapFramedList (selectFramedListGetD NB 0)).comp (attachRetainedToFramedList NB NL)
  let p4 : Program ((ℕ × List ℕ) × List ℕ) Bool (prodBitEncoding (prodBitEncoding NB NL) NL) BB :=
    (equalFramedLists NB).comp ((lettersAt.comp (((projectSecond NB NL).comp
      (projectFirst (prodBitEncoding NB NL) NL)).fanout (projectSecond (prodBitEncoding NB NL) NL))).fanout
      (table.comp ((projectFirst NB NL).comp (projectFirst (prodBitEncoding NB NL) NL))))
  let c4 := allBoolFramedListProgram.comp ((mapFramedList p4).comp
    ((attachRetainedToFramedList (prodBitEncoding NB NL) NL).comp (bl.fanout w)))
  exact andBoolProgram.comp ((andBoolProgram.comp ((andBoolProgram.comp (c1.fanout c2)).fanout c3)).fanout c4)

/-- Running `coverProgram` computes the cover test of the word by the blocks, for blocks below `m`.
-/
theorem coverProgram_run (sitesN : ℕ → List ℕ) (m : ℕ) (w : List ℕ) (bl : List (ℕ × List ℕ))
    (hbl : ∀ b ∈ bl, b.1 < m) :
    (coverProgram sitesN m).run (w, bl) = coverB w bl sitesN := by
  simp only [coverProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, CheckProgram.rangeOf_run,
    lengthFramedList_run, andBoolProgram_run, coverB, List.map_map]
  rw [allBool_map, allBool_map, allBool_map]
  have e1 : (projectSecond NB NL).run = (Prod.snd : ℕ × List ℕ → List ℕ) := rfl
  rw [e1]
  simp only [Function.comp_def, List.getD_eq_getElem?_getD]
  congr 1
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true]
  refine forall₂_congr fun b hb => ?_
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, mapFramedList_run,
    attachRetainedToFramedList_run, equalFramedLists_run, fixedFiniteValueTableProgram_run,
    CheckProgram.table_lookup, List.mem_range, hbl b hb, ↓reduceIte, List.map_map, Function.comp_def,
    selectFramedListGetD_run]

/-- **The validity test of a raw pair as a program**: both block lists cover the word. -/
def validProgram (spinors : SpinorList L' S) :
    Program (RawProductPair S spinors.size) Bool (rawProductPairBits S spinors.size) BB := by
  let WB := listBitEncoding (finBitEncoding S.types)
  let BBk := listBitEncoding (prodBitEncoding (finBitEncoding spinors.size) NL)
  let wN := (mapFramedList (TreePrint.finToNatProgram S.types)).comp (projectFirst WB (prodBitEncoding BBk BBk))
  let toNat := mapFramedList ((TreePrint.finToNatProgram spinors.size).parallel (Program.identity NL))
  let bA := toNat.comp ((projectFirst BBk BBk).comp (projectSecond WB (prodBitEncoding BBk BBk)))
  let bB := toNat.comp ((projectSecond BBk BBk).comp (projectSecond WB (prodBitEncoding BBk BBk)))
  let cov := coverProgram (sitesNat spinors) spinors.size
  exact andBoolProgram.comp ((cov.comp (wN.fanout bA)).fanout (cov.comp (wN.fanout bB)))

/-- The validity program accepts a raw product pair exactly when the overlap is valid. -/
theorem validProgram_run (spinors : SpinorList L' S) (raw : RawProductPair S spinors.size) :
    (validProgram spinors).run raw = true ↔ OverlapValid spinors raw := by
  have h : (validProgram spinors).run raw =
      (coverB (raw.1.map Fin.val) (blocksNat raw.2.1) (sitesNat spinors) &&
        coverB (raw.1.map Fin.val) (blocksNat raw.2.2) (sitesNat spinors)) := by
    have hbl : ∀ X : List (Block spinors.size), ∀ b ∈ blocksNat X, b.1 < spinors.size := by
      intro X b hb
      obtain ⟨b', -, rfl⟩ := List.mem_map.mp hb
      exact b'.1.2
    have h1 : (validProgram spinors).run raw =
        ((coverProgram (sitesNat spinors) spinors.size).run (raw.1.map Fin.val, blocksNat raw.2.1) &&
          (coverProgram (sitesNat spinors) spinors.size).run (raw.1.map Fin.val, blocksNat raw.2.2)) := rfl
    rw [h1, coverProgram_run _ _ _ _ (hbl raw.2.1), coverProgram_run _ _ _ _ (hbl raw.2.2)]
  rw [h, Bool.and_eq_true, coverB_iff, coverB_iff]
  rfl

end ProductValues

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- **The overlap of the record pairs is a program, from Lemma 15.21** (Section 15). -/
theorem overlapProgramAt_of_part (hpart : Overlap.OverlapPartExists) (Rl : P.Realizes V E) :
    OverlapProgramAt Rl := by
  obtain ⟨op⟩ := hpart P.conj' P.collection P.spinors P.spinorsActual
  obtain ⟨work, -, hwork⟩ := Program.exists_guardedCertifiedProgram (ProductValues.validProgram P.spinors)
    (fun raw h => (ProductValues.validProgram_run P.spinors raw).mp h)
    (fun raw v => v = overlapValue P.spinors P.conj' raw)
    (fun _ => ⟨op.program, fun inst => op.correct inst⟩)
  refine ⟨(optionGetD P.L'.toValueCodecPresentation.bitEncoding 0).comp work, fun x _ _ hl => ?_⟩
  obtain ⟨y, hy, hyv⟩ := hwork (P.overlapInput x)
    ((ProductValues.validProgram_run P.spinors _).mpr (P.overlapValid x))
  change (work.run (P.overlapInput x)).getD 0 = _
  rw [hy, Option.getD_some, hyv, pairOverlap_eq_overlapValue Rl x hl]

end SymPlGH.Evaluation.Odd.Record
