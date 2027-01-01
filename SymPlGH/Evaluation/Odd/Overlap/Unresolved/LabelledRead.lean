module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairWordProgram

/-!
# Reading the overlap integrand from coordinate words

The proof of Theorem 15.22 (one coordinate per remaining site gives a
polynomial list of local factors and pair signs) and its cost count.

A word of natural numbers carries `R` coordinates per position of the word (`slice`). Each position
is decoded by a fixed table of the padded coordinate lists of the letters of its type: the letter is
the index of the slice in the table (`decodeLetters`). If every position decodes to a letter below
its spin dimension, the program returns the overlap integrand `conj(b(y)) a(y)` at the decoded
letters `y`, computed from fixed tables of parities and spinor coordinates; otherwise zero
(`readProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open Doubling (blockBits)
open Koszul SymPlGH.Algorithm.Pfaffian

abbrev LabelledRead.NB := natBitEncoding
open LabelledRead
abbrev LabelledRead.NL := listBitEncoding natBitEncoding
abbrev LabelledRead.BoB := boolBitEncoding

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The `R` entries of a word at position `p`. -/
def slice (R p : ℕ) (word : List ℕ) : List ℕ := (List.range R).map fun i => word.getD (p * R + i) 0

/-- The decoded letters of a word: the index of each slice in the table of its type. -/
def decodeLetters (R : ℕ) (keys : Fin S.types → List (List ℕ)) (u : List (Fin S.types))
    (word : List ℕ) : List ℕ :=
  (enumPos u).map fun e => (keys e.2).idxOf (slice R e.1 word)

/-- Every decoded letter lies below the spin dimension of its site. -/
def lettersValid (u : List (Fin S.types)) (y : List ℕ) : Bool :=
  (enumPos u).all fun e => decide (y.getD e.1 0 < S.spin e.2)

/-- The parity bits of the letters of a word, from fixed tables. -/
def parityList (bits : Fin S.types → List Bool) (u : List (Fin S.types)) (y : List ℕ) : List Bool :=
  (enumPos u).map fun e => (bits e.2).getD (y.getD e.1 0) false

/-- The coordinate of a product state from fixed tables of spinor coordinates. -/
def tableProduct {m : ℕ} {K : Type} [CommRing K] (keys : Fin m → List (List ℕ)) (vals : Fin m → List K)
    (bl : List (Block m)) (y : List ℕ) : K :=
  (bl.map fun β => (vals β.1)[(keys β.1).idxOf (β.2.map fun p => y.getD p 0)]?.getD 0).prod

section Programs

variable {m : ℕ}

abbrev LabelledRead.FT (S : SiteAlphabet) := finBitEncoding S.types
abbrev LabelledRead.WB (S : SiteAlphabet) := listBitEncoding (finBitEncoding S.types)
abbrev BL_labelledRead (m : ℕ) := listBitEncoding (blockBits m)
abbrev LabelledRead.RB (S : SiteAlphabet) (m : ℕ) := rawProductPairBits S m

/-- The slice of a word at a position. -/
def sliceProgram (R : ℕ) : Program (ℕ × List ℕ) (List ℕ) (prodBitEncoding NB NL) NL :=
  let I := prodBitEncoding NB NL
  (mapFramedList ((selectFramedListGetD NB 0).comp
    ((add.comp ((multiplication.comp (((projectFirst NB NL).comp (projectSecond NB I)).fanout
      (constant (prodBitEncoding NB I) NB R))).fanout (projectFirst NB I))).fanout
      ((projectSecond NB NL).comp (projectSecond NB I))))).comp
    ((attachRetainedToFramedList NB I).comp ((constant I NL (List.range R)).fanout (Program.identity I)))

/-- The slice program computes the slice. -/
theorem sliceProgram_run (R p : ℕ) (word : List ℕ) : (sliceProgram R).run (p, word) = slice R p word := by
  simp only [sliceProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, constant_run, Program.identity_run, List.map_map, slice]
  apply List.map_congr_left
  intro i _
  simp [projectFirst_run, projectSecond_run, multiplication_run, add_run, List.getD_eq_getElem?_getD]

/-- The decoded letters. -/
def decodeProgram (R : ℕ) (keys : Fin S.types → List (List ℕ)) :
    Program (List (Fin S.types) × List ℕ) (List ℕ) (prodBitEncoding (WB S) NL) NL :=
  let E := prodBitEncoding NB (FT S)
  (mapFramedList ((firstIndexFramedList NL).comp
    (((sliceProgram R).comp (((projectFirst NB (FT S)).comp (projectFirst E NL)).fanout
      (projectSecond E NL))).fanout
      ((ofFiniteDomain (FT S) (listBitEncoding NL) keys).comp
        ((projectSecond NB (FT S)).comp (projectFirst E NL)))))).comp
    ((attachRetainedToFramedList E NL).comp
      (((enumerateFramedList (FT S)).comp (projectFirst (WB S) NL)).fanout (projectSecond (WB S) NL)))

/-- The decode program decodes the letters. -/
theorem decodeProgram_run (R : ℕ) (keys : Fin S.types → List (List ℕ)) (u : List (Fin S.types))
    (word : List ℕ) : (decodeProgram R keys).run (u, word) = decodeLetters R keys u word := by
  simp only [decodeProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, enumerateFramedList_run, projectFirst_run, projectSecond_run,
    List.map_map, decodeLetters, enumPos]
  apply List.map_congr_left
  intro e _
  simp [projectFirst_run, projectSecond_run, sliceProgram_run, ofFiniteDomain_run]

/-- The validity bit of decoded letters. -/
def validProgram : Program (List (Fin S.types) × List ℕ) Bool (prodBitEncoding (WB S) NL) BoB :=
  let E := prodBitEncoding NB (FT S)
  allBoolFramedListProgram.comp ((mapFramedList (lessThan.comp
    (((selectFramedListGetD NB 0).comp (((projectFirst NB (FT S)).comp (projectFirst E NL)).fanout
      (projectSecond E NL))).fanout
      ((ofFiniteDomain (FT S) NB S.spin).comp ((projectSecond NB (FT S)).comp (projectFirst E NL)))))).comp
    ((attachRetainedToFramedList E NL).comp
      (((enumerateFramedList (FT S)).comp (projectFirst (WB S) NL)).fanout (projectSecond (WB S) NL))))

/-- Folding conjunction over a mapped list is `all`. -/
theorem foldl_and_eq_all {α : Type} (l : List α) (f : α → Bool) (acc : Bool) :
    (l.map f).foldl (fun a b => a && b) acc = (acc && l.all f) := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih => simp [ih, Bool.and_assoc]

/-- The validity program decides validity of the letters. -/
theorem validProgram_run (u : List (Fin S.types)) (y : List ℕ) :
    (validProgram (S := S)).run (u, y) = lettersValid u y := by
  simp only [validProgram, Program.comp_run, Program.fanout_run, allBoolFramedListProgram_run,
    mapFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run, projectFirst_run,
    projectSecond_run, List.map_map]
  rw [foldl_and_eq_all, Bool.true_and, lettersValid, enumPos]
  congr 1

/-- The parity bits. -/
def parityProgram (bits : Fin S.types → List Bool) :
    Program (List (Fin S.types) × List ℕ) (List Bool) (prodBitEncoding (WB S) NL) (listBitEncoding BoB) :=
  let E := prodBitEncoding NB (FT S)
  (mapFramedList ((selectFramedListGetD BoB false).comp
    (((selectFramedListGetD NB 0).comp (((projectFirst NB (FT S)).comp (projectFirst E NL)).fanout
      (projectSecond E NL))).fanout
      ((ofFiniteDomain (FT S) (listBitEncoding BoB) bits).comp
        ((projectSecond NB (FT S)).comp (projectFirst E NL)))))).comp
    ((attachRetainedToFramedList E NL).comp
      (((enumerateFramedList (FT S)).comp (projectFirst (WB S) NL)).fanout (projectSecond (WB S) NL)))

/-- The parity program computes the parity list. -/
theorem parityProgram_run (bits : Fin S.types → List Bool) (u : List (Fin S.types)) (y : List ℕ) :
    (parityProgram bits).run (u, y) = parityList bits u y := by
  simp only [parityProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, enumerateFramedList_run, projectFirst_run, projectSecond_run,
    List.map_map, parityList, enumPos]
  apply List.map_congr_left
  intro e _
  simp [projectFirst_run, projectSecond_run, ofFiniteDomain_run, List.getD_eq_getElem?_getD]

/-- The Koszul entries of the positions of a block list. -/
def kzEntriesProgram (m : ℕ) : Program (List (Block m) × List Bool) (List (ℕ × Bool))
    (prodBitEncoding (BL_labelledRead m) (listBitEncoding BoB)) (listBitEncoding (prodBitEncoding NB BoB)) :=
  (mapFramedList ((projectFirst NB (listBitEncoding BoB)).fanout (selectFramedListGetD BoB false))).comp
    ((attachRetainedToFramedList NB (listBitEncoding BoB)).comp
      (((Doubling.positionsProgram m).comp (projectFirst (BL_labelledRead m) (listBitEncoding BoB))).fanout
        (projectSecond (BL_labelledRead m) (listBitEncoding BoB))))

/-- The Koszul entries program pairs each position with its parity bit. -/
theorem kzEntriesProgram_run (bl : List (Block m)) (bits : List Bool) :
    (kzEntriesProgram m).run (bl, bits) = (positions bl).map fun p => (p, bits.getD p false) := by
  simp only [kzEntriesProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, projectFirst_run, projectSecond_run, Doubling.positionsProgram_run,
    List.map_map]
  apply List.map_congr_left
  intro p _
  simp [List.getD_eq_getElem?_getD]

/-- One table lookup of a block coordinate. -/
def blockLookupProgram {d : ℕ} (P : SymPlGH.Statement.Presentation d) (keys : Fin m → List (List ℕ))
    (vals : Fin m → List P.K) : Program (Block m × List ℕ) P.K (prodBitEncoding (blockBits m) NL)
      P.bitEncoding :=
  let k := (projectFirst (finBitEncoding m) NL).comp (projectFirst (blockBits m) NL)
  let pos := (projectSecond (finBitEncoding m) NL).comp (projectFirst (blockBits m) NL)
  let y := projectSecond (blockBits m) NL
  let ℓ := (mapFramedList ((selectFramedListGetD NB 0).comp
    ((projectFirst NB NL).fanout (projectSecond NB NL)))).comp ((attachRetainedToFramedList NB NL).comp
      (pos.fanout y))
  (firstValueForKey NL P.bitEncoding 0).comp (ℓ.fanout
    (((ofFiniteDomain (finBitEncoding m) (listBitEncoding NL) keys).comp k).fanout
      ((ofFiniteDomain (finBitEncoding m) (listBitEncoding P.bitEncoding) vals).comp k)))

/-- The product of the table coordinates of a block list. -/
def tableProductProgram {d : ℕ} (P : SymPlGH.Statement.Presentation d) (keys : Fin m → List (List ℕ))
    (vals : Fin m → List P.K) : Program (List (Block m) × List ℕ) P.K (prodBitEncoding (BL_labelledRead m) NL)
      P.bitEncoding :=
  P.fieldListProduct.comp ((mapFramedList (blockLookupProgram P keys vals)).comp
    (attachRetainedToFramedList (blockBits m) NL))

set_option backward.isDefEq.respectTransparency false in
/-- The table product program computes the table product. -/
theorem tableProductProgram_run {d : ℕ} (P : SymPlGH.Statement.Presentation d)
    (keys : Fin m → List (List ℕ)) (vals : Fin m → List P.K) (bl : List (Block m)) (y : List ℕ) :
    (tableProductProgram P keys vals).run (bl, y) = tableProduct keys vals bl y := by
  simp only [tableProductProgram, Program.comp_run, mapFramedList_run, attachRetainedToFramedList_run,
    SymPlGH.Statement.Presentation.fieldListProduct_run, List.map_map, tableProduct]
  congr 1
  apply List.map_congr_left
  intro β _
  simp only [Function.comp_apply, blockLookupProgram, Program.comp_run, Program.fanout_run,
    firstValueForKey_run, mapFramedList_run, attachRetainedToFramedList_run, projectFirst_run,
    projectSecond_run, ofFiniteDomain_run, List.map_map]
  rfl

/-- Converting a bit to `ZMod 2` and back recovers it. -/
theorem zbit_boolFlipBit (b : Bool) : zbit (boolFlipBit b) = b := by cases b <;> rfl

/-- The Koszul entries are the Koszul letters of the parity bits. -/
theorem kzEntries_eq_kzLetters (bl : List (Block m)) (bits : List Bool) :
    (positions bl).map (fun p => (p, bits.getD p false)) =
      kzLetters (fun p => boolFlipBit (bits.getD p false)) (positions bl) := by
  unfold kzLetters
  apply List.map_congr_left
  intro p _
  rw [zbit_boolFlipBit]

/-- The value read at a word: the integrand at the decoded letters, zero if a letter is invalid. -/
def readValue (R : ℕ) (keys : Fin S.types → List (List ℕ)) (bits : Fin S.types → List Bool)
    (ckeys : Fin m → List (List ℕ)) (vals cvals : Fin m → List L.K) (raw : RawProductPair S m)
    (word : List ℕ) : L.K :=
  let y := decodeLetters R keys raw.1 word
  let q := fun p => boolFlipBit ((parityList bits raw.1 y).getD p false)
  if lettersValid raw.1 y then
    signOf L (kz q (positions raw.2.2)) * tableProduct ckeys cvals raw.2.2 y *
      (signOf L (kz q (positions raw.2.1)) * tableProduct ckeys vals raw.2.1 y)
  else 0

/-- **The reader of the overlap integrand.** -/
def readProgram (L : ExactFieldPresentation) (R : ℕ) (keys : Fin S.types → List (List ℕ))
    (bits : Fin S.types → List Bool) (ckeys : Fin m → List (List ℕ)) (vals cvals : Fin m → List L.K) :
    Program (RawProductPair S m × List ℕ) L.K (prodBitEncoding (RB S m) NL)
      L.toValueCodecPresentation.bitEncoding :=
  let V := L.toValueCodecPresentation.bitEncoding
  let I := prodBitEncoding (RB S m) NL
  let mul := L.toValueCodecPresentation.multiplicationProgram
  let raw := projectFirst (RB S m) NL
  let word := projectSecond (RB S m) NL
  let u := (projectFirst (WB S) (prodBitEncoding (BL_labelledRead m) (BL_labelledRead m))).comp raw
  let A := (projectFirst (BL_labelledRead m) (BL_labelledRead m)).comp ((projectSecond (WB S) (prodBitEncoding (BL_labelledRead m) (BL_labelledRead m))).comp raw)
  let B := (projectSecond (BL_labelledRead m) (BL_labelledRead m)).comp ((projectSecond (WB S) (prodBitEncoding (BL_labelledRead m) (BL_labelledRead m))).comp raw)
  let y := (decodeProgram R keys).comp (u.fanout word)
  let valid := validProgram.comp (u.fanout y)
  let pb := (parityProgram bits).comp (u.fanout y)
  let signA := (inversionSignProgram L).comp ((kzEntriesProgram m).comp (A.fanout pb))
  let signB := (inversionSignProgram L).comp ((kzEntriesProgram m).comp (B.fanout pb))
  let prodA := (tableProductProgram L.toValueCodecPresentation ckeys vals).comp (A.fanout y)
  let prodB := (tableProductProgram L.toValueCodecPresentation ckeys cvals).comp (B.fanout y)
  let integrand := mul.comp ((mul.comp (signB.fanout prodB)).fanout (mul.comp (signA.fanout prodA)))
  (selectByBool V).comp (valid.fanout (integrand.fanout (constant I V 0)))

set_option backward.isDefEq.respectTransparency false in
/-- The read program outputs the read value of the coordinate word. -/
theorem readProgram_run (L : ExactFieldPresentation) (R : ℕ) (keys : Fin S.types → List (List ℕ))
    (bits : Fin S.types → List Bool) (ckeys : Fin m → List (List ℕ)) (vals cvals : Fin m → List L.K)
    (raw : RawProductPair S m) (word : List ℕ) :
    (readProgram L R keys bits ckeys vals cvals).run (raw, word) =
      readValue R keys bits ckeys vals cvals raw word := by
  obtain ⟨u, A, B⟩ := raw
  simp only [readProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectByBool_run, constant_run, decodeProgram_run, validProgram_run, parityProgram_run,
    kzEntriesProgram_run, kzEntries_eq_kzLetters, inversionSignProgram_kz, tableProductProgram_run]
  rfl

end Programs

end SymPlGH.Evaluation.Odd.Overlap
