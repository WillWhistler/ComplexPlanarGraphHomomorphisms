module

public import SymPlGH.Evaluation.Odd.Record.TermTables
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# The tables of the input terms of the word nodes as a program

Lemma 14.36 (the support witness uses polynomially many
stored witnesses, by the count of Lemma 14.37), for the definitions `termDefs` of the tables of the input
terms of the word nodes (`TermTables`).

* `termNodeCode`, `termNodeBits`, `termEntryBits`: **the bit encoding of the entries of a term** (one code of a tag,
  two numbers and an orientation per node, the two lifts as elements of a finite group);
* `readingBaseProgram`, `readingPieceProgram`: **the piece of a reading at a value** as a program (`readingPieceProgram_run`), the fibres
  placed by the sums of the numbers of values of the earlier readings;
* `termDefProgram`, `termDefsP`: **the definitions of the tables of a term as a program** (`termDefsProgram_run`), from programs of
  the entries, of the readings and of the two bases. The condition of a key, the classes of the empty word, the slots
  of a literal letter carrying a block into a class, the numbers of the keys of the word tables at the members and the
  numbers of the keys of the two children of a concatenation are read off finite tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef foldDefBits foldDefsBits framePieceBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run
  natProgram natProgram_run natMulProgram natMulProgram_run takeP takeP_run entProgram entProgram_run inProgram inProgram_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run isNatProgram isNatProgram_run getDP getDP_run ltP ltP_run
  singleProgram singleProgram_run appP appP_run)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The encoding of the entries of a term -/

section Bits

/-- **The code of a node of a term**: a tag, two numbers and an orientation. -/
def termNodeCode {n : ℕ} : TermNode n → ℕ × ℕ × ℕ × Bool
  | .nil => (0, 0, 0, false)
  | .letter a k => (1, a, k, false)
  | .ref i k b => (2, i, k, b)
  | .cat x y => (3, x, y, false)

/-- The node of a code. -/
def termNodeDecode {n : ℕ} : ℕ × ℕ × ℕ × Bool → Option (TermNode n)
  | (0, _, _, _) => some .nil
  | (1, a, k, _) => if h : a < n then some (.letter ⟨a, h⟩ k) else none
  | (2, i, k, b) => some (.ref i k b)
  | (3, x, y, _) => some (.cat x y)
  | _ => none

/-- The bit encoding of the code of a node of a term. -/
abbrev termCodeBits : BitEncoding (ℕ × ℕ × ℕ × Bool) := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB))

/-- **The bit encoding of a node of a term.** -/
def termNodeBits (n : ℕ) : BitEncoding (TermNode n) where
  encode x := termCodeBits.encode (termNodeCode x)
  decode bits := (termCodeBits.decode bits).bind termNodeDecode
  decode_encode x := by
    rw [Computability.Encoding.decode_encode]
    rcases x with _ | ⟨a, k⟩ | ⟨i, k, b⟩ | ⟨x, y⟩ <;> simp [termNodeCode, termNodeDecode]

/-- **The bit encoding of an entry of a term**: its node and its two lifts. -/
abbrev termEntryBits {L : ExactFieldPresentation} (R : RecordDatum L) (H : Type) [Group H] [Fintype H] :
    BitEncoding (TermEntry R H) :=
  prodBitEncoding (termNodeBits R.letters) (prodBitEncoding (liftBits H) (liftBits H))

/-- Read a node of a term as its code (the same bits). -/
def termNodeCodeProgram (n : ℕ) : Program (TermNode n) (ℕ × ℕ × ℕ × Bool) (termNodeBits n) termCodeBits :=
  Structured.Program.ofEncodedWord termCodeBits (encodeAsBits (termNodeBits n)) termNodeCode fun _ => rfl

/-- Running the program `termNodeCodeProgram n` on `x` returns `termNodeCode x`. -/
@[simp] theorem termNodeCodeProgram_run {n : ℕ} (x : TermNode n) : (termNodeCodeProgram n).run x = termNodeCode x := rfl

end Bits

/-! ## The piece of a reading at a value -/

section Pieces

variable {J : Type} {eJ : BitEncoding J} {r : ℕ}

/-- The bit encoding of the readings of a fold. -/
abbrev readingsListBits (r : ℕ) : BitEncoding (List (ℕ × List (Fin r))) :=
  listBitEncoding (prodBitEncoding NB (listBitEncoding (finBitEncoding r)))

/-- **The position of the first fibre of the reading `k`**: after the domain, the empty union and the values of the
earlier readings. -/
def readingBaseProgram (rds : Program J (List (ℕ × List (Fin r))) eJ (readingsListBits r)) (k : Program J ℕ eJ NB) :
    Program J ℕ eJ NB :=
  addP (natProgram 2) (naturalListSum.comp ((mapFramedList ((lengthFramedList (finBitEncoding r)).comp
    (projectSecond NB (listBitEncoding (finBitEncoding r))))).comp (takeP k rds)))

/-- Running the program `readingBaseProgram rds k` on `x` returns `2 + (((rds.run x).take (k.run x)).map
fun lv => lv.2.length).sum`. -/
theorem readingBaseProgram_run (rds : Program J (List (ℕ × List (Fin r))) eJ (readingsListBits r)) (k : Program J ℕ eJ NB)
    (x : J) : (readingBaseProgram rds k).run x = 2 + (((rds.run x).take (k.run x)).map fun lv => lv.2.length).sum := by
  have hlen : ((lengthFramedList (finBitEncoding r)).comp (projectSecond NB (listBitEncoding (finBitEncoding r)))).run =
      fun lv => lv.2.length := funext fun lv => by simp [lengthFramedList_run]
  simp only [readingBaseProgram, addP_run, natProgram_run, Program.comp_run, naturalListSum_run, mapFramedList_run, takeP_run,
    hlen]

/-- The number of an element of `Fin r`. -/
def finValP (r : ℕ) : Program (Fin r) ℕ (finBitEncoding r) NB := ofFiniteDomain (finBitEncoding r) NB Fin.val

/-- Running the program `finValP r` on `a` returns `a.val`. -/
@[simp] theorem finValP_run (r : ℕ) (a : Fin r) : (finValP r).run a = a.val := by simp [finValP]

/-- The index of a value among the values of a list is the index of the element. -/
theorem idxOf_map_val (a : Fin r) : ∀ l : List (Fin r), (l.map Fin.val).idxOf a.val = l.idxOf a
  | [] => rfl
  | b :: l => by
      by_cases h : b = a
      · subst h
        simp
      · have h' : b.val ≠ a.val := fun e => h (Fin.ext e)
        rw [List.map_cons, List.idxOf_cons_ne _ h', List.idxOf_cons_ne _ h, idxOf_map_val a l]

/-- **The piece of the reading `k` at the value `v`** (`readingPiece`): the fibre at the position of the value after
the first fibre of the reading, or the empty union off its list of values. -/
def readingPieceProgram (rds : Program J (List (ℕ × List (Fin r))) eJ (readingsListBits r)) (k : Program J ℕ eJ NB)
    (v : Program J (Fin r) eJ (finBitEncoding r)) : Program J FramePiece eJ framePieceBits :=
  let vals : Program J (List (Fin r)) eJ (listBitEncoding (finBitEncoding r)) :=
    (projectSecond NB (listBitEncoding (finBitEncoding r))).comp (getDP k rds (0, []))
  let idx : Program J ℕ eJ NB := idxOfProgram ((finValP r).comp v) ((mapFramedList (finValP r)).comp vals)
  let piece (j : Program J ℕ eJ NB) : Program J FramePiece eJ framePieceBits :=
    (constant eJ (listBitEncoding NB) []).fanout (singleProgram j)
  ifProgram (ltP idx (lengthProgram vals)) (piece (addP (readingBaseProgram rds k) idx)) (piece (natProgram 1))

/-- Running the program `readingPieceProgram rds k v` on `x` returns `readingPiece (rds.run x) (k.run x)
(v.run x)`. -/
theorem readingPieceProgram_run (rds : Program J (List (ℕ × List (Fin r))) eJ (readingsListBits r)) (k : Program J ℕ eJ NB)
    (v : Program J (Fin r) eJ (finBitEncoding r)) (x : J) :
    (readingPieceProgram rds k v).run x = readingPiece (rds.run x) (k.run x) (v.run x) := by
  have hval : (finValP r).run = Fin.val := funext (finValP_run r)
  simp only [readingPieceProgram, ifProgram_run, ltP_run, idxOfProgram_run, Program.comp_run, hval, mapFramedList_run,
    projectSecond_run, getDP_run, lengthProgram_run, Program.fanout_run, constant_run, singleProgram_run, addP_run, natProgram_run,
    readingBaseProgram_run, idxOf_map_val, readingPiece, fibreIdx, List.idxOf_lt_length_iff, decide_eq_true_eq]

end Pieces

/-! ## The definitions of the tables of a term -/

section Defs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (ok : H → Fin M.blocks → Bool) {r : ℕ} (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)

/-- The key `(c, K)` of a number. -/
abbrev termKeyFin (j : Fin (M.blocks * VC.classes)) : Fin M.blocks × Fin VC.classes := finProdFinEquiv.symm j

/-- The bit encoding of the number of a key. -/
abbrev termKeyBits : BitEncoding (Fin (M.blocks * VC.classes)) := finBitEncoding (M.blocks * VC.classes)

/-- The condition of a right lift and the block of a key. -/
def termOkF (p : H × Fin (M.blocks * VC.classes)) : Bool := ok p.1 (termKeyFin VC p.2).1

/-- The block of a key has the class of the key at a left lift. -/
def termNilF (p : H × Fin (M.blocks * VC.classes)) : Bool :=
  decide (VC.classOf p.1 (termKeyFin VC p.2).1 = some (termKeyFin VC p.2).2)

/-- **The codes of the slots of a literal letter carrying the block of a key into its class** at a left lift. -/
def termLetterVals (a : Fin R.letters) (p : H × Fin (M.blocks * VC.classes)) : List (Fin r) :=
  ((List.finRange (R.readerCount a)).filter fun s =>
    (M.leftOf [⟨a, s⟩] (termKeyFin VC p.2).1).bind (VC.classOf p.1) = some (termKeyFin VC p.2).2).map
      fun s => slotVal ⟨a, s⟩

/-- The codes of the slots of the literal letter of a number (none for a number that is not a letter). -/
def termLetterF (p : ℕ × (H × Fin (M.blocks * VC.classes))) : List (Fin r) :=
  ((List.finRange R.letters).filter fun a => a.val = p.1).flatMap fun a => termLetterVals VC slotVal a p.2

omit [Fintype H] in
/-- Filtering the elements of `Fin m` with the value of `a` gives `[a]`. -/
theorem filter_finRange_val {m : ℕ} (a : Fin m) : (List.finRange m).filter (fun b => b.val = a.val) = [a] := by
  have e : (List.finRange m).filter (fun b => b.val = a.val) = (List.finRange m).filter (fun b => b = a) := by
    congr 1
  rw [e, List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange a)]
  rfl

omit [Fintype H] in
/-- The term letter table at the value of a letter is its term letter values. -/
theorem termLetterF_val (a : Fin R.letters) (p : H × Fin (M.blocks * VC.classes)) :
    termLetterF VC slotVal (a.val, p) = termLetterVals VC slotVal a p := by
  unfold termLetterF
  rw [filter_finRange_val, List.flatMap_singleton]

/-- **The codes of the members with the numbers of the keys of the word tables** at an orientation, a right lift and
the block and the class of a key. -/
def termRefF (p : Bool × (H × Fin (M.blocks * VC.classes))) : List (Fin r × ℕ) :=
  gs.map fun m =>
    (pairVal m, (tabKeyEquiv VC eH eG (p.1, p.2.1, m, (termKeyFin VC p.2.2).1, (termKeyFin VC p.2.2).2) : ℕ))

/-- **The numbers of the keys of the two children of a concatenation**, for every class at the cut. -/
def termCatF (j : Fin (M.blocks * VC.classes)) : List (ℕ × ℕ) :=
  (List.finRange VC.classes).map fun K' =>
    ((finProdFinEquiv ((termKeyFin VC j).1, K') : Fin (M.blocks * VC.classes)).val,
      (finProdFinEquiv ((VC.rep K').2, (termKeyFin VC j).2) : Fin (M.blocks * VC.classes)).val)

/-- The keys of the letter table: the letters, the lifts and the numbers of the keys. -/
def termLetterKeys : List (ℕ × (H × Fin (M.blocks * VC.classes))) :=
  (List.range R.letters).flatMap fun a => (Finset.univ : Finset H).toList.flatMap fun l =>
    (List.finRange (M.blocks * VC.classes)).map fun j => (a, (l, j))

/-- A key with a letter in range is a term letter key. -/
theorem mem_termLetterKeys {p : ℕ × (H × Fin (M.blocks * VC.classes))} (h : p.1 < R.letters) :
    p ∈ termLetterKeys VC (R := R) := by
  obtain ⟨a, l, j⟩ := p
  simp only [termLetterKeys, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_finRange, true_and,
    Finset.mem_toList, Finset.mem_univ]
  exact ⟨a, h, l, j, rfl⟩

variable {I : Type} {eI : BitEncoding I}
  (esP : Program I (List (TermEntry R H)) eI (listBitEncoding (termEntryBits R H)))
  (rdsProgram : Program I (List (ℕ × List (Fin r))) eI (readingsListBits r)) (BP L0P : Program I ℕ eI NB)

variable (eI) in
/-- The bit encoding of the input of a key of an entry: the number of the key, the entry and the input. -/
abbrev termKeyInBits : BitEncoding (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) :=
  prodBitEncoding (termKeyBits VC) (prodBitEncoding (termEntryBits R H) eI)

/-! ### The parts of the input of a key -/

/-- The number of the key. -/
def tkJ : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) (Fin (M.blocks * VC.classes))
    (termKeyInBits VC eI) (termKeyBits VC) := projectFirst _ _

/-- The input. -/
def tkX : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) I (termKeyInBits VC eI) eI :=
  (projectSecond (termEntryBits R H) eI).comp (projectSecond _ _)

/-- The right lift of the entry. -/
def tkRl : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) H (termKeyInBits VC eI) (liftBits H) :=
  (projectFirst (liftBits H) (liftBits H)).comp ((projectSecond (termNodeBits R.letters) _).comp
    ((projectFirst _ eI).comp (projectSecond _ _)))

/-- The left lift of the entry. -/
def tkLl : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) H (termKeyInBits VC eI) (liftBits H) :=
  (projectSecond (liftBits H) (liftBits H)).comp ((projectSecond (termNodeBits R.letters) _).comp
    ((projectFirst _ eI).comp (projectSecond _ _)))

/-- The code of the node of the entry. -/
def tkCode : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) (ℕ × ℕ × ℕ × Bool) (termKeyInBits VC eI)
    termCodeBits :=
  (termNodeCodeProgram R.letters).comp ((projectFirst (termNodeBits R.letters) _).comp
    ((projectFirst _ eI).comp (projectSecond _ _)))

/-- The tag of the node of the entry. -/
def tkTag : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) ℕ (termKeyInBits VC eI) NB :=
  (projectFirst NB _).comp (tkCode VC (eI := eI))

/-- The first number of the node of the entry. -/
def tkA₁ : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) ℕ (termKeyInBits VC eI) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp (tkCode VC (eI := eI)))

/-- The second number of the node of the entry. -/
def tkA₂ : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) ℕ (termKeyInBits VC eI) NB :=
  (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (tkCode VC (eI := eI))))

/-- The orientation of the node of the entry. -/
def tkB : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) Bool (termKeyInBits VC eI) BB :=
  (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (tkCode VC (eI := eI))))

section Parts

variable (j : Fin (M.blocks * VC.classes)) (e : TermEntry R H) (x : I)

/-- Running the program `tkJ VC` on `(j, (e, x))` returns `j`. -/
@[simp] theorem tkJ_run : (tkJ VC (eI := eI)).run (j, (e, x)) = j := rfl
/-- Running the program `tkX VC` on `(j, (e, x))` returns `x`. -/
@[simp] theorem tkX_run : (tkX VC (eI := eI)).run (j, (e, x)) = x := rfl
/-- Running the program `tkRl VC` on `(j, (e, x))` returns `e.2.1`. -/
@[simp] theorem tkRl_run : (tkRl VC (eI := eI)).run (j, (e, x)) = e.2.1 := rfl
/-- Running the program `tkLl VC` on `(j, (e, x))` returns `e.2.2`. -/
@[simp] theorem tkLl_run : (tkLl VC (eI := eI)).run (j, (e, x)) = e.2.2 := rfl
/-- Running the program `tkTag VC` on `(j, (e, x))` returns `(termNodeCode e.1).1`. -/
@[simp] theorem tkTag_run : (tkTag VC (eI := eI)).run (j, (e, x)) = (termNodeCode e.1).1 := rfl
/-- Running the program `tkA₁ VC` on `(j, (e, x))` returns `(termNodeCode e.1).2.1`. -/
@[simp] theorem tkA₁_run : (tkA₁ VC (eI := eI)).run (j, (e, x)) = (termNodeCode e.1).2.1 := rfl
/-- Running the program `tkA₂ VC` on `(j, (e, x))` returns `(termNodeCode e.1).2.2.1`. -/
@[simp] theorem tkA₂_run : (tkA₂ VC (eI := eI)).run (j, (e, x)) = (termNodeCode e.1).2.2.1 := rfl
/-- Running the program `tkB VC` on `(j, (e, x))` returns `(termNodeCode e.1).2.2.2`. -/
@[simp] theorem tkB_run : (tkB VC (eI := eI)).run (j, (e, x)) = (termNodeCode e.1).2.2.2 := rfl

end Parts

/-! ### The pieces by the kind of the node -/

/-- The pieces of the empty word. -/
def termNilPcsProgram : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) (List FramePiece) (termKeyInBits VC eI)
    (listBitEncoding framePieceBits) :=
  ifProgram ((ofFiniteDomain (prodBitEncoding (liftBits H) (termKeyBits VC)) BB (termNilF VC)).comp
      ((tkLl VC (eI := eI)).fanout (tkJ VC (eI := eI))))
    (constant _ _ [([], [0])]) (constant _ _ [])

/-- Running the empty pieces program returns the empty piece when the class matches. -/
theorem termNilPcsProgram_run (j : Fin (M.blocks * VC.classes)) (e : TermEntry R H) (x : I) :
    (termNilPcsProgram VC (eI := eI)).run (j, (e, x)) =
      if VC.classOf e.2.2 (termKeyFin VC j).1 = some (termKeyFin VC j).2 then [([], [0])] else [] := by
  simp only [termNilPcsProgram, ifProgram_run, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, tkLl_run, tkJ_run,
    constant_run, termNilF, decide_eq_true_eq]

/-- The pieces of a node of the program. -/
def termRefPcsProgram : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) (List FramePiece)
    (termKeyInBits VC eI) (listBitEncoding framePieceBits) :=
  mapWithProgram ((ofFiniteDomain (prodBitEncoding BB (prodBitEncoding (liftBits H) (termKeyBits VC)))
      (listBitEncoding (prodBitEncoding (finBitEncoding r) NB)) (termRefF VC eH eG gs pairVal)).comp
        ((tkB VC (eI := eI)).fanout ((tkRl VC (eI := eI)).fanout (tkJ VC (eI := eI)))))
    ((constant _ (listBitEncoding NB) []).fanout
      (appP ((projectSecond (listBitEncoding NB) (listBitEncoding NB)).comp
          (readingPieceProgram (inProgram (rdsProgram.comp (tkX VC (eI := eI)))) (inProgram (tkA₂ VC (eI := eI)))
            ((projectFirst (finBitEncoding r) NB).comp (entProgram _))))
        (singleProgram (addP (addP (inProgram (L0P.comp (tkX VC (eI := eI))))
            (natMulProgram (inProgram (tkA₁ VC (eI := eI))) (natProgram (tabWidth VC nH nG))))
          ((projectSecond (finBitEncoding r) NB).comp (entProgram _))))))

/-- Running the reference pieces program returns the reference pieces. -/
theorem termRefPcsProgram_run (j : Fin (M.blocks * VC.classes)) (e : TermEntry R H) (x : I) :
    (termRefPcsProgram VC eH eG gs pairVal rdsProgram L0P).run (j, (e, x)) =
      (termRefF VC eH eG gs pairVal ((termNodeCode e.1).2.2.2, (e.2.1, j))).map fun p =>
        (([] : List ℕ), (readingPiece (rdsProgram.run x) (termNodeCode e.1).2.2.1 p.1).2 ++
          [L0P.run x + (termNodeCode e.1).2.1 * tabWidth VC nH nG + p.2]) := by
  simp only [termRefPcsProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, tkB_run, tkRl_run,
    tkJ_run, constant_run, appP_run, projectFirst_run, projectSecond_run, readingPieceProgram_run, inProgram_run, tkX_run,
    tkA₂_run, entProgram_run, singleProgram_run, addP_run, natMulProgram_run, natProgram_run, tkA₁_run]

/-- The pieces of a concatenation. -/
def termCatPcsProgram : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) (List FramePiece)
    (termKeyInBits VC eI) (listBitEncoding framePieceBits) :=
  mapWithProgram ((ofFiniteDomain (termKeyBits VC) (listBitEncoding (prodBitEncoding NB NB)) (termCatF VC)).comp
      (tkJ VC (eI := eI)))
    ((constant _ (listBitEncoding NB) []).fanout
      (appP (singleProgram (addP (addP (inProgram (BP.comp (tkX VC (eI := eI))))
            (natMulProgram (inProgram (tkA₂ VC (eI := eI))) (natProgram (termWidth VC))))
          ((projectFirst NB NB).comp (entProgram _))))
        (singleProgram (addP (addP (inProgram (BP.comp (tkX VC (eI := eI))))
            (natMulProgram (inProgram (tkA₁ VC (eI := eI))) (natProgram (termWidth VC))))
          ((projectSecond NB NB).comp (entProgram _))))))

/-- Running the concatenation pieces program returns the concatenation pieces. -/
theorem termCatPcsProgram_run (j : Fin (M.blocks * VC.classes)) (e : TermEntry R H) (x : I) :
    (termCatPcsProgram VC BP).run (j, (e, x)) =
      (termCatF VC j).map fun p => (([] : List ℕ),
        [BP.run x + (termNodeCode e.1).2.2.1 * termWidth VC + p.1,
          BP.run x + (termNodeCode e.1).2.1 * termWidth VC + p.2]) := by
  simp only [termCatPcsProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, tkJ_run,
    constant_run, appP_run, singleProgram_run, addP_run, natMulProgram_run, natProgram_run, inProgram_run, tkX_run, tkA₂_run, tkA₁_run,
    projectFirst_run, projectSecond_run, entProgram_run, List.singleton_append]

variable [DecidableEq H]

/-- **The letter table** as a program, on the codes of the letters. -/
def termLetterProgram : Program (ℕ × (H × Fin (M.blocks * VC.classes))) (List (Fin r))
    (prodBitEncoding NB (prodBitEncoding (liftBits H) (termKeyBits VC))) (listBitEncoding (finBitEncoding r)) :=
  fixedFiniteValueTableProgram _ _ (termLetterKeys VC (R := R)) (termLetterF VC slotVal) []

/-- Running the program `termLetterProgram VC slotVal` on `p` returns `termLetterF VC slotVal p`. -/
theorem termLetterProgram_run (p : ℕ × (H × Fin (M.blocks * VC.classes))) :
    (termLetterProgram VC slotVal).run p = termLetterF VC slotVal p := by
  rw [termLetterProgram, fixedFiniteValueTableProgram_run]
  by_cases h : p.1 < R.letters
  · have hm := mem_termLetterKeys VC h
    rw [List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hm), Option.map_some,
      Option.getD_some, List.getElem_idxOf]
  · have hf : termLetterF VC slotVal p = [] := by
      unfold termLetterF
      rw [List.filter_eq_nil_iff.mpr fun a _ => by simp only [decide_eq_true_eq]; omega, List.flatMap_nil]
    rw [hf]
    cases hg : ((termLetterKeys VC (R := R)).map (termLetterF VC slotVal))[(termLetterKeys VC (R := R)).idxOf p]? with
    | none => rfl
    | some v =>
        exfalso
        have hlt : (termLetterKeys VC (R := R)).idxOf p < (termLetterKeys VC (R := R)).length := by
          have := (List.getElem?_eq_some_iff.mp hg).1
          simpa using this
        have hm := List.idxOf_lt_length_iff.mp hlt
        simp only [termLetterKeys, List.mem_flatMap, List.mem_range, List.mem_map] at hm
        obtain ⟨a, ha, l, -, j, -, rfl⟩ := hm
        exact h ha

/-- The pieces of a literal letter. -/
def termLetterPcsProgram : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) (List FramePiece)
    (termKeyInBits VC eI) (listBitEncoding framePieceBits) :=
  mapWithProgram ((termLetterProgram VC slotVal).comp ((tkA₁ VC (eI := eI)).fanout ((tkLl VC (eI := eI)).fanout
      (tkJ VC (eI := eI)))))
    (readingPieceProgram (inProgram (rdsProgram.comp (tkX VC (eI := eI)))) (inProgram (tkA₂ VC (eI := eI))) (entProgram (finBitEncoding r)))

/-- Running the letter pieces program returns the letter pieces. -/
theorem termLetterPcsProgram_run (j : Fin (M.blocks * VC.classes)) (e : TermEntry R H) (x : I) :
    (termLetterPcsProgram VC slotVal rdsProgram).run (j, (e, x)) =
      (termLetterF VC slotVal ((termNodeCode e.1).2.1, (e.2.2, j))).map
        (readingPiece (rdsProgram.run x) (termNodeCode e.1).2.2.1) := by
  simp only [termLetterPcsProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, termLetterProgram_run, tkA₁_run,
    tkLl_run, tkJ_run, readingPieceProgram_run, inProgram_run, tkX_run, tkA₂_run, entProgram_run]

/-- **The definition of the table of a key of an entry** as a program on `(number of the key, (entry, input))`. -/
def termDefProgram : Program (Fin (M.blocks * VC.classes) × (TermEntry R H × I)) (FoldDef r) (termKeyInBits VC eI)
    (foldDefBits r) :=
  (ifProgram ((ofFiniteDomain (prodBitEncoding (liftBits H) (termKeyBits VC)) BB (termOkF VC ok)).comp
      ((tkRl VC (eI := eI)).fanout (tkJ VC (eI := eI))))
    (ifProgram (isNatProgram (tkTag VC (eI := eI)) 0) (termNilPcsProgram VC (eI := eI))
      (ifProgram (isNatProgram (tkTag VC (eI := eI)) 1) (termLetterPcsProgram VC slotVal rdsProgram)
        (ifProgram (isNatProgram (tkTag VC (eI := eI)) 2) (termRefPcsProgram VC eH eG gs pairVal rdsProgram L0P) (termCatPcsProgram VC BP))))
    (constant _ _ [])).fanout (constant _ (optionBitEncoding (SymPlGH.Evaluation.Summation.fibreRefBits r)) none)

/-- **The program gives the definition of the table of the key of the entry.** -/
theorem termDefProgram_run (j : Fin (M.blocks * VC.classes)) (e : TermEntry R H) (x : I) :
    (termDefProgram VC eH eG ok gs slotVal pairVal rdsProgram BP L0P).run (j, (e, x)) =
      termDef VC eH eG (L0P.run x) (BP.run x) ok (rdsProgram.run x) gs slotVal pairVal e (termKeyFin VC j).1
        (termKeyFin VC j).2 := by
  obtain ⟨nd, rl, ll⟩ := e
  unfold termDef termPieces
  simp only [termDefProgram, Program.fanout_run, Program.comp_run, ifProgram_run, isNatProgram_run, ofFiniteDomain_run, constant_run,
    tkRl_run, tkJ_run, tkTag_run, termOkF]
  by_cases hok : ok rl (termKeyFin VC j).1 = true
  swap
  · simp only [hok, Bool.false_eq_true, ↓reduceIte]
  simp only [hok, ↓reduceIte, Prod.mk.injEq, and_true]
  rcases nd with _ | ⟨a, k⟩ | ⟨i, k, b⟩ | ⟨x', y⟩
  · rw [termNilPcsProgram_run]
    rfl
  · rw [termLetterPcsProgram_run]
    simp only [termNodeCode, Nat.one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
      termLetterF_val, termLetterVals, List.map_map]
    rfl
  · rw [termRefPcsProgram_run]
    simp only [termNodeCode, decide_true, ↓reduceIte, termRefF, List.map_map]
    rfl
  · rw [termCatPcsProgram_run]
    simp only [termNodeCode, termCatF, List.map_map]
    refine List.map_congr_left fun K' _ => ?_
    simp only [Function.comp_apply, termIdx]

/-- **The definitions of the tables of a term as a program** (Lemma 14.36), from programs of the entries,
of the readings and of the bases `B` of the definitions and `L0` of the word tables: for every entry in order, the
definitions of its keys in the order of their numbers. -/
def termDefsP : Program I (FoldDefs r) eI (foldDefsBits r) :=
  flatMapWithProgram esP (mapWithProgram (constant _ (listBitEncoding (termKeyBits VC)) (List.finRange (M.blocks * VC.classes)))
    (termDefProgram VC eH eG ok gs slotVal pairVal rdsProgram BP L0P))

/-- **The program computes the definitions of the tables of a term.** -/
theorem termDefsProgram_run (x : I) :
    (termDefsP VC eH eG ok gs slotVal pairVal esP rdsProgram BP L0P).run x =
      termDefs VC eH eG (L0P.run x) (BP.run x) ok (rdsProgram.run x) gs slotVal pairVal (esP.run x) := by
  simp only [termDefsP, flatMapWithProgram_run, mapWithProgram_run, constant_run, termDefProgram_run, termDefs]

end Defs

end SymPlGH.Record.Direct
