module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepSem
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintSize
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintRaw
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListEqual
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Option

/-!
# The programs of the coded parts and the instructions of the tree tests

Lemmas 12.7 and 12.8 and Theorem 15.20.

The codes read from the legs (`legCodesProgram`), the coded complete parts before a step (`partsProgram`), their
coded juxtaposition (`codedJoinProgram`) and the instructions of the record trees of the keep and kernel tests
(`keepInstrsProgram`, `sameInstrsProgram`) are structured programs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured TreePrint
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)
local notation "PE" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding natBitEncoding
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    (prodBitEncoding (optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding))) (optionBitEncoding (prodBitEncoding
        (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))))))

/-! ### Lists -/

/-- Indexing with default reads is zipping. -/
theorem mapIdx_take_eq_zip {α β : Type} (a : List α) (b : List β) (dflt : β) :
    (a.take b.length).mapIdx (fun i x => (x, b[i]?.getD dflt)) = a.zip b := by
  apply List.ext_getElem
  · simp only [List.length_mapIdx, List.length_take, List.length_zip]
    omega
  · intro i h1 h2
    simp only [List.getElem_mapIdx, List.getElem_take, List.getElem_zip]
    have : i < b.length := by simp [List.length_zip] at h2; omega
    simp [this]

/-- **The zip of two lists** as a program. -/
def zipExact {α β : Type} (ea : BitEncoding α) (eb : BitEncoding β) (dflt : β) :
    Program (List α × List β) (List (α × β)) (prodBitEncoding (listBitEncoding ea) (listBitEncoding eb))
      (listBitEncoding (prodBitEncoding ea eb)) :=
  ((zipFramedListsWithDefault ea eb dflt).comp (((takeFramedList ea).comp
    (((lengthFramedList eb).comp (projectSecond _ _)).fanout (projectFirst _ _))).fanout (projectSecond _ _))).transport
    (fun p => p.1.zip p.2) (by
      rintro ⟨a, b⟩
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, lengthFramedList_run,
        zipFramedListsWithDefault_run]
      rw [show (takeFramedList ea).run (b.length, a) = a.take b.length by simp [takeFramedList_run]]
      exact mapIdx_take_eq_zip a b dflt)

/-- Running `zipExact` zips the two lists. -/
@[simp] theorem zipExact_run {α β : Type} (ea : BitEncoding α) (eb : BitEncoding β) (dflt : β) (a : List α)
    (b : List β) : (zipExact ea eb dflt).run (a, b) = a.zip b := rfl

/-- Collecting options succeeds exactly when every option is filled. -/
theorem optAll_eq_ite {α : Type} (dflt : α) : ∀ l : List (Option α),
    optAll l = if l.all Option.isSome then some (l.map fun o => o.getD dflt) else none
  | [] => rfl
  | none :: l => by simp [optAll]
  | some a :: l => by
    rw [show optAll (some a :: l) = (optAll l).map (a :: ·) by
      simp only [optAll]; cases optAll l <;> rfl, optAll_eq_ite dflt l]
    by_cases h : l.all Option.isSome = true <;> simp [h]

/-- **All values of a list of options** as a program. -/
def optAllProgram {α : Type} (ea : BitEncoding α) (dflt : α) :
    Program (List (Option α)) (Option (List α)) (listBitEncoding (optionBitEncoding ea))
      (optionBitEncoding (listBitEncoding ea)) :=
  let ok := allBoolFramedListProgram.comp (mapFramedList (optionIsSome ea))
  let vals := mapFramedList (optionGetD ea dflt)
  ((selectByBool _).comp (ok.fanout (((optionSome (listBitEncoding ea)).comp vals).fanout
    (constant _ _ none)))).transport optAll (by
      intro l
      rw [optAll_eq_ite dflt l]
      have h1 : (optionIsSome ea).run = Option.isSome := funext fun o => optionIsSome_run ea o
      have h2 : (optionGetD ea dflt).run = fun o => o.getD dflt := funext fun o => optionGetD_run ea dflt o
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run, selectByBool_run,
        mapFramedList_run, h1, h2, ProductValues.allBool_map, optionSome_run, constant_run])

/-- Running `optAllProgram` collects the options. -/
@[simp] theorem optAllProgram_run {α : Type} (ea : BitEncoding α) (dflt : α) (l : List (Option α)) :
    (optAllProgram ea dflt).run l = optAll l := rfl

/-- The done items are the items whose finish is at most `J`. -/
theorem doneItems_eq_filter {α : Type} (J : ℕ) (items : List α) (fins : List ℕ) :
    doneItems J items fins =
      ((((items.zip fins).map fun x => (x, J)).filter fun y => decide (y.1.2 < y.2 + 1)).map fun y => y.1.1) := by
  unfold doneItems
  rw [List.filter_map, List.map_map]
  congr 1

/-- A transported program runs its function. -/
@[simp] theorem transport_run_eq {I O : Type} {IE : BitEncoding I} {OE : BitEncoding O} (P : Program I O IE OE)
    (f : I → O) (h : ∀ x, P.run x = f x) : (P.transport f h).run = f := rfl

/-- The test that an item is complete by a step, on the item, its completion step and the step. -/
def finKeepProgram {α : Type} (ea : BitEncoding α) :
    Program ((α × ℕ) × ℕ) Bool (prodBitEncoding (prodBitEncoding ea NB) NB) BB :=
  (lessThan.comp (((projectSecond ea NB).comp (projectFirst (prodBitEncoding ea NB) NB)).fanout
    (add.comp ((projectSecond (prodBitEncoding ea NB) NB).fanout (constant _ NB 1))))).transport
    (fun y => decide (y.1.2 < y.2 + 1)) (fun y => by simp [add_run])

/-- Running `finKeepProgram` tests whether the finish is at most the step. -/
@[simp] theorem finKeepProgram_run {α : Type} (ea : BitEncoding α) :
    (finKeepProgram ea).run = fun y => decide (y.1.2 < y.2 + 1) := rfl

/-- The item of an item with its completion step and the step. -/
def firstItemProgram {α : Type} (ea : BitEncoding α) :
    Program ((α × ℕ) × ℕ) α (prodBitEncoding (prodBitEncoding ea NB) NB) ea :=
  ((projectFirst ea NB).comp (projectFirst (prodBitEncoding ea NB) NB)).transport (fun y => y.1.1) fun _ => rfl

/-- Running `firstItemProgram` reads the item. -/
@[simp] theorem firstItemProgram_run {α : Type} (ea : BitEncoding α) : (firstItemProgram ea).run = fun y => y.1.1 := rfl

/-- **The items complete by a step** as a program, on the step, the items and their completion steps. -/
def doneItemsProgram {α : Type} (ea : BitEncoding α) :
    Program ((ℕ × List α) × List ℕ) (List α) (prodBitEncoding (prodBitEncoding NB (listBitEncoding ea)) NL)
      (listBitEncoding ea) :=
  ((mapFramedList (firstItemProgram ea)).comp ((filterFramedList (finKeepProgram ea)).comp
    ((attachRetainedToFramedList (prodBitEncoding ea NB) NB).comp
      (((zipExact ea NB 0).comp (((projectSecond NB (listBitEncoding ea)).comp (projectFirst _ _)).fanout
        (projectSecond _ _))).fanout ((projectFirst NB (listBitEncoding ea)).comp (projectFirst _ _)))))).transport
    (fun p => doneItems p.1.1 p.1.2 p.2) (by
      rintro ⟨⟨J, items⟩, fins⟩
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, zipExact_run,
        attachRetainedToFramedList_run, filterFramedList_run, mapFramedList_run, finKeepProgram_run, firstItemProgram_run]
      rw [doneItems_eq_filter])

/-- Running `doneItemsProgram` computes the done items. -/
@[simp] theorem doneItemsProgram_run {α : Type} (ea : BitEncoding α) (J : ℕ) (items : List α) (fins : List ℕ) :
    (doneItemsProgram ea).run ((J, items), fins) = doneItems J items fins := rfl

/-- **The tokens of a word with their labels** as a program, on the token word and the word of codes. -/
def labelledTokensProgram : Program (List ExprToken × List ℕ) (List (ExprToken × List ℕ))
    (prodBitEncoding tokensBits NL) (listBitEncoding TLB) :=
  ((zipExact TKB NL []).comp ((projectFirst tokensBits NL).fanout PostfixProgram.postLabelsProgram)).transport
    (fun p => p.1.zip (PostfixProgram.postLabelsProgram.run p)) fun _ => rfl

/-- Running `labelledTokensProgram` pairs the tokens with their post-order labels. -/
@[simp] theorem labelledTokensProgram_run (toks : List ExprToken) (codes : List ℕ) :
    labelledTokensProgram.run (toks, codes) = toks.zip (PostfixProgram.postLabelsProgram.run (toks, codes)) := rfl

/-- The coded tree of an entry of the printing stack. -/
def entryTreeProgram : Program PEntry (Option (List ℕ × List ℕ)) PE (optionBitEncoding AB) :=
  ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))).transport
    (fun E => E.2.2.2.1) fun _ => rfl

/-- Running `entryTreeProgram` reads the tree of an entry. -/
@[simp] theorem entryTreeProgram_run : entryTreeProgram.run = fun E => E.2.2.2.1 := rfl

/-- **The coded complete parts before a step** as a program, on the step, the token word, the completion steps of
its tokens and the word of codes. -/
def partsProgram {T : PTables} {M₀ B : ℕ} (hT : PTBound T M₀ B) :
    Program ((ℕ × List ExprToken) × (List ℕ × List ℕ)) (Option (List (List ℕ × List ℕ)))
      (prodBitEncoding (prodBitEncoding NB tokensBits) (prodBitEncoding NL NL))
      (optionBitEncoding (listBitEncoding AB)) :=
  ((optAllProgram AB ([], [])).comp ((mapFramedList entryTreeProgram).comp ((reverseFramedList PE).comp
    ((printFoldProgram hT).comp ((asFoldInput (listBitEncoding PE) TLB).comp
      ((constant _ (listBitEncoding PE) []).fanout ((doneItemsProgram TLB).comp
        ((((projectFirst NB tokensBits).comp (projectFirst _ _)).fanout
          (labelledTokensProgram.comp (((projectSecond NB tokensBits).comp (projectFirst _ _)).fanout
            ((projectSecond NL NL).comp (projectSecond _ _))))).fanout
          ((projectFirst NL NL).comp (projectSecond _ _)))))))))).transport
    (fun p => partsAt T p.1.2 p.2.1 p.2.2 p.1.1) (by
      rintro ⟨⟨Jv, tk⟩, fv, cv⟩
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
        doneItemsProgram_run, labelledTokensProgram_run, asFoldInput_run, printFoldProgram_run,
        reverseFramedList_run, mapFramedList_run, entryTreeProgram_run, optAllProgram_run]
      rfl)

/-- Running `partsProgram` computes the parts at a step. -/
@[simp] theorem partsProgram_run {T : PTables} {M₀ B : ℕ} (hT : PTBound T M₀ B) (J : ℕ) (toks : List ExprToken)
    (fins codes : List ℕ) : (partsProgram hT).run ((J, toks), (fins, codes)) = partsAt T toks fins codes J := rfl

/-- **The coded juxtaposition of coded parts** as a program. -/
def codedJoinProgram : Program (List (List ℕ × List ℕ)) (List ℕ) (listBitEncoding AB) NL :=
  let pairPart := ((consFramedList NB).comp ((constant AB NB 1).fanout (projectFirst NL NL))).transport
    (fun A : List ℕ × List ℕ => 1 :: A.1) (fun A => by simp)
  ((appendFramedList NB).comp (((flattenFramedList NB).comp (mapFramedList pairPart)).fanout
    (constant _ NL [3, 0]))).transport codedJoin (by
      intro Acs
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run, mapFramedList_run,
        transport_run_eq, flattenFramedList_run, appendFramedList_run, constant_run, codedJoin])

/-- Running `codedJoinProgram` computes the coded join. -/
@[simp] theorem codedJoinProgram_run (Acs : List (List ℕ × List ℕ)) : codedJoinProgram.run Acs = codedJoin Acs := rfl

/-! ### Functions of numbers constant from a bound on -/

/-- A number clamped at a bound. -/
def clampNat (N : ℕ) : Program ℕ ℕ NB NB :=
  ((selectByBool NB).comp ((lessThan.comp ((Program.identity NB).fanout (constant NB NB N))).fanout
    ((Program.identity NB).fanout (constant NB NB N)))).transport (fun n => if n < N then n else N) (fun n => by
      simp only [Program.comp_run, Program.fanout_run, Program.identity_run, constant_run, lessThan_run,
        selectByBool_run, decide_eq_true_eq])

/-- Running `clampNat N` clamps at `N`. -/
@[simp] theorem clampNat_run (N n : ℕ) : (clampNat N).run n = if n < N then n else N := rfl

/-- Decoding the clamped value gives the clamped value. -/
theorem toFinVal_clampNat (N n : ℕ) :
    (toFinVal (N + 1) (Nat.succ_pos N) (if n < N then n else N)).val = if n < N then n else N := by
  have h : (if n < N then n else N) < N + 1 := by split_ifs <;> omega
  unfold toFinVal
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- **A function of a number and a finite argument, constant in the number from a bound on**, as a program: a finite
table below the bound. -/
def tableBelow {α β : Type} [Fintype α] (ea : BitEncoding α) (eb : BitEncoding β) (N : ℕ) (f : ℕ → α → β)
    (hf : ∀ n a, N ≤ n → f n a = f N a) : Program (ℕ × α) β (prodBitEncoding NB ea) eb :=
  ((ofFiniteDomain (prodBitEncoding (finBitEncoding (N + 1)) ea) eb (fun p => f p.1.val p.2)).comp
    (((toFinProgram (N + 1) (Nat.succ_pos N)).comp ((clampNat N).comp (projectFirst NB ea))).fanout
      (projectSecond NB ea))).transport (fun p => f p.1 p.2) (by
      rintro ⟨n, a⟩
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ofFiniteDomain_run,
        toFinProgram_run, clampNat_run, toFinVal_clampNat]
      split_ifs with h
      · rfl
      · exact (hf n a (by omega)).symm)

/-- Running `tableBelow` reads the table. -/
@[simp] theorem tableBelow_run {α β : Type} [Fintype α] (ea : BitEncoding α) (eb : BitEncoding β) (N : ℕ)
    (f : ℕ → α → β) (hf : ∀ n a, N ≤ n → f n a = f N a) (n : ℕ) (a : α) :
    (tableBelow ea eb N f hf).run (n, a) = f n a := rfl

/-! ### The letter positions before the tokens of a coded tree -/

/-- The test of a leaf token of a letter position. -/
def isLetterTokProgram : Program ℕ Bool NB BB :=
  ((ofFiniteDomain (prodBitEncoding BB BB) BB (fun b => !b.1 && !b.2)).comp (parity.fanout (isNat 0 divTwo))).transport
    isLetterTok (fun t => by
      simp only [Program.comp_run, Program.fanout_run, ofFiniteDomain_run, parity_run, isNat_run, divTwo_run,
        isLetterTok]
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> by_cases h2 : t / 2 = 0 <;> simp [h, h2])

/-- Running `isLetterTokProgram` tests for a letter token. -/
@[simp] theorem isLetterTokProgram_run : isLetterTokProgram.run = isLetterTok := rfl

/-- Counting with offsets is indexing with the letter count of the prefix. -/
theorem withCounts_eq_mapIdx : ∀ (b : ℕ) (l : List ℕ),
    withCounts b l = l.mapIdx fun i t => (t, b + (l.take i).countP isLetterTok)
  | _, [] => rfl
  | b, t :: ts => by
    rw [withCounts, withCounts_eq_mapIdx _ ts, List.mapIdx_cons]
    simp only [List.take_zero, List.countP_nil, Nat.add_zero, List.take_succ_cons, List.countP_cons]
    congr 1
    congr 1
    funext i t'
    congr 1
    omega

/-- The token of an enumerated token of a word with the number of letter positions before it. -/
def countBeforeProgram : Program ((ℕ × ℕ) × List ℕ) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) NL)
    (prodBitEncoding NB NB) :=
  (((projectSecond NB NB).comp (projectFirst (prodBitEncoding NB NB) NL)).fanout
    ((lengthFramedList NB).comp ((filterFramedList isLetterTokProgram).comp ((takeFramedList NB).comp
      (((projectFirst NB NB).comp (projectFirst (prodBitEncoding NB NB) NL)).fanout
        (projectSecond (prodBitEncoding NB NB) NL)))))).transport
    (fun y => (y.1.2, (y.2.take y.1.1).countP isLetterTok)) (by
      rintro ⟨⟨i, t⟩, l⟩
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, takeFramedList_run,
        filterFramedList_run, isLetterTokProgram_run, lengthFramedList_run, List.countP_eq_length_filter])

/-- Running `countBeforeProgram` counts the earlier letter tokens. -/
@[simp] theorem countBeforeProgram_run : countBeforeProgram.run = fun y => (y.1.2, (y.2.take y.1.1).countP isLetterTok) := rfl

/-- **The tokens of a coded tree with the numbers of letter positions before them** as a program. -/
def withCountsProgram : Program (List ℕ) (List (ℕ × ℕ)) NL (listBitEncoding (prodBitEncoding NB NB)) :=
  ((mapFramedList countBeforeProgram).comp ((attachRetainedToFramedList (prodBitEncoding NB NB) NL).comp
    ((enumerateFramedList NB).fanout (Program.identity NL)))).transport (withCounts 0) (by
      intro l
      simp only [Program.comp_run, Program.fanout_run, Program.identity_run, enumerateFramedList_run,
        attachRetainedToFramedList_run, mapFramedList_run, countBeforeProgram_run, List.map_map]
      rw [withCounts_eq_mapIdx]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [List.getElem_mapIdx])

/-- Running `withCountsProgram` attaches letter counts. -/
@[simp] theorem withCountsProgram_run (l : List ℕ) : withCountsProgram.run l = withCounts 0 l := rfl

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (CL : RecordCodeLegs R laws q)

/-- **The codes read from the legs** as a program. -/
def legCodesProgram (hd : 0 < d) : Program (List (Fin (R.letters + 1)) × List (Fin q)) (List ℕ)
    (prodBitEncoding (listBitEncoding (finBitEncoding (R.letters + 1))) (listBitEncoding (finBitEncoding q))) NL :=
  ((mapFramedList (ofFiniteDomain (prodBitEncoding (optionBitEncoding (finBitEncoding d))
      (finBitEncoding (R.letters + 1))) NB (fun p => (p.1.getD (R.dfltCode code hd p.2)).val))).comp
    ((zipExact (optionBitEncoding (finBitEncoding d)) (finBitEncoding (R.letters + 1)) 0).comp
      ((R.foundCodesProgram code CL).fanout (projectFirst _ _)))).transport
    (fun p => (R.legCodes code CL hd p.1 p.2).map Fin.val) (by
      rintro ⟨ks, legs⟩
      simp [legCodes, foundCodesProgram_run, List.map_map, Function.comp_def])

/-- Running `legCodesProgram` computes the leg codes. -/
@[simp] theorem legCodesProgram_run (hd : 0 < d) (ks : List (Fin (R.letters + 1))) (legs : List (Fin q)) :
    (R.legCodesProgram laws code CL hd).run (ks, legs) = (R.legCodes code CL hd ks legs).map Fin.val := rfl

/-! ### The instructions of the keep test -/

/-- Tokens past the payload bound give no keep tokens. -/
theorem blockTokK_of_ge (pc : R.Perms → Fin d) {tok : ℕ} (h : 2 * (R.letters + 1 + 8 * R.dpayBound d) ≤ tok) :
    R.blockTokK laws pc tok = [] := by
  unfold blockTokK
  split_ifs <;> first | rfl | omega

/-- The instructions of a token of a coded tree in the keep test as a program. -/
def keepTokProgram : Program ℕ (List (FixedRecordInstruction (Fin R.choiceBound) (Fin (R.letters + 1))
    (Fin (8 * R.dpayBound d) ⊕ Fin 1) ((Fin (8 * R.dpayBound d) × Fin (R.bondB laws code + 1)) ⊕ Fin 1)))
    NB (listBitEncoding (R.keepInstrBits laws code)) :=
  ((tableBelow unitBitEncoding (listBitEncoding (R.keepInstrBits laws code)) (2 * (R.letters + 1 + 8 * R.dpayBound d))
    (fun t _ => R.blockTokK laws code t) (fun n _ hn => by
      simp only [R.blockTokK_of_ge laws code hn, R.blockTokK_of_ge laws code (le_refl _)])).comp
    ((Program.identity NB).fanout (constant NB unitBitEncoding ()))).transport (R.blockTokK laws code) fun _ => rfl

/-- Running `keepTokProgram` computes the keep tokens. -/
@[simp] theorem keepTokProgram_run : (R.keepTokProgram laws code).run = R.blockTokK laws code := rfl

/-- **The instructions of the keep test from a coded juxtaposition** as a program. -/
def keepInstrsProgram : Program (List ℕ) (List (FixedRecordInstruction (Fin R.choiceBound) (Fin (R.letters + 1))
    (Fin (8 * R.dpayBound d) ⊕ Fin 1) ((Fin (8 * R.dpayBound d) × Fin (R.bondB laws code + 1)) ⊕ Fin 1)))
    NL (listBitEncoding (R.keepInstrBits laws code)) :=
  ((appendFramedList (R.keepInstrBits laws code)).comp (((flattenFramedList (R.keepInstrBits laws code)).comp
    ((mapFramedList (R.keepTokProgram laws code)).comp (reverseFramedList NB))).fanout
    (constant NL (listBitEncoding (R.keepInstrBits laws code))
      [Sum.inr (Sum.inl (Sum.inr 0, R.closeChoices))]))).transport
    (R.keepInstrsC laws code) (by
      intro flat
      simp only [Program.comp_run, Program.fanout_run, reverseFramedList_run, mapFramedList_run, keepTokProgram_run,
        flattenFramedList_run, constant_run, appendFramedList_run, keepInstrsC, List.flatMap_def])

/-- Running `keepInstrsProgram` computes the keep instructions. -/
@[simp] theorem keepInstrsProgram_run (flat : List ℕ) :
    (R.keepInstrsProgram laws code).run flat = R.keepInstrsC laws code flat := rfl

/-! ### The instructions of the kernel test -/

/-- The instructions of a token of a coded tree in the kernel test with the role of a letter in the ladder. -/
def blockTokR (pc : R.Perms → Fin d) (f : Bool) (tok : ℕ) (r : Fin 3) : List (FixedRecordInstruction
    (Fin R.choiceBound) R.LfS ((Bool × Fin (8 * R.dpayBound d)) ⊕ Fin 2)
    (((Bool × Fin (8 * R.dpayBound d)) × Fin (R.bondB laws pc + 1)) ⊕ Fin 1)) :=
  if tok % 2 = 0 then
    if h : tok / 2 < R.letters + 1 then [Sum.inl ((f, ⟨tok / 2, h⟩, r), R.sameAllowed (f, ⟨tok / 2, h⟩, r))] else []
  else if h : tok / 2 < 8 * R.dpayBound d then
    DTree.nodeBlock (A := R.codedAlphabet2 laws pc) (U := Fin 2) (Bx := Fin 1) (B := R.bondB laws pc) R.choice0
      (f, ⟨tok / 2, h⟩) ((R.codedAlphabet2 laws pc).outputs (f, ⟨tok / 2, h⟩)).length
  else []

/-- The same-test tokens of a token use its role. -/
theorem blockTokS_eq (pc : R.Perms → Fin d) (f : Bool) (k : ℕ) (win : Bool) (tn : ℕ × ℕ) :
    R.blockTokS laws pc f k win tn = R.blockTokR laws pc f tn.1 ⟨roleOf k win tn.2, roleOf_lt k win tn.2⟩ := rfl

/-- Tokens past the payload bound give no role tokens. -/
theorem blockTokR_of_ge (pc : R.Perms → Fin d) (f : Bool) {tok : ℕ}
    (h : 2 * (R.letters + 1 + 8 * R.dpayBound d) ≤ tok) (r : Fin 3) : R.blockTokR laws pc f tok r = [] := by
  unfold blockTokR
  split_ifs <;> first | rfl | omega

/-- The role of a letter in the ladder from the comparisons of its count with the window. -/
def role3 (b : Bool × Bool × Bool) : Fin 3 := if b.1 then 0 else if b.2.1 && b.2.2 then 1 else 2

/-- The three-way role of a position is its role. -/
theorem role3_eq (k : ℕ) (win : Bool) (n : ℕ) :
    role3 (decide (n < k), decide (n = k), win) = ⟨roleOf k win n, roleOf_lt k win n⟩ := by
  apply Fin.ext
  by_cases h1 : n < k
  · simp [role3, roleOf, h1]
  · by_cases h2 : n = k <;> cases win <;> simp [role3, roleOf, h1, h2]

/-- The instructions of a token with its letter count in the kernel test, on the window, as a program. -/
def sameTokProgram (f : Bool) : Program ((ℕ × ℕ) × (ℕ × Bool)) (List (FixedRecordInstruction (Fin R.choiceBound)
    R.LfS ((Bool × Fin (8 * R.dpayBound d)) ⊕ Fin 2)
    (((Bool × Fin (8 * R.dpayBound d)) × Fin (R.bondB laws code + 1)) ⊕ Fin 1)))
    (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding NB BB)) (listBitEncoding (R.sameInstrBits laws code)) :=
  ((tableBelow (prodBitEncoding BB (prodBitEncoding BB BB)) (listBitEncoding (R.sameInstrBits laws code))
      (2 * (R.letters + 1 + 8 * R.dpayBound d)) (fun t b => R.blockTokR laws code f t (role3 b)) (fun n b hn => by
        simp only [R.blockTokR_of_ge laws code f hn, R.blockTokR_of_ge laws code f (le_refl _)])).comp
    (((projectFirst NB NB).comp (projectFirst (prodBitEncoding NB NB) (prodBitEncoding NB BB))).fanout
      ((lessThan.comp (((projectSecond NB NB).comp
        (projectFirst (prodBitEncoding NB NB) (prodBitEncoding NB BB))).fanout
        ((projectFirst NB BB).comp (projectSecond (prodBitEncoding NB NB) (prodBitEncoding NB BB))))).fanout
        ((equal.comp (((projectSecond NB NB).comp (projectFirst (prodBitEncoding NB NB) (prodBitEncoding NB BB))).fanout
          ((projectFirst NB BB).comp (projectSecond (prodBitEncoding NB NB) (prodBitEncoding NB BB))))).fanout
          ((projectSecond NB BB).comp (projectSecond (prodBitEncoding NB NB) (prodBitEncoding NB BB))))))).transport
    (fun y => R.blockTokS laws code f y.2.1 y.2.2 y.1) (by
      rintro ⟨⟨t, n⟩, k, win⟩
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, tableBelow_run,
        lessThan_run, equal_run]
      rw [role3_eq, blockTokS_eq])

/-- Running `sameTokProgram` computes the same-test tokens. -/
@[simp] theorem sameTokProgram_run (f : Bool) :
    (R.sameTokProgram laws code f).run = fun y => R.blockTokS laws code f y.2.1 y.2.2 y.1 := rfl

/-- The instructions of one coded juxtaposition in the kernel test with its closure, on the window, as a program. -/
def sameSideProgram (f : Bool) (cl : Fin 2) : Program ((ℕ × Bool) × List ℕ) (List (FixedRecordInstruction
    (Fin R.choiceBound) R.LfS ((Bool × Fin (8 * R.dpayBound d)) ⊕ Fin 2)
    (((Bool × Fin (8 * R.dpayBound d)) × Fin (R.bondB laws code + 1)) ⊕ Fin 1)))
    (prodBitEncoding (prodBitEncoding NB BB) NL) (listBitEncoding (R.sameInstrBits laws code)) :=
  ((appendFramedList (R.sameInstrBits laws code)).comp (((flattenFramedList (R.sameInstrBits laws code)).comp
    ((mapFramedList (R.sameTokProgram laws code f)).comp ((attachRetainedToFramedList (prodBitEncoding NB NB)
      (prodBitEncoding NB BB)).comp (((reverseFramedList (prodBitEncoding NB NB)).comp
        (withCountsProgram.comp (projectSecond (prodBitEncoding NB BB) NL))).fanout
        (projectFirst (prodBitEncoding NB BB) NL))))).fanout
    (constant _ (listBitEncoding (R.sameInstrBits laws code))
      [Sum.inr (Sum.inl (Sum.inr cl, R.colChoices))]))).transport
    (fun p => (withCounts 0 p.2).reverse.flatMap (R.blockTokS laws code f p.1.1 p.1.2) ++
      [Sum.inr (Sum.inl (Sum.inr cl, R.colChoices))]) (by
      rintro ⟨⟨k, win⟩, flat⟩
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, withCountsProgram_run,
        reverseFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, sameTokProgram_run,
        flattenFramedList_run, constant_run, appendFramedList_run, List.map_map, List.flatMap_def]
      rfl)

/-- Running `sameSideProgram` computes the side instructions. -/
@[simp] theorem sameSideProgram_run (f : Bool) (cl : Fin 2) (k : ℕ) (win : Bool) (flat : List ℕ) :
    (R.sameSideProgram laws code f cl).run ((k, win), flat) =
      (withCounts 0 flat).reverse.flatMap (R.blockTokS laws code f k win) ++
        [Sum.inr (Sum.inl (Sum.inr cl, R.colChoices))] := rfl

/-- **The instructions of the kernel test from two coded juxtapositions**, on the window, as a program. -/
def sameInstrsProgram : Program ((ℕ × Bool) × (List ℕ × List ℕ)) (List (FixedRecordInstruction (Fin R.choiceBound)
    R.LfS ((Bool × Fin (8 * R.dpayBound d)) ⊕ Fin 2)
    (((Bool × Fin (8 * R.dpayBound d)) × Fin (R.bondB laws code + 1)) ⊕ Fin 1)))
    (prodBitEncoding (prodBitEncoding NB BB) (prodBitEncoding NL NL)) (listBitEncoding (R.sameInstrBits laws code)) :=
  ((appendFramedList (R.sameInstrBits laws code)).comp (((appendFramedList (R.sameInstrBits laws code)).comp
    (((R.sameSideProgram laws code false 0).comp ((projectFirst (prodBitEncoding NB BB) (prodBitEncoding NL NL)).fanout
      ((projectFirst NL NL).comp (projectSecond (prodBitEncoding NB BB) (prodBitEncoding NL NL))))).fanout
      ((R.sameSideProgram laws code true 1).comp ((projectFirst (prodBitEncoding NB BB) (prodBitEncoding NL NL)).fanout
        ((projectSecond NL NL).comp (projectSecond (prodBitEncoding NB BB) (prodBitEncoding NL NL))))))).fanout
    (constant _ (listBitEncoding (R.sameInstrBits laws code)) [Sum.inr (Sum.inr (Sum.inr 0, [R.choice0]))]))).transport
    (fun p => R.sameInstrsC laws code p.1.1 p.1.2 p.2.1 p.2.2) (by
      rintro ⟨⟨k, win⟩, flat, flat'⟩
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, sameSideProgram_run,
        constant_run, appendFramedList_run]
      rfl)

/-- Running `sameInstrsProgram` computes the same-test instructions. -/
@[simp] theorem sameInstrsProgram_run (p : (ℕ × Bool) × (List ℕ × List ℕ)) :
    (R.sameInstrsProgram laws code).run p = R.sameInstrsC laws code p.1.1 p.1.2 p.2.1 p.2.2 := rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
