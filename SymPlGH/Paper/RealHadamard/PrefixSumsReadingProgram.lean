module

public import SymPlGH.Paper.RealHadamard.PrefixSumsReadingValue
public import SymPlGH.Paper.RealHadamard.EulerRunProgram
public import SymPlGH.Complexity.Structured.FramedListEqual

/-!
# The reading imbalance in polynomial time

`readingValue` of `PrefixSumsReadingValue` as a structured program: the reading order and its
boundaries from the coded run, the blocks of the node, the colours of the read variables, and
one prefix-sum program call for each colour of the next variable. With `readingValue_eq` it
computes the signed imbalance of the free `H` sum at every node of the reading tree.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Paper.Example

noncomputable section

abbrev PrefixSumsReadingProgram.N := natBitEncoding
open PrefixSumsReadingProgram
abbrev B_prefixSumsReadingProgram := boolBitEncoding
abbrev PrefixSumsReadingProgram.Z := intBitEncoding
abbrev PrefixSumsReadingProgram.L {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev PrefixSumsReadingProgram.P {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
abbrev PrefixSumsReadingProgram.S := stepCodeEncoding
abbrev PrefixSumsReadingProgram.EL := L (P N N)

abbrev PrefixSumsReadingProgram.fstP {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (P A Bt)) : Program I α IE A := (projectFirst A Bt).comp p

abbrev PrefixSumsReadingProgram.sndP {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (P A Bt)) : Program I β IE Bt := (projectSecond A Bt).comp p

/-! ### Reversal and index ranges -/

theorem reverse_prefixBound {α : Type} (enc : BitEncoding α) :
    IntermediateStateSizeBound (L enc) enc (fun p : List α × α => p.2 :: p.1)
      (monomialMajorant 2 1) := by
  intro initial entries consumed remaining hsplit
  change (L enc).size (consumed.foldl (fun c x => x :: c) initial) ≤ _
  have hfold : ∀ (l : List α) (c : List α), l.foldl (fun c x => x :: c) c = l.reverse ++ c := by
    intro l
    induction l with
    | nil => intro c; rfl
    | cons x l ih => intro c; rw [List.foldl_cons, ih]; simp
  rw [hfold, monomialMajorant_eval, pow_one]
  have h1 := listBitEncoding_size_append enc consumed.reverse initial
  have h2 := listBitEncoding_size_reverse enc consumed
  have h3 : (L enc).size consumed ≤ (L enc).size entries := by
    rw [hsplit]
    have h4 := listBitEncoding_size_append enc consumed remaining
    have h5 : 2 ≤ (L enc).size remaining := by
      rw [listBitEncoding_size]
      cases remaining
      · simp [listEncodingTokenCount]
      · simp [listEncodingTokenCount]; omega
    simp only [L] at h4 h5 ⊢
    omega
  simp only [inputEncoding, prodBitEncoding_size, L] at h1 h2 h3 ⊢
  omega

/-- Prepend an entry to a list. -/
def prependProgram {α : Type} (enc : BitEncoding α) :
    Program (List α × α) (List α) (P (L enc) enc) (L enc) :=
  ((consFramedList enc).comp (swapProduct (L enc) enc)).transport (fun p => p.2 :: p.1) (by
    rintro ⟨l, x⟩
    simp [consFramedList_run, swapProduct_run])

/-- The reversal of a list. -/
def readingReverseProgram {α : Type} (enc : BitEncoding α) : Program (List α) (List α) (L enc)
    (L enc) :=
  ((threadedListFold (L enc) enc (prependProgram enc) 2 1
    (reverse_prefixBound enc)).comp
    ((constant (L enc) (L enc) []).fanout (Program.identity (L enc)))).transport
    List.reverse (by
      intro l
      simp only [Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
      change l.foldl (fun c x => x :: c) [] = l.reverse
      have hfold : ∀ (l : List α) (c : List α), l.foldl (fun c x => x :: c) c = l.reverse ++ c := by
        intro l
        induction l with
        | nil => intro c; rfl
        | cons x l ih => intro c; rw [List.foldl_cons, ih]; simp
      rw [hfold, List.append_nil])

@[simp] theorem readingReverseProgram_run {α : Type} (enc : BitEncoding α) (l : List α) :
    (readingReverseProgram enc).run l = l.reverse := rfl

/-- The indices `0, …, |l|-1` of a list. -/
def indexRangeProgram {α : Type} (enc : BitEncoding α) : Program (List α) (List ℕ) (L enc) (L N) :=
  ((mapFramedList (projectFirst N enc)).comp (enumerateFramedList enc)).transport
    (fun l => List.range l.length) (by
      intro l
      simp only [Program.comp_run, mapFramedList_run, enumerateFramedList_run]
      apply List.ext_getElem <;> simp)

@[simp] theorem indexRangeProgram_run {α : Type} (enc : BitEncoding α) (l : List α) :
    (indexRangeProgram enc).run l = List.range l.length := rfl

/-! ### The reading order and its boundaries -/

/-- The reading order from codes. -/
def codeOrderProgram : Program (List StepCode) (List ℕ) (L S) (L N) :=
  ((readingReverseProgram N).comp removedProgram).transport codeOrder (fun _ => rfl)

@[simp] theorem codeOrderProgram_run (codes : List StepCode) :
    codeOrderProgram.run codes = codeOrder codes := rfl

/-- The suffix length from codes. -/
def codeSuffixLenProgram : Program (ℕ × List StepCode) ℕ (P N (L S)) N :=
  ((lengthFramedList N).comp (removedProgram.comp (dropVariableFramedList S))).transport
    (fun p => codeSuffixLen p.2 p.1) (fun _ => rfl)

@[simp] theorem codeSuffixLenProgram_run (k : ℕ) (codes : List StepCode) :
    codeSuffixLenProgram.run (k, codes) = codeSuffixLen codes k := rfl

/-- The boundary test for one step index. -/
def boundaryTestProgram : Program (ℕ × (ℕ × List StepCode)) Bool (P N (P N (L S))) B_prefixSumsReadingProgram := by
  let IE := P N (P N (L S))
  let k : Program _ ℕ IE N := projectFirst _ _
  let p := fstP (projectSecond N (P N (L S)))
  let codes := sndP (projectSecond N (P N (L S)))
  exact ltProgram p (codeSuffixLenProgram.comp
    ((add.comp (k.fanout (constant IE N 1))).fanout codes))

@[simp] theorem boundaryTestProgram_run (k p : ℕ) (codes : List StepCode) :
    boundaryTestProgram.run (k, (p, codes)) = decide (p < codeSuffixLen codes (k + 1)) := by
  simp [boundaryTestProgram]

/-- The boundary of a position from codes. -/
def codeBoundaryProgram : Program (ℕ × List StepCode) ℕ (P N (L S)) N := by
  let IE := P N (L S)
  let codes : Program _ (List StepCode) IE (L S) := projectSecond _ _
  let range := (indexRangeProgram S).comp codes
  let attached := (attachRetainedToFramedList N IE).comp (range.fanout (Program.identity IE))
  exact ((lengthFramedList (P N IE)).comp ((filterFramedList boundaryTestProgram).comp
    attached)).transport (fun p => codeBoundary p.2 p.1) (by
      rintro ⟨p, codes⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectSecond_run,
        Program.identity_run, lengthFramedList_run, filterFramedList_run,
        attachRetainedToFramedList_run, indexRangeProgram_run, codeBoundary]
      rw [List.filter_map, List.length_map]
      simp [Function.comp_def])

@[simp] theorem codeBoundaryProgram_run (p : ℕ) (codes : List StepCode) :
    codeBoundaryProgram.run (p, codes) = codeBoundary codes p := rfl

/-- The unread variables of a position from codes. -/
def codeUnreadProgram : Program (ℕ × List StepCode) (List ℕ) (P N (L S)) (L N) := by
  let IE := P N (L S)
  let p : Program _ ℕ IE N := projectFirst _ _
  let codes : Program _ (List StepCode) IE (L S) := projectSecond _ _
  let len := codeSuffixLenProgram.comp (codeBoundaryProgram.fanout codes)
  let front := (takeFramedList N).comp (len.fanout (codeOrderProgram.comp codes))
  exact ((dropVariableFramedList N).comp ((add.comp (p.fanout (constant IE N 1))).fanout
    front)).transport (fun x => codeUnread x.2 x.1) (by
      rintro ⟨p, codes⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, constant_run, add_run, dropVariableFramedList_run,
        takeFramedList_run, codeSuffixLenProgram_run, codeBoundaryProgram_run,
        codeOrderProgram_run, codeUnread])

@[simp] theorem codeUnreadProgram_run (p : ℕ) (codes : List StepCode) :
    codeUnreadProgram.run (p, codes) = codeUnread codes p := rfl

/-! ### Blocks and their values -/

/-- All digit lists of length `b`. -/
def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | b + 1 => (allBits b).flatMap fun l => [false :: l, true :: l]

theorem mem_allBits : ∀ (b : ℕ) (l : List Bool), l.length = b → l ∈ allBits b
  | 0, [], _ => by simp [allBits]
  | b + 1, c :: l, h => by
    simp only [allBits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨l, mem_allBits b l (by simpa using h), ?_⟩
    cases c <;> simp

theorem bitsValue_lt : ∀ l : List Bool, bitsValue l < 2 ^ l.length
  | [] => by simp [bitsValue]
  | c :: l => by
    have := bitsValue_lt l
    simp only [bitsValue, List.length_cons, pow_succ]
    cases c <;> simp <;> omega

variable (b : ℕ) {q : ℕ}

/-- The value of a block of `b` digits, by table. -/
def bitsValueProgram : Program (List Bool) ℕ (L B_prefixSumsReadingProgram) N :=
  fixedFiniteValueTableProgram (L B_prefixSumsReadingProgram) N (allBits b) bitsValue 0

theorem bitsValueProgram_run (l : List Bool) (hl : l.length = b) :
    (bitsValueProgram b).run l = bitsValue l :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_allBits b l hl)

/-- The digits of a colour, by table. -/
def blockDigitsProgram (q : ℕ) : Program ℕ (List Bool) N (L B_prefixSumsReadingProgram) :=
  fixedFiniteValueTableProgram N (L B_prefixSumsReadingProgram) (List.range (q + 2 ^ b)) (digits b) []

theorem blockDigitsProgram_run (d : ℕ) (hd : d < q + 2 ^ b) :
    (blockDigitsProgram b q).run d = digits b d :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.mpr hd)

/-- The `i`-th block of a word. -/
def chunkProgram : Program (ℕ × List Bool) (List Bool) (P N (L B_prefixSumsReadingProgram)) (L B_prefixSumsReadingProgram) := by
  let i : Program _ ℕ (P N (L B_prefixSumsReadingProgram)) N := projectFirst _ _
  let u : Program _ (List Bool) (P N (L B_prefixSumsReadingProgram)) (L B_prefixSumsReadingProgram) := projectSecond _ _
  let start := multiplication.comp (i.fanout (constant _ N b))
  exact ((takeFramedList B_prefixSumsReadingProgram).comp ((constant _ N b).fanout
    ((dropVariableFramedList B_prefixSumsReadingProgram).comp (start.fanout u)))).transport
    (fun p => chunkOf b p.2 p.1) (by
      rintro ⟨i, u⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, constant_run, multiplication_run, takeFramedList_run,
        dropVariableFramedList_run, chunkOf])

@[simp] theorem chunkProgram_run (i : ℕ) (u : List Bool) :
    (chunkProgram b).run (i, u) = chunkOf b u i := rfl

theorem chunkOf_length {u : List Bool} {i : ℕ} (hi : i < u.length / b) :
    (chunkOf b u i).length = b := by
  have h : (i + 1) * b ≤ u.length :=
    (Nat.mul_le_mul_right b (by omega : i + 1 ≤ u.length / b)).trans (Nat.div_mul_le_self _ _)
  simp only [chunkOf, List.length_take, List.length_drop]
  rw [Nat.succ_mul] at h
  omega

/-- The block indices `0, …, |u|/b - 1`. -/
def blockRangeProgram : Program (List Bool) (List ℕ) (L B_prefixSumsReadingProgram) (L N) :=
  ((takeFramedList N).comp ((fstP (naturalDivMod.comp ((lengthFramedList B_prefixSumsReadingProgram).fanout
    (constant _ N b)))).fanout (indexRangeProgram B_prefixSumsReadingProgram))).transport
    (fun u => List.range (u.length / b)) (by
      intro u
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, naturalDivMod_run,
        lengthFramedList_run, constant_run, indexRangeProgram_run, takeFramedList_run,
        List.take_range]
      congr 1
      exact min_eq_left (Nat.div_le_self _ _))

@[simp] theorem blockRangeProgram_run (u : List Bool) :
    (blockRangeProgram b).run u = List.range (u.length / b) := rfl

/-- The value of one block of the word. -/
def blockValueProgram : Program (ℕ × List Bool) ℕ (P N (L B_prefixSumsReadingProgram)) N :=
  (bitsValueProgram b).comp (chunkProgram b)

/-- The values of the complete blocks. -/
def readValuesProgram : Program (List Bool) (List ℕ) (L B_prefixSumsReadingProgram) (L N) :=
  ((mapFramedList (blockValueProgram b)).comp ((attachRetainedToFramedList N (L B_prefixSumsReadingProgram)).comp
    ((blockRangeProgram b).fanout (Program.identity (L B_prefixSumsReadingProgram))))).transport (readValues b) (by
      intro u
      simp only [Program.comp_run, Program.fanout_run, Program.identity_run, mapFramedList_run,
        attachRetainedToFramedList_run, blockRangeProgram_run, List.map_map, readValues]
      refine List.map_congr_left fun i hi => ?_
      simp only [Function.comp, blockValueProgram, Program.comp_run, chunkProgram_run]
      exact bitsValueProgram_run b _ (chunkOf_length b (List.mem_range.mp hi)))

@[simp] theorem readValuesProgram_run (u : List Bool) :
    (readValuesProgram b).run u = readValues b u := rfl

/-- The validity test of one block. -/
def blockValidProgram (q : ℕ) : Program (ℕ × List Bool) Bool (P N (L B_prefixSumsReadingProgram)) B_prefixSumsReadingProgram := by
  let v := blockValueProgram b
  exact andProgram ((equalFramedLists B_prefixSumsReadingProgram).comp
      (((blockDigitsProgram b q).comp v).fanout (chunkProgram b)))
    (ltProgram v (constant _ N q))

/-- Every block is the code of a colour below `q`. -/
def readValidProgram (q : ℕ) : Program (List Bool) Bool (L B_prefixSumsReadingProgram) B_prefixSumsReadingProgram :=
  ((allProgram.comp (mapFramedList (blockValidProgram b q))).comp
    ((attachRetainedToFramedList N (L B_prefixSumsReadingProgram)).comp
      ((blockRangeProgram b).fanout (Program.identity (L B_prefixSumsReadingProgram))))).transport (readValid q b) (by
    intro u
    simp only [Program.comp_run, Program.fanout_run, Program.identity_run, mapFramedList_run,
      attachRetainedToFramedList_run, blockRangeProgram_run, List.map_map, allProgram_run,
          readValid]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
    simp only [List.forall_mem_map, Function.comp, List.mem_range]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have hlen := chunkOf_length b hi
    have hv : (blockValueProgram b).run (i, u) = bitsValue (chunkOf b u i) := by
      simp only [blockValueProgram, Program.comp_run, chunkProgram_run]
      exact bitsValueProgram_run b _ hlen
    have hlt : bitsValue (chunkOf b u i) < q + 2 ^ b := by
      have := bitsValue_lt (chunkOf b u i)
      rw [hlen] at this
      omega
    simp only [blockValidProgram, andProgram_run, ltProgram_run, Program.comp_run,
        Program.fanout_run,
      equalFramedLists_run, constant_run, hv, blockDigitsProgram_run b _ hlt, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, chunkProgram_run])

@[simp] theorem readValidProgram_run (u : List Bool) :
    (readValidProgram b q).run u = readValid q b u := rfl

/-! ### The prescribed colours -/

/-- One entry of `assignList`. -/
def assignEntryProgram : Program (ℕ × (List ℕ × (List ℕ × ℕ))) ℕ (P N (P (L N) (P (L N) N))) N := by
  let IE := P N (P (L N) (P (L N) N))
  let y : Program _ ℕ IE N := projectFirst _ _
  let ord := fstP (projectSecond N (P (L N) (P (L N) N)))
  let vals := fstP (sndP (projectSecond N (P (L N) (P (L N) N))))
  let d := sndP (sndP (projectSecond N (P (L N) (P (L N) N))))
  let idx := (firstIndexFramedList N).comp (y.fanout ord)
  let vl := (lengthFramedList N).comp vals
  let got := (selectFramedListGetD N 0).comp (idx.fanout vals)
  let inner := (selectByBool N).comp ((eqProgram idx vl).fanout (d.fanout (constant IE N 0)))
  exact ((selectByBool N).comp ((ltProgram idx vl).fanout (got.fanout inner))).transport
    (fun p => if p.2.1.idxOf p.1 < p.2.2.1.length then p.2.2.1.getD (p.2.1.idxOf p.1) 0
      else if p.2.1.idxOf p.1 = p.2.2.1.length then p.2.2.2 else 0) (by
      rintro ⟨y, ord, vals, d⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, selectByBool_run, ltProgram_run, eqProgram_run, firstIndexFramedList_run,
        lengthFramedList_run, selectFramedListGetD_run, constant_run,
        List.getD_eq_getElem?_getD]
      by_cases h1 : List.idxOf y ord < vals.length <;>
        by_cases h2 : List.idxOf y ord = vals.length <;> simp [h1, h2])

/-- The colours of a prefix as a program, the vertex count read off the shores. -/
def assignListProgram : Program (List Bool × (List ℕ × (List ℕ × ℕ))) (List ℕ)
    (P (L B_prefixSumsReadingProgram) (P (L N) (P (L N) N))) (L N) := by
  let IE := P (L B_prefixSumsReadingProgram) (P (L N) (P (L N) N))
  let range := (indexRangeProgram B_prefixSumsReadingProgram).comp (projectFirst (L B_prefixSumsReadingProgram) (P (L N) (P (L N) N)))
  let ctx := projectSecond (L B_prefixSumsReadingProgram) (P (L N) (P (L N) N))
  exact ((mapFramedList assignEntryProgram).comp ((attachRetainedToFramedList N _).comp
    (range.fanout ctx))).transport
    (fun p => assignList p.1.length p.2.1 p.2.2.1 p.2.2.2) (by
      rintro ⟨sides, ord, vals, d⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, mapFramedList_run, attachRetainedToFramedList_run,
        indexRangeProgram_run, List.map_map, assignList]
      rfl)

@[simp] theorem assignListProgram_run (sides : List Bool) (ord vals : List ℕ) (d : ℕ) :
    assignListProgram.run (sides, (ord, (vals, d))) = assignList sides.length ord vals d := rfl

/-! ### One prefix sum per colour of the next variable -/

/-- The data shared by the terms: the graph and the run, the boundary and the unread variables,
the reading order and the read values, and the digits of the next variable read so far. -/
abbrev TermContext := ((List (ℕ × ℕ) × List Bool) × List StepCode) ×
  ((ℕ × List ℕ) × ((List ℕ × List ℕ) × (ℕ × List Bool)))

abbrev TCE : BitEncoding TermContext :=
  P (P (P EL (L B_prefixSumsReadingProgram)) (L S)) (P (P N (L N)) (P (P (L N) (L N)) (P N (L B_prefixSumsReadingProgram))))

variable {H : Matrix (Fin q) (Fin q) ℤ}

/-- The term of one colour `d` of the next variable. -/
def termProgram (hH : IsRealHadamard H) : Program (ℕ × TermContext) ℤ (P N TCE) Z := by
  let IE := P N TCE
  let d : Program _ ℕ IE N := projectFirst _ _
  let c : Program _ TermContext IE TCE := projectSecond _ _
  let es := fstP (fstP c)
  let sides := sndP es
  let codes := sndP (fstP c)
  let k := fstP (fstP (sndP c))
  let unread := sndP (fstP (sndP c))
  let ord := fstP (fstP (sndP (sndP c)))
  let vals := sndP (fstP (sndP (sndP c)))
  let r := fstP (sndP (sndP (sndP c)))
  let rest := sndP (sndP (sndP (sndP c)))
  let col := assignListProgram.comp (sides.fanout (ord.fanout (vals.fanout d)))
  let value := (prefixSumProgram hH).comp (es.fanout (codes.fanout (k.fanout (col.fanout unread))))
  let ok := (equalFramedLists B_prefixSumsReadingProgram).comp (((takeFramedList B_prefixSumsReadingProgram).comp
    (r.fanout ((blockDigitsProgram b q).comp d))).fanout rest)
  exact (selectByBool Z).comp (ok.fanout (value.fanout (constant IE Z 0)))

theorem termProgram_run (hH : IsRealHadamard H) (d : ℕ) (hd : d < q) (c : TermContext) :
    (termProgram b hH).run (d, c) =
      if (digits b d).take c.2.2.2.1 = c.2.2.2.2 then
        codePrefixValue H c.1.1.1 c.1.1.2 c.1.2 c.2.1.1
          (assignList c.1.1.2.length c.2.2.1.1 c.2.2.1.2 d) c.2.1.2
      else 0 := by
  obtain ⟨⟨⟨edges, sides⟩, codes⟩, ⟨k, unread⟩, ⟨ord, vals⟩, r, rest⟩ := c
  simp +zetaDelta only [termProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, selectByBool_run, equalFramedLists_run, takeFramedList_run,
    blockDigitsProgram_run (q := q) b d (Nat.lt_of_lt_of_le hd (Nat.le_add_right q _)),
    constant_run, assignListProgram_run, prefixSumProgram_run, beq_iff_eq]

theorem ite_decide_true {α : Type} {p : Prop} [h : Decidable p] (a b : α) :
    (if @decide p h = true then a else b) = if p then a else b := by
  by_cases hp : p <;> simp [hp]

/-- **The reading value as a structured program.** -/
def readingValueProgram (hH : IsRealHadamard H) :
    Program ((List (ℕ × ℕ) × List Bool) × (List StepCode × List Bool)) ℤ
      (P (P EL (L B_prefixSumsReadingProgram)) (P (L S) (L B_prefixSumsReadingProgram))) Z := by
  let IE := P (P EL (L B_prefixSumsReadingProgram)) (P (L S) (L B_prefixSumsReadingProgram))
  let es : Program _ (List (ℕ × ℕ) × List Bool) IE (P EL (L B_prefixSumsReadingProgram)) := projectFirst _ _
  let sides := sndP es
  let codes := fstP (projectSecond (P EL (L B_prefixSumsReadingProgram)) (P (L S) (L B_prefixSumsReadingProgram)))
  let u := sndP (projectSecond (P EL (L B_prefixSumsReadingProgram)) (P (L S) (L B_prefixSumsReadingProgram)))
  let jr := naturalDivMod.comp (((lengthFramedList B_prefixSumsReadingProgram).comp u).fanout (constant IE N b))
  let j := fstP jr
  let r := sndP jr
  let ord := codeOrderProgram.comp codes
  let vals := (readValuesProgram b).comp u
  let k := codeBoundaryProgram.comp (j.fanout codes)
  let unread := codeUnreadProgram.comp (j.fanout codes)
  let rest := (dropVariableFramedList B_prefixSumsReadingProgram).comp
    ((multiplication.comp (j.fanout (constant IE N b))).fanout u)
  let ctx : Program _ TermContext IE TCE :=
    (es.fanout codes).fanout ((k.fanout unread).fanout ((ord.fanout vals).fanout (r.fanout rest)))
  let terms := (mapFramedList (termProgram b hH)).comp ((attachRetainedToFramedList N TCE).comp
    ((constant IE (L N) (List.range q)).fanout ctx))
  let nonleaf := integerListSum.comp terms
  let leafCol := assignListProgram.comp (sides.fanout (ord.fanout (vals.fanout (constant IE N 0))))
  let leaf := (prefixSumProgram hH).comp (es.fanout (codes.fanout ((constant IE N 0).fanout
    (leafCol.fanout (constant IE (L N) [])))))
  let inner := (selectByBool Z).comp ((ltProgram j ((lengthFramedList N).comp ord)).fanout
    (nonleaf.fanout leaf))
  exact ((selectByBool Z).comp (((readValidProgram b q).comp u).fanout
    (inner.fanout (constant IE Z 0)))).transport
    (fun x => readingValue H x.1.1 x.1.2 x.2.1 b x.2.2) (by
      rintro ⟨⟨edges, sides⟩, codes, u⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, selectByBool_run, readValidProgram_run,
        lengthFramedList_run, naturalDivMod_run, constant_run, codeOrderProgram_run,
        integerListSum_run, mapFramedList_run, attachRetainedToFramedList_run,
        prefixSumProgram_run, assignListProgram_run, readValuesProgram_run,
        codeBoundaryProgram_run, codeUnreadProgram_run, dropVariableFramedList_run,
        multiplication_run, List.map_map]
      unfold readingValue
      split_ifs
      all_goals first
        | rfl
        | (congr 1
           exact List.map_congr_left fun d hd => termProgram_run b hH d (List.mem_range.mp hd) _)
        | simp_all)

@[simp] theorem readingValueProgram_run (hH : IsRealHadamard H) (edges : List (ℕ × ℕ))
    (sides : List Bool) (codes : List StepCode) (u : List Bool) :
    (readingValueProgram b hH).run ((edges, sides), (codes, u)) =
      readingValue H edges sides codes b u := rfl

end

end SymPlGH.Paper.RealHadamard
