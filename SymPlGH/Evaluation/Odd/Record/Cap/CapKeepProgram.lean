module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestPrograms
public import SymPlGH.Evaluation.Odd.Record.OverlapGuard
public import SymPlGH.Evaluation.Summation.BlockPrograms
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Natural

/-!
# The program of the cap test

See Section 15.

The cap test in the fibre (`KeepFibre`) is decided by one program on the step `(j, x)` and the legs.

* The number of caps is read from the token word: the token word of a record expression ends with the identity of
  its cap system followed by one composition per cap and the final composition (`idxOf_false_compTokens`,
  `capStepsTokProgram`).
* The codes of the labels of a test are read from the legs: the blocks of the prefix are looked up, and the later
  labels are `1` (`testCodes`, `testCodesProgram`). Every block of the prefix is the block of a code exactly when the
  test has its labels, and then the codes are the codes of these labels (`testCodes_of_testLabels`,
  `exists_testLabels_of_testCodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators
open RecordDatum
open SymPlGH.Evaluation.Summation (blocksOf)

/-! ### The number of caps from the token word -/

/-- A composition token. -/
def isCompToken (t : ExprToken) : Bool := t.1 == 3

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The token word of a cap system ends with its final identity and one composition per cap.** -/
theorem tokens_capSystem {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∃ pre : List ExprToken, c.tokens = pre ++ [(1, [])] ++ List.replicate (R.capCount c) (3, []) := by
  induction hc with
  | done => exact ⟨[], rfl⟩
  | @cap l r k hk rest hrest ih =>
    obtain ⟨pre, hpre⟩ := ih
    refine ⟨(Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)).tokens ++ pre, ?_⟩
    show (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)).tokens ++ rest.tokens ++
        [(3, [])] = _
    rw [hpre]
    simp only [capCount, List.replicate_succ', List.append_assoc]

/-- **The trailing compositions of the token word of a record expression count its caps and the final one.** -/
theorem idxOf_false_compTokens {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) :
    (((Expr.comp m c).tokens.map isCompToken).reverse).idxOf false = R.capCount c + 1 := by
  obtain ⟨pre, hpre⟩ := R.tokens_capSystem hc
  show (((m.tokens ++ c.tokens ++ [(3, [])]).map isCompToken).reverse).idxOf false = _
  rw [hpre]
  have hrep : ∀ k : ℕ, (List.replicate k ((3 : ℕ), ([] : List ℕ))).map isCompToken = List.replicate k true :=
    fun k => by simp [List.map_replicate, isCompToken]
  simp only [List.map_append, hrep, List.reverse_append, List.reverse_replicate, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append]
  have h1 : isCompToken (1, []) = false := rfl
  have h3 : isCompToken (3, []) = true := rfl
  rw [h1, h3]
  have key : ∀ (k : ℕ) (l : List Bool), (List.replicate k true ++ false :: l).idxOf false = k := by
    intro k l
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  rw [← key (R.capCount c + 1) ((List.map isCompToken pre).reverse ++ (List.map isCompToken m.tokens).reverse)]
  congr 1
  simp [List.replicate_succ]

end RecordDatum

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

/-- The test of a composition token as a program. -/
def isCompTokProgram : Program ExprToken Bool (prodBitEncoding NB NL) BB :=
  equal.comp ((projectFirst NB NL).fanout (constant (prodBitEncoding NB NL) NB 3))

/-- The program recognising composition tokens computes it. -/
theorem isCompTokProgram_run (t : ExprToken) : isCompTokProgram.run t = isCompToken t := by
  change decide (t.1 = 3) = (t.1 == 3)
  cases h : t.1 == 3 <;> simp_all

/-- **The number of caps of a record expression from its token word.** -/
def capStepsTokProgram : Program (List ExprToken) ℕ (listBitEncoding (prodBitEncoding NB NL)) NB :=
  subtract.comp
    (((firstIndexFramedList BB).comp ((constant (listBitEncoding (prodBitEncoding NB NL)) BB false).fanout
      ((reverseFramedList BB).comp (mapFramedList isCompTokProgram)))).fanout
        (constant (listBitEncoding (prodBitEncoding NB NL)) NB 1))

/-- The program of the cap steps counts the trailing composition tokens. -/
theorem capStepsTokProgram_run_eq (toks : List ExprToken) :
    capStepsTokProgram.run toks = (toks.map isCompToken).reverse.idxOf false - 1 := by
  have h : capStepsTokProgram.run toks = subtract.run ((firstIndexFramedList BB).run
      (false, (reverseFramedList BB).run ((mapFramedList isCompTokProgram).run toks)), 1) := rfl
  rw [h, subtract_run, firstIndexFramedList_run, mapFramedList_run,
    List.map_congr_left fun t _ => isCompTokProgram_run t]
  rfl

/-- The program of the cap steps computes the number of cap steps. -/
theorem capStepsTokProgram_run {L : ExactFieldPresentation} (R : RecordDatum L) {w : List (Fin R.letters)}
    (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c) :
    capStepsTokProgram.run (Expr.comp m c).tokens = R.capCount c := by
  rw [capStepsTokProgram_run_eq, R.idxOf_false_compTokens m hc]
  omega

/-! ### The codes of the labels of a test from the legs -/

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The offsets of the nodes of a cap system**: six labels per cap. -/
theorem spineOffset_capSystem {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ n ≤ R.capCount c, R.spineOffset c n = 6 * n := by
  intro n hn
  induction n with
  | zero =>
    cases hc with
    | done => rfl
    | cap _ _ _ _ => rfl
  | succ n ih =>
    obtain ⟨-, hoff, -, -⟩ := R.capSystem_positions hc n (by omega)
    rw [hoff, ih (by omega)]
    ring

/-- **The labels of a cap system**: six per cap and the final identity. -/
theorem arity_capSystem {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    Expr.arity c = 6 * R.capCount c + 1 := by
  rw [R.arity_eq_spineOffset_capCount hc, R.spineOffset_capSystem hc _ le_rfl]

/-- **The prefix before the `n`-th cap** misses the six labels of each later cap. -/
theorem capPre_eq {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) {n : ℕ} (hn : n ≤ R.capCount c) :
    R.capPre (Expr.comp m c) n = Expr.arity (Expr.comp m c) - 6 * (R.capCount c - n) := by
  show 1 + Expr.arity m + R.spineOffset c n + 1 = 1 + Expr.arity m + Expr.arity c - 6 * (R.capCount c - n)
  rw [R.spineOffset_capSystem hc n hn, R.arity_capSystem hc]
  have : 6 * (R.capCount c - n) = 6 * R.capCount c - 6 * n := by
    rw [Nat.mul_sub]
  omega

variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) {laws : R.Laws}
  (CL : RecordCodeLegs R laws q)

/-- **The codes of the labels of a test** from the length `P` of the prefix, the kinds of the positions and the legs:
whether every block of the prefix is the block of a code, and the codes of the prefix followed by `code 1`. -/
def testCodes (P : ℕ) (ks : List (Fin (R.letters + 1))) (legs : List (Fin q)) : Bool × List (Fin d) :=
  (((Summation.foundCodes CL.kindWidth (CL.kindBlocks code) ks legs).take P).all Option.isSome,
    ((Summation.foundCodes CL.kindWidth (CL.kindBlocks code) ks legs).take P).map (fun o => o.getD (code 1)) ++
      List.replicate (ks.length - P) (code 1))

/-- The lookups of the blocks of the legs of a closed expression. -/
theorem foundCodes_legs (e : Expr R.signature [] []) (a : Fin (R.legArity laws CL e) → Fin q) :
    Summation.foundCodes CL.kindWidth (CL.kindBlocks code) (List.ofFn (Expr.kindAt e)) (List.ofFn a) =
      List.ofFn fun i => (Summation.blockLookupProgram CL.kindWidth (CL.kindBlocks code)).run
        (Expr.kindAt e i, List.ofFn (blocksOf (CL.termWidth e) a i)) :=
  Summation.foundCodes_ofFn CL.kindWidth (CL.kindBlocks code) (Expr.kindAt e) a

/-- A block of a code is found at that code. -/
theorem lookup_of_decode (κ : Fin (R.letters + 1)) {c : Fin d} {b : Fin (CL.kindWidth κ) → Fin q}
    (h : CL.kindBlocks code κ c = some b) :
    (Summation.blockLookupProgram CL.kindWidth (CL.kindBlocks code)).run (κ, List.ofFn b) = some c := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (Summation.blockLookup_isSome CL.kindWidth (CL.kindBlocks code) h)
  obtain ⟨b', hb', eb⟩ := Summation.decode_of_blockLookup CL.kindWidth (CL.kindBlocks code) hc'
  have hbb : b' = b := List.ofFn_injective eb
  subst hbb
  rw [hc', CL.atomBlock_injective code _ c' c b' hb' h]

/-- A found code decodes the block. -/
theorem decode_of_lookup (κ : Fin (R.letters + 1)) {c : Fin d} {b : Fin (CL.kindWidth κ) → Fin q}
    (h : (Summation.blockLookupProgram CL.kindWidth (CL.kindBlocks code)).run (κ, List.ofFn b) = some c) :
    CL.kindBlocks code κ c = some b := by
  obtain ⟨b', hb', eb⟩ := Summation.decode_of_blockLookup CL.kindWidth (CL.kindBlocks code) h
  have hbb : b' = b := List.ofFn_injective eb
  subst hbb
  exact hb'

/-- A code of a kind with a block fits its position. -/
theorem okKind_of_kindBlocks (valid : List ℕ) (rc : ℕ → ℕ) (hvalid : ∀ c : ℕ, c ∈ valid ↔ ∃ g : R.Perms, (code g).val = c)
    (hrc : ∀ a : Fin R.letters, rc a.val = R.readerCount a) (κ : Fin (R.letters + 1)) {c : Fin d}
    {b : Fin (CL.kindWidth κ) → Fin q} (h : CL.kindBlocks code κ c = some b) : okKind valid rc κ.val c.val = true := by
  unfold okKind
  cases κ using Fin.cases with
  | zero =>
    have h' : (Expr.decodePerm code c).map CL.resBlock = some b := h
    obtain ⟨g, hg, -⟩ := Option.map_eq_some_iff.mp h'
    simp only [Fin.val_zero, ↓reduceIte, decide_eq_true_eq]
    exact (hvalid _).mpr ⟨g, by rw [Expr.eq_of_decodePerm code hg]⟩
  | succ a =>
    have h' : (if hc : c.val < R.readerCount a then some (CL.rdBlock a ⟨c.val, hc⟩) else none) = some b := h
    have hc : c.val < R.readerCount a := by
      by_contra hn
      simp [hn] at h'
    simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hrc a, decide_eq_true_eq]
    exact hc

/-- **The codes of a test are the codes of its labels.** -/
theorem testCodes_of_testLabels {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) {n : ℕ} (hn : n ≤ R.capCount c)
    {a : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q} {ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)}
    (hℓ : R.testLabels code hr CL (Expr.comp m c) n a = some ℓ) :
    R.testCodes code CL (R.capPre (Expr.comp m c) n) (List.ofFn (Expr.kindAt (Expr.comp m c))) (List.ofFn a) =
      (true, Expr.encode code hr (Expr.comp m c) ℓ) := by
  obtain ⟨hdec, hsuf⟩ := R.testLabels_spec code hr CL hℓ
  have hP := VerificationData.capPre_le_arity m hc hn
  have hfound : ∀ (i : ℕ) (hi : i < Expr.arity (Expr.comp m c)), i < R.capPre (Expr.comp m c) n →
      (Summation.foundCodes CL.kindWidth (CL.kindBlocks code) (List.ofFn (Expr.kindAt (Expr.comp m c)))
        (List.ofFn a))[i]'(by rw [R.foundCodes_legs code CL]; simpa using hi) =
        some (Expr.codeTuple code hr _ ℓ ⟨i, hi⟩) := by
    intro i hi hp
    simp only [R.foundCodes_legs code CL, List.getElem_ofFn]
    exact R.lookup_of_decode code CL _ (hdec ⟨i, hi⟩ hp)
  have hlen : (Summation.foundCodes CL.kindWidth (CL.kindBlocks code) (List.ofFn (Expr.kindAt (Expr.comp m c)))
      (List.ofFn a)).length = Expr.arity (Expr.comp m c) := by
    rw [R.foundCodes_legs code CL, List.length_ofFn]
  have hencode : ∀ (i : ℕ) (hi : i < Expr.arity (Expr.comp m c)),
      Expr.codeTuple code hr _ ℓ ⟨i, hi⟩ = (Expr.encode code hr _ ℓ)[i]'(by rw [Expr.length_encode]; exact hi) :=
    fun i hi => rfl
  unfold testCodes
  refine Prod.ext ?_ ?_
  · dsimp only
    simp only [List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < R.capPre (Expr.comp m c) n := by simp at hi; omega
    simp only [List.getElem_take]
    rw [hfound i (by omega) hi']
    rfl
  · dsimp only
    apply List.ext_getElem
    · simp only [List.length_append, List.length_map, List.length_take, List.length_replicate, List.length_ofFn,
        hlen, Expr.length_encode]
      omega
    · intro i h1 h2
      have h2' : i < Expr.arity (Expr.comp m c) := by rw [Expr.length_encode] at h2; exact h2
      rw [← hencode i h2']
      by_cases hi : i < R.capPre (Expr.comp m c) n
      · rw [List.getElem_append_left (by simp [hlen]; omega)]
        simp only [List.getElem_map, List.getElem_take]
        rw [hfound i h2' hi, Option.getD_some]
      · rw [List.getElem_append_right (by simp [hlen]; omega), List.getElem_replicate]
        exact (hsuf ⟨i, h2'⟩ (by simp only; omega)).symm

/-- **A test whose prefix decodes has its labels.** -/
theorem exists_testLabels_of_testCodes {w : List (Fin R.letters)} (m : Expr R.signature [] w)
    {c : Expr R.signature w []} (hc : IsCapSystem c) {n : ℕ} (hn : n ≤ R.capCount c)
    {a : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q}
    (h : (R.testCodes code CL (R.capPre (Expr.comp m c) n) (List.ofFn (Expr.kindAt (Expr.comp m c)))
      (List.ofFn a)).1 = true) :
    ∃ ℓ, R.testLabels code hr CL (Expr.comp m c) n a = some ℓ := by
  classical
  have hP := VerificationData.capPre_le_arity m hc hn
  have hlen : (Summation.foundCodes CL.kindWidth (CL.kindBlocks code) (List.ofFn (Expr.kindAt (Expr.comp m c)))
      (List.ofFn a)).length = Expr.arity (Expr.comp m c) := by
    rw [R.foundCodes_legs code CL, List.length_ofFn]
  have hall : ∀ (i : ℕ) (hi : i < Expr.arity (Expr.comp m c)), i < R.capPre (Expr.comp m c) n →
      ∃ ci : Fin d, CL.termBlocks code _ ⟨i, hi⟩ ci = some (blocksOf (CL.termWidth _) a ⟨i, hi⟩) := by
    intro i hi hp
    unfold testCodes at h
    simp only [List.all_eq_true] at h
    have hmem := h _ (List.getElem_mem (show i < (List.take (R.capPre (Expr.comp m c) n)
      (Summation.foundCodes CL.kindWidth (CL.kindBlocks code) (List.ofFn (Expr.kindAt (Expr.comp m c)))
        (List.ofFn a))).length by simp [hlen]; omega))
    simp only [List.getElem_take] at hmem
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hmem
    simp only [R.foundCodes_legs code CL, List.getElem_ofFn] at hci
    exact ⟨ci, R.decode_of_lookup code CL _ hci⟩
  choose cf hcf using hall
  let valid : List ℕ := (Finset.univ : Finset R.Perms).toList.map fun g => (code g).val
  let rc : ℕ → ℕ := fun x => if hx : x < R.letters then R.readerCount ⟨x, hx⟩ else 0
  have hvalid : ∀ x : ℕ, x ∈ valid ↔ ∃ g : R.Perms, (code g).val = x := by
    intro x
    simp [valid]
  have hrc : ∀ x : Fin R.letters, rc x.val = R.readerCount x := fun x => by simp [rc, x.isLt]
  let cs : List (Fin d) := List.ofFn fun i : Fin (Expr.arity (Expr.comp m c)) =>
    if hp : i.val < R.capPre (Expr.comp m c) n then cf i.val i.isLt hp else code 1
  have hklen : (Expr.kindIdx (Expr.comp m c)).length = Expr.arity (Expr.comp m c) := Expr.length_kindIdx _
  have hck : checkK valid rc ((Expr.kindIdx (Expr.comp m c)).map Fin.val) (cs.map Fin.val) = true := by
    rw [checkK_iff]
    refine ⟨by simp [cs, hklen], fun i hi => ?_⟩
    have hi' : i < Expr.arity (Expr.comp m c) := by simpa [hklen] using hi
    have hK : ((Expr.kindIdx (Expr.comp m c)).map Fin.val)[i]'(by simpa using hi) =
        (Expr.kindAt (Expr.comp m c) ⟨i, hi'⟩).val := by
      simp only [List.getElem_map]
      rw [← List.getD_eq_getElem _ 0, kindAt_eq_getD]
    rw [hK]
    by_cases hp : i < R.capPre (Expr.comp m c) n
    · have hcs : (cs.map Fin.val)[i]'(by simpa [cs] using hi') = (cf i hi' hp).val := by
        simp [cs, hp]
      rw [hcs]
      exact R.okKind_of_kindBlocks code CL valid rc hvalid hrc _ (hcf i hi' hp)
    · have hcs : (cs.map Fin.val)[i]'(by simpa [cs] using hi') = (code 1).val := by
        simp [cs, hp]
      have hk0 := VerificationData.kind_after_capPre m hc n ⟨i, hi'⟩ (by simp only; omega)
      rw [hcs, hk0]
      unfold okKind
      simp only [Fin.val_zero, ↓reduceIte, decide_eq_true_eq]
      exact (hvalid _).mpr ⟨1, rfl⟩
  obtain ⟨ℓ1, hℓ1⟩ := eq_encode_of_checkK code hr valid rc hvalid hrc _ cs hck
  have hc1 : ∀ i : Fin (Expr.arity (Expr.comp m c)), Expr.codeTuple code hr _ ℓ1 i =
      if hp : i.val < R.capPre (Expr.comp m c) n then cf i.val i.isLt hp else code 1 := by
    intro i
    have := congrArg (fun l : List (Fin d) => l[i.val]?) hℓ1
    simp only [cs, List.getElem?_ofFn] at this
    rw [← R.getD_encode_eq_codeTuple code hr _ ℓ1 i, List.getD_eq_getElem?_getD, ← this]
    simp
  have hex : ∃ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c),
      (∀ i : Fin (Expr.arity (Expr.comp m c)), i.val < R.capPre (Expr.comp m c) n →
        CL.termBlocks code _ i (Expr.codeTuple code hr _ ℓ' i) = some (blocksOf (CL.termWidth _) a i)) ∧
      ∀ i : Fin (Expr.arity (Expr.comp m c)), R.capPre (Expr.comp m c) n ≤ i.val →
        Expr.codeTuple code hr _ ℓ' i = code 1 :=
    ⟨ℓ1, fun i hi => by rw [hc1 i]; simp only [hi, ↓reduceDIte]; exact hcf i.val i.isLt hi,
      fun i hi => by rw [hc1 i]; simp only [show ¬ i.val < R.capPre (Expr.comp m c) n by omega, ↓reduceDIte]⟩
  refine ⟨Classical.choose hex, ?_⟩
  unfold testLabels
  simp only [hex, ↓reduceDIte]

/-! ### The codes of a test as a program -/

local notation "KF" => finBitEncoding (R.letters + 1)
local notation "KB" => listBitEncoding (finBitEncoding (R.letters + 1))
local notation "RowQ" => listBitEncoding (finBitEncoding q)
local notation "FD" => finBitEncoding d
local notation "RowD" => listBitEncoding (finBitEncoding d)
local notation "OD" => optionBitEncoding (finBitEncoding d)

/-- The lookups of the blocks of the legs at the kinds of the positions, as a program. -/
def foundCodesProgram :
    Program (List (Fin (R.letters + 1)) × List (Fin q)) (List (Option (Fin d))) (prodBitEncoding KB RowQ)
      (listBitEncoding OD) :=
  let ks := projectFirst KB RowQ
  let lengths := (mapFramedList (ofFiniteDomain KF NB CL.kindWidth)).comp ks
  let blocks := (splitLengthsFramedList (finBitEncoding q)).comp (lengths.fanout (projectSecond KB RowQ))
  let pairs := (zipFramedListsWithDefault KF RowQ []).comp (ks.fanout blocks)
  (mapFramedList (Summation.blockLookupProgram CL.kindWidth (CL.kindBlocks code))).comp pairs

/-- The program of the found codes computes them. -/
theorem foundCodesProgram_run (ks : List (Fin (R.letters + 1))) (legs : List (Fin q)) :
    (R.foundCodesProgram code CL).run (ks, legs) =
      Summation.foundCodes CL.kindWidth (CL.kindBlocks code) ks legs := rfl

/-- **The codes of a test as a program** on the length of the prefix, the kinds of the positions and the legs. -/
def testCodesProgram :
    Program ((ℕ × List (Fin (R.letters + 1))) × List (Fin q)) (Bool × List (Fin d))
      (prodBitEncoding (prodBitEncoding NB KB) RowQ) (prodBitEncoding BB RowD) :=
  let P := (projectFirst NB KB).comp (projectFirst (prodBitEncoding NB KB) RowQ)
  let ks := (projectSecond NB KB).comp (projectFirst (prodBitEncoding NB KB) RowQ)
  let found := (R.foundCodesProgram code CL).comp (ks.fanout (projectSecond (prodBitEncoding NB KB) RowQ))
  let foundP := (takeFramedList OD).comp (P.fanout found)
  let ok := allBoolFramedListProgram.comp ((mapFramedList (ofFiniteDomain OD BB Option.isSome)).comp foundP)
  let pre := (mapFramedList (ofFiniteDomain OD FD fun o => o.getD (code 1))).comp foundP
  let suf := (mapFramedList (constant KF FD (code 1))).comp ((dropVariableFramedList KF).comp (P.fanout ks))
  ok.fanout ((appendFramedList FD).comp (pre.fanout suf))

/-- The program of the test codes computes them. -/
theorem testCodesProgram_run (P : ℕ) (ks : List (Fin (R.letters + 1))) (legs : List (Fin q)) :
    (R.testCodesProgram code CL).run ((P, ks), legs) = R.testCodes code CL P ks legs := by
  have h : (R.testCodesProgram code CL).run ((P, ks), legs) =
      (allBoolFramedListProgram.run
          (((Summation.foundCodes CL.kindWidth (CL.kindBlocks code) ks legs).take P).map Option.isSome),
        ((Summation.foundCodes CL.kindWidth (CL.kindBlocks code) ks legs).take P).map (fun o => o.getD (code 1)) ++
          (ks.drop P).map (fun _ => code 1)) := rfl
  rw [h, ProductValues.allBool_map]
  unfold testCodes
  rw [List.map_const', List.length_drop]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
