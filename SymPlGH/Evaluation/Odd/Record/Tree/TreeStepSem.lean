module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepDecode
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepCoded
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepFoldProgram
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSameRule
public import SymPlGH.Evaluation.Odd.Record.KindTokens
public import SymPlGH.Problem.Record.RecordFirstExtendible

/-!
# The keep and kernel tests of the tree steps from the token word and the legs

See Section 15.

From the token word of a record expression `m ; c` and tuples of legs, the keep test of a step (`keepSem`) reads the
entry of the stack reading of the steps, the codes of the legs, tests that every label read up to the step decodes,
prints the complete parts of the partial tree after the step and decides the support of the record tree of the keep
test of their coded juxtaposition; at the check at the root it compares the legs of the root label and of the top
labels with the blocks of `1` (`keepSem_iff`). The kernel test (`sameSem`) compares the blocks of the key positions of
the step, prints the complete parts at both tuples and decides the support of the record tree of the kernel test with
the window of the step (`sameSem_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Summation (blocksOf)

/-- The test without pins. -/
def noPin {Leaf Unary Binary Local : Type} : RecordStencilTag Leaf Unary Binary → Local → Fin 0 → Option Unit :=
  fun _ _ _ => none

/-- A pinned table supports the empty list exactly when some completion has a nonzero root message.
-/
theorem pinnedSupport_nil_iff {K Local Leaf Unary Binary : Type} [Field K] {width : ℕ}
    (tree : FixedRecordTree Local Leaf Unary Binary) (tables : FixedRecordTables K Local Leaf Unary Binary width)
    (root : (Fin width → K) →ₗ[K] K) :
    tree.PinnedSupport noPin tables root [] ↔ ∃ a : tree.Completion, root (tree.message tables a) ≠ 0 := by
  unfold FixedRecordTree.PinnedSupport
  simp [FixedRecordTree.SatisfiesCornerPins]

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-! ### Deciding the supports of the record trees -/

/-- The encoding of the instructions of the keep test. -/
abbrev keepInstrBits : BitEncoding (FixedRecordInstruction (Fin R.choiceBound) (Fin (R.letters + 1))
    (Fin (8 * R.dpayBound d) ⊕ Fin 1) ((Fin (8 * R.dpayBound d) × Fin (R.bondB laws code + 1)) ⊕ Fin 1)) :=
  fixedRecordInstructionBits (finBitEncoding R.choiceBound) (finBitEncoding (R.letters + 1))
    (sumBitEncoding (finBitEncoding (8 * R.dpayBound d)) (finBitEncoding 1))
    (sumBitEncoding (prodBitEncoding (finBitEncoding (8 * R.dpayBound d)) (finBitEncoding (R.bondB laws code + 1)))
      (finBitEncoding 1))

/-- The encoding of the instructions of the kernel test. -/
abbrev sameInstrBits : BitEncoding (FixedRecordInstruction (Fin R.choiceBound) R.LfS
    ((Bool × Fin (8 * R.dpayBound d)) ⊕ Fin 2) (((Bool × Fin (8 * R.dpayBound d)) × Fin (R.bondB laws code + 1)) ⊕
      Fin 1)) :=
  fixedRecordInstructionBits (finBitEncoding R.choiceBound)
    (prodBitEncoding boolBitEncoding (prodBitEncoding (finBitEncoding (R.letters + 1)) (finBitEncoding 3)))
    (sumBitEncoding (prodBitEncoding boolBitEncoding (finBitEncoding (8 * R.dpayBound d))) (finBitEncoding 2))
    (sumBitEncoding (prodBitEncoding (prodBitEncoding boolBitEncoding (finBitEncoding (8 * R.dpayBound d)))
      (finBitEncoding (R.bondB laws code + 1))) (finBitEncoding 1))

/-- **The support test of the record tree of the keep test.** -/
def keepSupported (i₀ : Fin (R.keepWidth laws code)) :
    Program (List (FixedRecordInstruction (Fin R.choiceBound) (Fin (R.letters + 1)) (Fin (8 * R.dpayBound d) ⊕ Fin 1)
        ((Fin (8 * R.dpayBound d) × Fin (R.bondB laws code + 1)) ⊕ Fin 1)) × List (CornerPin Unit)) Bool
      (prodBitEncoding (listBitEncoding (R.keepInstrBits laws code)) (listBitEncoding (cornerPinBits unitBitEncoding)))
      boolBitEncoding :=
  cornerPinsSupportedProgram noPin L unitBitEncoding (finBitEncoding R.choiceBound) (finBitEncoding (R.letters + 1))
    (sumBitEncoding (finBitEncoding (8 * R.dpayBound d)) (finBitEncoding 1))
    (sumBitEncoding (prodBitEncoding (finBitEncoding (8 * R.dpayBound d)) (finBitEncoding (R.bondB laws code + 1)))
      (finBitEncoding 1))
    (R.keepTables laws code i₀) (LinearMap.proj i₀)

/-- **The support test of the record tree of the kernel test.** -/
def sameSupported (i₀ : Fin (R.sameWidth laws code)) :
    Program (List (FixedRecordInstruction (Fin R.choiceBound) R.LfS ((Bool × Fin (8 * R.dpayBound d)) ⊕ Fin 2)
        (((Bool × Fin (8 * R.dpayBound d)) × Fin (R.bondB laws code + 1)) ⊕ Fin 1)) × List (CornerPin Unit)) Bool
      (prodBitEncoding (listBitEncoding (R.sameInstrBits laws code)) (listBitEncoding (cornerPinBits unitBitEncoding)))
      boolBitEncoding :=
  cornerPinsSupportedProgram noPin L unitBitEncoding (finBitEncoding R.choiceBound)
    (prodBitEncoding boolBitEncoding (prodBitEncoding (finBitEncoding (R.letters + 1)) (finBitEncoding 3)))
    (sumBitEncoding (prodBitEncoding boolBitEncoding (finBitEncoding (8 * R.dpayBound d))) (finBitEncoding 2))
    (sumBitEncoding (prodBitEncoding (prodBitEncoding boolBitEncoding (finBitEncoding (8 * R.dpayBound d)))
      (finBitEncoding (R.bondB laws code + 1))) (finBitEncoding 1))
    (R.sameTables laws code i₀) (LinearMap.proj i₀)

/-- A keep table is supported exactly when its message at the root is nonzero. -/
theorem keepSupported_iff (As : List (DTree (DNode R) × List (Option (Fin R.letters))))
    (hf : ∀ A ∈ As, R.TreeFacts laws A) (i₀ : Fin (R.keepWidth laws code)) :
    (R.keepSupported laws code i₀).run (R.keepInstrsC laws code (codedJoin (As.map (R.codeA code))), []) = true ↔
      ∃ a' : (R.keepTree laws code As).Completion,
        (R.keepTree laws code As).message (R.keepTables laws code i₀) a' i₀ ≠ 0 := by
  rw [R.keepInstrsC_eq laws code.injective As hf, keepSupported, cornerPinsSupportedProgram_true_iff,
    pinnedSupport_nil_iff]
  rfl

/-- A same table is supported exactly when its message at the root is nonzero. -/
theorem sameSupported_iff (As As' : List (DTree (DNode R) × List (Option (Fin R.letters))))
    (hf : ∀ A ∈ As, R.TreeFacts laws A) (hf' : ∀ A ∈ As', R.TreeFacts laws A) (k : ℕ) (win : Bool)
    (i₀ : Fin (R.sameWidth laws code)) :
    (R.sameSupported laws code i₀).run (R.sameInstrsC laws code k win (codedJoin (As.map (R.codeA code)))
        (codedJoin (As'.map (R.codeA code))), []) = true ↔
      ∃ a' : (R.sameTree laws code As As' k win).Completion,
        (R.sameTree laws code As As' k win).message (R.sameTables laws code i₀) a' i₀ ≠ 0 := by
  rw [R.sameInstrsC_eq laws code.injective As As' hf hf' k win, sameSupported, cornerPinsSupportedProgram_true_iff,
    pinnedSupport_nil_iff]
  rfl

/-! ### The keep test -/

/-- Every label first read up to step `j` is decoded from the legs. -/
def allDecodedSem (E : SEntry) (found : List (Option (Fin d))) (j : ℕ) : Bool :=
  (List.range found.length).all fun p => !decide ((readAt E p).1 ≤ j) || (found.getD p none).isSome

/-- The legs of the root label and of the top labels of `m` and `c` are the blocks of `1`. -/
def lastCheckSem (E : SEntry) (found : List (Option (Fin d))) : Bool :=
  [0, 1, 1 + seArity1 E].all fun p => decide (found.getD p none = some (code 1))

/-- **The keep test of a step from the token word and the legs.** -/
def keepSem (T : PTables) (hd : 0 < d) (i₀ : Fin (R.keepWidth laws code)) (toks : List ExprToken)
    (legs : List (Fin q)) (j : ℕ) : Bool :=
  if j + 1 < seSteps (seFoldProgram.run toks) then
    allDecodedSem (seFoldProgram.run toks)
        (Summation.foundCodes CL.kindWidth (CL.kindBlocks code) ((kindTokensProgram R.letters).run toks) legs) j &&
      (match partsAt T toks (seFins (seFoldProgram.run toks))
          ((R.legCodes code CL hd ((kindTokensProgram R.letters).run toks) legs).map Fin.val) (j + 1) with
        | some Acs => (R.keepSupported laws code i₀).run (R.keepInstrsC laws code (codedJoin Acs), [])
        | none => false)
  else R.lastCheckSem code (seFoldProgram.run toks)
    (Summation.foundCodes CL.kindWidth (CL.kindBlocks code) ((kindTokensProgram R.letters).run toks) legs)

/-- The found codes at the kind indices are the lookups. -/
theorem foundCodes_kindIdx (e : Expr R.signature [] []) (a : Fin (R.legArity laws CL e) → Fin q) :
    Summation.foundCodes CL.kindWidth (CL.kindBlocks code) (Expr.kindIdx e) (List.ofFn a) =
      List.ofFn (R.lookupAt code CL e a) := by
  rw [← Expr.ofFn_kindAt e, R.foundCodes_legs code CL]
  rfl

/-- Reading the found codes at `i` is the lookup at `i`. -/
theorem getD_foundCodes (e : Expr R.signature [] []) (a : Fin (R.legArity laws CL e) → Fin q)
    (i : Fin (Expr.arity e)) :
    (Summation.foundCodes CL.kindWidth (CL.kindBlocks code) (Expr.kindIdx e) (List.ofFn a)).getD i none =
      R.lookupAt code CL e a i := by
  rw [R.foundCodes_kindIdx laws code CL, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

/-- The lookup at `i` is `c` exactly when `c` is the block of the legs there. -/
theorem lookupAt_eq_some_iff (e : Expr R.signature [] []) (a : Fin (R.legArity laws CL e) → Fin q)
    (i : Fin (Expr.arity e)) (c : Fin d) :
    R.lookupAt code CL e a i = some c ↔ CL.termBlocks code e i c = some (blocksOf (CL.termWidth e) a i) :=
  ⟨fun h => R.decode_of_lookup code CL _ h, fun h => R.lookup_of_decode code CL _ h⟩

variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

open Bend in
/-- **The keep test from the token word and the legs** (Lemmas 12.7, 12.8, 15.23 and 15.24): on the
support before a step,
it passes exactly when the step passes. -/
theorem keepSem_iff {T : PTables} (hS : R.PSpec code T) (hd : 0 < d) (hm : IsFlatTreeState m) {j : ℕ}
    (hj : j < R.treeStepCount m + 1) (a : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    (ha : (R.treeRule code hr CL m c hm).M j a ≠ 0) (i₀ : Fin (R.keepWidth laws code)) :
    R.keepSem laws code CL T hd i₀ (Expr.comp m c).tokens (List.ofFn a) j = true ↔
      (R.treeRule code hr CL m c hm).pass j a := by
  have hE : seFoldProgram.run (Expr.comp m c).tokens = seOf (Expr.comp m c) := seFoldProgram_tokens _
  have hK : (kindTokensProgram R.letters).run (Expr.comp m c).tokens = Expr.kindIdx (Expr.comp m c) :=
    kindTokensProgram_tokens _
  have hS1 := R.seSteps_root m c
  have hlen : (Summation.foundCodes CL.kindWidth (CL.kindBlocks code) (Expr.kindIdx (Expr.comp m c))
      (List.ofFn a)).length = Expr.arity (Expr.comp m c) := by
    rw [R.foundCodes_kindIdx laws code CL, List.length_ofFn]
  unfold keepSem
  rw [hE, hK]
  rcases Nat.lt_or_ge j (R.treeStepCount m) with hjS | hjS
  · rw [ite_eq_left (by omega)]
    -- labels read from the legs
    obtain ⟨ℓ0, hℓ0, -, -⟩ := ((R.rootData code hr CL m c).mLoc_ne_zero_iff j a).mp ha
    obtain ⟨ℓ, henc, hagree⟩ := R.exists_labels_legCodes code hr CL hd _ a ⟨ℓ0⟩
    rw [Expr.ofFn_kindAt] at henc
    rw [← henc, R.partsAt_eq laws code hr m c hS hm (by omega) ℓ]
    by_cases hdec : allDecodedSem (seOf (Expr.comp m c)) (Summation.foundCodes CL.kindWidth (CL.kindBlocks code)
        (Expr.kindIdx (Expr.comp m c)) (List.ofFn a)) j = true
    · have hℓ : ∀ i, (R.rootData code hr CL m c).pre (j + 1) i →
          CL.termBlocks code _ i (Expr.codeTuple code hr _ ℓ i) = some (blocksOf (CL.termWidth _) a i) := by
        intro i hi
        rw [R.pre_iff_readAt code hr CL m c hm (by omega)] at hi
        unfold allDecodedSem at hdec
        rw [List.all_eq_true] at hdec
        have h1 := hdec i.val (List.mem_range.mpr (by rw [hlen]; exact i.isLt))
        rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
        rcases h1 with h1 | h1
        · exact absurd (by omega) h1
        · rw [R.getD_foundCodes laws code CL] at h1
          obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp h1
          exact hagree i ⟨c', (R.lookupAt_eq_some_iff laws code CL _ a i c').mp hc'⟩
      rw [hdec, Bool.true_and, R.treeRule_pass_iff code hr CL m c code.injective hm hjS a ha ℓ hℓ i₀]
      have hrep := R.codeRep_treePart laws hm (j + 1) (by omega) ℓ.2.1
      rcases ho : optAll (R.piecesT laws m ℓ.2.1 (j + 1)) with _ | As
      · simp
      · rw [ho] at hrep
        obtain ⟨hf, -, -⟩ := hrep
        simp only [Option.map_some, Option.some.injEq, exists_eq_left']
        exact R.keepSupported_iff laws code As hf i₀
    · rw [Bool.not_eq_true] at hdec
      rw [hdec, Bool.false_and, Bool.false_eq_true, false_iff]
      unfold allDecodedSem at hdec
      rw [List.all_eq_false] at hdec
      obtain ⟨p, hp, hp'⟩ := hdec
      rw [List.mem_range, hlen] at hp
      rw [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hp'
      obtain ⟨hp1, hp2⟩ := hp'
      have hnone : R.lookupAt code CL _ a ⟨p, hp⟩ = none := by
        rw [← R.getD_foundCodes laws code CL]
        simpa using hp2
      exact R.treeRule_not_pass code hr CL m c hm hjS a ha ⟨p, hp⟩
        ((R.pre_iff_readAt code hr CL m c hm (by omega) ⟨p, hp⟩).mpr (by simp only; omega))
        ((R.lookupAt_eq_none_iff code CL _ a ⟨p, hp⟩).mp hnone)
  · obtain rfl : j = R.treeStepCount m := by omega
    rw [ite_eq_right (by omega), R.treeRule_pass_last_iff code hr CL m c hm a ha]
    unfold lastCheckSem
    rw [R.seArity1_root m c]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    have hpos := R.arity_pos m
    have hpos' := R.arity_pos c
    have harity : Expr.arity (Expr.comp m c) = 1 + Expr.arity m + Expr.arity c := rfl
    have hg : ∀ (p : ℕ) (hp : p < Expr.arity (Expr.comp m c)),
        (Summation.foundCodes CL.kindWidth (CL.kindBlocks code) (Expr.kindIdx (Expr.comp m c))
          (List.ofFn a)).getD p none = some (code 1) ↔
          CL.termBlocks code _ ⟨p, hp⟩ (code 1) = some (blocksOf (CL.termWidth _) a ⟨p, hp⟩) := by
      intro p hp
      rw [show (Summation.foundCodes CL.kindWidth (CL.kindBlocks code) (Expr.kindIdx (Expr.comp m c))
          (List.ofFn a)).getD p none = R.lookupAt code CL _ a ⟨p, hp⟩ from R.getD_foundCodes laws code CL _ a ⟨p, hp⟩,
        R.lookupAt_eq_some_iff laws code CL]
    rw [hg 0 (by omega), hg 1 (by omega), hg (1 + Expr.arity m) (by omega)]
    constructor
    · rintro ⟨h0, h1, h2⟩ i hi
      rcases hi with hi | hi | hi
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]
        exact h0
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi]
        exact h1
      · rw [show i = ⟨1 + Expr.arity m, by omega⟩ from Fin.ext hi]
        exact h2
    · intro H
      exact ⟨H _ (Or.inl rfl), H _ (Or.inr (Or.inl rfl)), H _ (Or.inr (Or.inr rfl))⟩

/-! ### The kernel test -/

/-- The blocks of the legs at the positions of a list of kinds. -/
def blocksL (ks : List (Fin (R.letters + 1))) (legs : List (Fin q)) : List (List (Fin q)) :=
  (ks.map CL.kindWidth).splitLengths legs

/-- The leg blocks are the blocks of the legs at each position. -/
theorem blocksL_legs (e : Expr R.signature [] []) (a : Fin (R.legArity laws CL e) → Fin q) :
    R.blocksL laws CL (Expr.kindIdx e) (List.ofFn a) =
      List.ofFn fun p => List.ofFn (blocksOf (CL.termWidth e) a p) := by
  unfold blocksL
  rw [← Expr.ofFn_kindAt e]
  have lengths : (List.ofFn (Expr.kindAt e)).map CL.kindWidth =
      (List.ofFn fun p => List.ofFn (blocksOf (CL.termWidth e) a p)).map List.length := by
    simp only [List.map_ofFn, Function.comp_def, List.length_ofFn]
    rfl
  rw [lengths, Summation.ofFn_eq_flatten (fun p => CL.termWidth e p) a]
  exact Summation.splitLengths_flatten _

/-- Whether a position is a key position of a step, read from the entry. -/
def keyAt (E : SEntry) (j p : ℕ) : Bool :=
  if j + 1 < seSteps E then decide ((readAt E p).1 = j) || decide ((readAt E p).2 = j + 1)
  else decide (p = 0) || decide (p = 1) || decide (p = 1 + seArity1 E)

/-- The blocks of two tuples agree at the key positions of a step. -/
def keyEqSem (E : SEntry) (j : ℕ) (Ba Bb : List (List (Fin q))) : Bool :=
  (List.range Ba.length).all fun p => !keyAt E j p || decide (Ba.getD p [] = Bb.getD p [])

/-- **The kernel test of a step from the token word and two tuples of legs.** -/
def sameSem (T : PTables) (hd : 0 < d) (i₀ : Fin (R.sameWidth laws code)) (toks : List ExprToken)
    (la lb : List (Fin q)) (j : ℕ) : Bool :=
  keyEqSem (seFoldProgram.run toks) j (R.blocksL laws CL ((kindTokensProgram R.letters).run toks) la)
      (R.blocksL laws CL ((kindTokensProgram R.letters).run toks) lb) &&
    match partsAt T toks (seFins (seFoldProgram.run toks))
        ((R.legCodes code CL hd ((kindTokensProgram R.letters).run toks) la).map Fin.val) j,
      partsAt T toks (seFins (seFoldProgram.run toks))
        ((R.legCodes code CL hd ((kindTokensProgram R.letters).run toks) lb).map Fin.val) j with
    | some Acs, some Bcs => (R.sameSupported laws code i₀).run (R.sameInstrsC laws code
        (if j + 1 < seSteps (seFoldProgram.run toks) then (seWins (seFoldProgram.run toks)).getD j (0, false)
          else (0, false)).1
        (if j + 1 < seSteps (seFoldProgram.run toks) then (seWins (seFoldProgram.run toks)).getD j (0, false)
          else (0, false)).2 (codedJoin Acs) (codedJoin Bcs), [])
    | _, _ => false

open Bend in
/-- The key equality test holds exactly when the root keys agree. -/
theorem keyEqSem_iff (hm : IsFlatTreeState m) {j : ℕ} (hj : j < R.treeStepCount m + 1)
    (a b : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    keyEqSem (seOf (Expr.comp m c)) j (R.blocksL laws CL (Expr.kindIdx (Expr.comp m c)) (List.ofFn a))
        (R.blocksL laws CL (Expr.kindIdx (Expr.comp m c)) (List.ofFn b)) = true ↔
      R.rootKey CL m c j a = R.rootKey CL m c j b := by
  rw [R.rootKey_eq_iff CL m c j a b, R.blocksL_legs laws CL, R.blocksL_legs laws CL]
  unfold keyEqSem
  rw [List.all_eq_true, List.length_ofFn]
  have hkey : ∀ p : Fin (Expr.arity (Expr.comp m c)), keyAt (seOf (Expr.comp m c)) j p = true ↔
      R.RootKeyPos m c j p := by
    intro p
    unfold keyAt
    rw [R.seSteps_root m c]
    rcases Nat.lt_or_ge j (R.treeStepCount m) with hjS | hjS
    · rw [ite_eq_left (by omega), R.rootKeyPos_iff_readAt m c hm hjS p]
      simp
    · obtain rfl : j = R.treeStepCount m := by omega
      rw [ite_eq_right (by omega), R.rootKeyPos_last_iff m c p]
      simp [or_assoc]
  constructor
  · intro H p hp
    have h1 := H p.val (List.mem_range.mpr p.isLt)
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd ((hkey p).mpr hp) (by rw [h1]; exact Bool.false_ne_true)
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn, List.getElem?_ofFn] at h1
      simp only [p.isLt, dite_true, Option.getD_some] at h1
      exact List.ofFn_injective h1
  · intro H p hp
    rw [List.mem_range] at hp
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    by_cases hk : keyAt (seOf (Expr.comp m c)) j p = true
    · right
      have := H ⟨p, hp⟩ ((hkey ⟨p, hp⟩).mp hk)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn, List.getElem?_ofFn]
      simp only [hp, dite_true, Option.getD_some]
      rw [this]
    · left
      simpa using hk

open Bend in
/-- **The kernel test from the token word and two tuples of legs** (Lemmas 12.7, 12.8 and 15.23): on the support before
a step, it passes exactly when the kernel of the two tuples is nonzero. -/
theorem sameSem_iff {T : PTables} (hS : R.PSpec code T) (hd : 0 < d) (hm : IsFlatTreeState m) {j : ℕ}
    (hj : j < R.treeStepCount m + 1) (a b : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    (ha : (R.treeRule code hr CL m c hm).M j a ≠ 0) (hb : (R.treeRule code hr CL m c hm).M j b ≠ 0)
    (i₀ : Fin (R.sameWidth laws code)) :
    R.sameSem laws code CL T hd i₀ (Expr.comp m c).tokens (List.ofFn a) (List.ofFn b) j = true ↔
      ((R.treeRule code hr CL m c hm).M j a * (R.treeRule code hr CL m c hm).M j b).trace ≠ 0 := by
  have hE : seFoldProgram.run (Expr.comp m c).tokens = seOf (Expr.comp m c) := seFoldProgram_tokens _
  have hK : (kindTokensProgram R.letters).run (Expr.comp m c).tokens = Expr.kindIdx (Expr.comp m c) :=
    kindTokensProgram_tokens _
  have hS1 := R.seSteps_root m c
  -- labels read from the legs, agreeing with them on the positions read before the step
  have hlab : ∀ (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q),
      (R.treeRule code hr CL m c hm).M j t ≠ 0 →
      ∃ ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c),
        Expr.encode code hr _ ℓ = R.legCodes code CL hd (Expr.kindIdx (Expr.comp m c)) (List.ofFn t) ∧
        ∀ i, (R.rootData code hr CL m c).pre j i →
          CL.termBlocks code _ i (Expr.codeTuple code hr _ ℓ i) = some (blocksOf (CL.termWidth _) t i) := by
    intro t ht
    obtain ⟨ℓ0, hℓ0, -, -⟩ := ((R.rootData code hr CL m c).mLoc_ne_zero_iff j t).mp ht
    obtain ⟨-, hdec0, -⟩ := (R.rootData code hr CL m c).labels_spec hℓ0
    obtain ⟨ℓ, henc, hagree⟩ := R.exists_labels_legCodes code hr CL hd _ t ⟨ℓ0⟩
    rw [Expr.ofFn_kindAt] at henc
    exact ⟨ℓ, henc, fun i hi => hagree i ⟨_, hdec0 i hi⟩⟩
  obtain ⟨ℓa, hencA, hℓa⟩ := hlab a ha
  obtain ⟨ℓb, hencB, hℓb⟩ := hlab b hb
  -- the window of the step
  have hkw : (if j + 1 < seSteps (seOf (Expr.comp m c)) then (seWins (seOf (Expr.comp m c))).getD j (0, false)
      else (0, false)) = ((R.rootMove m c j).l.length, decide ((R.rootMove m c j).x ≠ [])) := by
    rw [hS1]
    rcases Nat.lt_or_ge j (R.treeStepCount m) with hjS | hjS
    · rw [ite_eq_left (by omega), List.getD_eq_getElem?_getD, R.seWins_root m c hm hjS]
      rfl
    · rw [ite_eq_right (by omega), R.rootMove_of_ge m c hjS]
      rfl
  unfold sameSem
  rw [hE, hK, hkw, ← hencA, ← hencB, R.partsAt_eq laws code hr m c hS hm (by omega) ℓa,
    R.partsAt_eq laws code hr m c hS hm (by omega) ℓb,
    R.treeRule_same_iff laws code hr CL m c code.injective hm (by omega) a b ℓa ℓb hℓa hℓb
      (decide ((R.rootMove m c j).x ≠ [])) (R.rootMove_x_length m c hm j) i₀,
    Bool.and_eq_true, R.keyEqSem_iff laws CL m c hm hj a b]
  refine and_congr Iff.rfl ?_
  have hrepA := R.codeRep_treePart laws hm j (by omega) ℓa.2.1
  have hrepB := R.codeRep_treePart laws hm j (by omega) ℓb.2.1
  rcases hoA : optAll (R.piecesT laws m ℓa.2.1 j) with _ | As
  · simp
  · rcases hoB : optAll (R.piecesT laws m ℓb.2.1 j) with _ | As'
    · simp
    · rw [hoA] at hrepA
      rw [hoB] at hrepB
      obtain ⟨hfA, -, -⟩ := hrepA
      obtain ⟨hfB, -, -⟩ := hrepB
      simp only [Option.map_some, Option.some.injEq, exists_and_left, exists_eq_left']
      exact R.sameSupported_iff laws code As As' hfA hfB _ _ i₀

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
