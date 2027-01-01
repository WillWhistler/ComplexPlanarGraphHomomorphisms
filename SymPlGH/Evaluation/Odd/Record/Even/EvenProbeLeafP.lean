module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLeafKey
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyedP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeHook

/-!
# The keyed handle of a leaf as a program

Lemma 14.37 (the transition tables: for every node of kind F, the value of its local multilinear map).

At the frame of a leaf of the probe evaluator, the keyed handle (`leafHK`) is a function of the shape key of the leaf,
the tuple of its variables, the turn slots of the oracle at its word nodes, the twist and its output selected word
(`leafKeyVal`, `leafHKw_eq_leafKeyVal`). The program reads all of them off the environment and the frame:

* the shape key: the tokens of the subterm at the frame with the addresses erased (`eraseTokProgram`) and the port words of
  its word nodes off the windows of the short port words (`tokWordsProgram`, `flatMap_tokWords`);
* the tuple of its variables, from the record at the frame;
* the first `KT + 1` slots of the oracle value at every word node (`oracleTurnsK_eq_flatMap`);
* the first `KO + 1` slots of its output selected word, which decide the handle when the output words of the leaves are
  at most `KO` long (`leafHKw_take`);

and reads the handle at that key in a fixed finite table over the keys of bounded size (`leafHPK`, `leafHPK_run_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits cportBits CompressedExpansion OExpr WordProgram Word DecoProgram
  eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB BB RB PB WInfo wIsB ifProgram ifProgram_run portBW portBWProgram portBWProgram_run
  windowsOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The port words of the tokens -/

section Words

/-- **The port words of a token**, read off the windows of the short port words: both port words of a table entry, the
port word of an identity, a cup or a cap. -/
def tokWords (KW : ℕ) (wins : List WInfo) (t : CToken) : List (Word × Word) :=
  if 2 ≤ t.1 ∧ t.1 ≤ 5 then
    [((portBW KW wins t.2.2.1).getD [], if t.1 = 2 then (portBW KW wins t.2.2.2).getD [] else [])]
  else []

/-- **The port words of the word nodes are read off the tokens and the windows** when they are short. -/
theorem flatMap_tokWords (KW : ℕ) (ws : WordProgram) : ∀ c : CExpr R.signature,
    (∀ p ∈ CExpr.portWords ws c, p.1.length ≤ KW ∧ p.2.length ≤ KW) →
      c.tokens.flatMap (tokWords KW (windowsOf KW ws)) = CExpr.portWords ws c
  | .table l s t, h => by
      have h' := h _ List.mem_cons_self
      simp only at h'
      simp [CExpr.tokens, tokWords, CExpr.portWords, SymPlGH.Record.Direct.CompileProg.portBW_eq, h'.1, h'.2]
  | .identity w, h => by
      have h' := h _ List.mem_cons_self
      simp only at h'
      simp [CExpr.tokens, tokWords, CExpr.portWords, SymPlGH.Record.Direct.CompileProg.portBW_eq, h'.1]
  | .cup w, h => by
      have h' := h _ List.mem_cons_self
      simp only at h'
      simp [CExpr.tokens, tokWords, CExpr.portWords, SymPlGH.Record.Direct.CompileProg.portBW_eq, h'.1]
  | .cap w, h => by
      have h' := h _ List.mem_cons_self
      simp only at h'
      simp [CExpr.tokens, tokWords, CExpr.portWords, SymPlGH.Record.Direct.CompileProg.portBW_eq, h'.1]
  | .occ _, _ => by simp [CExpr.tokens, tokWords, CExpr.portWords]
  | .read _, _ => by simp [CExpr.tokens, tokWords, CExpr.portWords]
  | .select ls, _ => by
      simp only [CExpr.tokens, List.flatMap_cons, CExpr.portWords]
      have h6 : tokWords KW (windowsOf KW ws) (6, 0, (0, false), (0, false)) = [] := by simp [tokWords]
      rw [h6, List.nil_append, List.flatMap_map]
      exact List.flatMap_eq_nil_iff.mpr fun a _ => by simp [tokWords]
  | .comp f g, h => by
      have hf : ∀ p ∈ CExpr.portWords ws f, p.1.length ≤ KW ∧ p.2.length ≤ KW :=
        fun p hp => h p (List.mem_append_left _ hp)
      have hg : ∀ p ∈ CExpr.portWords ws g, p.1.length ≤ KW ∧ p.2.length ≤ KW :=
        fun p hp => h p (List.mem_append_right _ hp)
      simp only [CExpr.tokens, List.flatMap_append, flatMap_tokWords KW ws f hf, flatMap_tokWords KW ws g hg,
        CExpr.portWords]
      simp [tokWords, SymPlGH.Record.Direct.compTok]
  | .tensor f g, h => by
      have hf : ∀ p ∈ CExpr.portWords ws f, p.1.length ≤ KW ∧ p.2.length ≤ KW :=
        fun p hp => h p (List.mem_append_left _ hp)
      have hg : ∀ p ∈ CExpr.portWords ws g, p.1.length ≤ KW ∧ p.2.length ≤ KW :=
        fun p hp => h p (List.mem_append_right _ hp)
      simp only [CExpr.tokens, List.flatMap_append, flatMap_tokWords KW ws f hf, flatMap_tokWords KW ws g hg,
        CExpr.portWords]
      simp [tokWords, SymPlGH.Record.Direct.tensTok]

/-- **Whether the port words of a token are short**: at a word node, its port words have windows. -/
def tokShort (KW : ℕ) (wins : List WInfo) (t : CToken) : Bool :=
  if 2 ≤ t.1 ∧ t.1 ≤ 5 then
    (portBW KW wins t.2.2.1).isSome && if t.1 = 2 then (portBW KW wins t.2.2.2).isSome else true
  else true

/-- **The tokens are short exactly when the port words of the word nodes are.** -/
theorem tokShort_iff (KW : ℕ) (ws : WordProgram) : ∀ c : CExpr R.signature,
    (∀ t ∈ c.tokens, tokShort KW (windowsOf KW ws) t = true) ↔
      ∀ p ∈ CExpr.portWords ws c, p.1.length ≤ KW ∧ p.2.length ≤ KW
  | .table _ _ _ => by simp [CExpr.tokens, tokShort, CExpr.portWords, SymPlGH.Record.Direct.CompileProg.portBW_eq]
  | .identity _ => by simp [CExpr.tokens, tokShort, CExpr.portWords, SymPlGH.Record.Direct.CompileProg.portBW_eq]
  | .cup _ => by simp [CExpr.tokens, tokShort, CExpr.portWords, SymPlGH.Record.Direct.CompileProg.portBW_eq]
  | .cap _ => by simp [CExpr.tokens, tokShort, CExpr.portWords, SymPlGH.Record.Direct.CompileProg.portBW_eq]
  | .occ _ => by simp [CExpr.tokens, tokShort, CExpr.portWords]
  | .read _ => by simp [CExpr.tokens, tokShort, CExpr.portWords]
  | .select _ => by simp [CExpr.tokens, tokShort, CExpr.portWords]
  | .comp f g => by
      simp only [CExpr.tokens, List.forall_mem_append, List.forall_mem_singleton, CExpr.portWords,
        tokShort_iff KW ws f, tokShort_iff KW ws g]
      simp [tokShort]
  | .tensor f g => by
      simp only [CExpr.tokens, List.forall_mem_append, List.forall_mem_singleton, CExpr.portWords,
        tokShort_iff KW ws f, tokShort_iff KW ws g]
      simp [tokShort]

end Words

/-! ## The output selected word of a leaf -/

/-- The entry of least weight among all entries: the column of a leaf without an expansion. -/
def leafNone (P : ProbeTables M hsize Λ val) (wt : Λ → ℕ) : P.Entry := choiceEntryW (P.pew wt) fun _ => True

section Take

variable {d : ℕ} {ML : MultLines M hsize} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  {ws : WordProgram} {wp : CExpr R.signature → List ℕ} {A : SelAlg R} {P : ProbeTables M hsize Λ val}
  {X : CompressedExpansion R.signature} {O : ℕ → A.Sel} {wt : Λ → ℕ} {KT : ℕ}

end Take

namespace EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ## The programs -/

section Program

/-- **The token with the addresses of a word node erased**, as a program. -/
def eraseTokProgram : Program CToken CToken ctokenBits ctokenBits :=
  let I := ctokenBits
  let rest := prodBitEncoding NB (prodBitEncoding cportBits cportBits)
  let tag : Program CToken ℕ I NB := projectFirst NB rest
  let num : Program CToken ℕ I NB :=
    (projectFirst NB (prodBitEncoding cportBits cportBits)).comp (projectSecond NB rest)
  let isW : Program CToken Bool I BB :=
    andTP (notP (ltP tag (constant _ NB 2))) (notP (ltP (constant _ NB 5) tag))
  ifProgram isW (tag.fanout (num.fanout (constant _ (prodBitEncoding cportBits cportBits) ((0, false), (0, false)))))
    (Program.identity _)

/-- The erase program erases the decorations of a token. -/
@[simp] theorem eraseTokProgram_run (t : CToken) : eraseTokProgram.run t = CExpr.eraseTok t := by
  obtain ⟨tag, num, p₁, p₂⟩ := t
  simp only [eraseTokProgram, ifProgram_run, andTP_run, notP_run, ltP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, Program.identity_run, CExpr.eraseTok]
  by_cases h : 2 ≤ tag ∧ tag ≤ 5
  · simp [h.1, h.2, show ¬ tag < 2 by omega, show ¬ 5 < tag by omega]
  · by_cases h2 : tag < 2
    · simp [h2, show ¬ (2 ≤ tag ∧ tag ≤ 5) by omega]
    · have h5 : 5 < tag := by omega
      simp [h2, h5, show ¬ (2 ≤ tag ∧ tag ≤ 5) by omega]

/-- **The port words of a token** off the windows, as a program. -/
def tokWordsProgram (KW : ℕ) : Program (CToken × List WInfo) (List (Word × Word))
    (prodBitEncoding ctokenBits wIsB) (listBitEncoding (prodBitEncoding RB RB)) :=
  let I := prodBitEncoding ctokenBits wIsB
  let tok : Program _ CToken I ctokenBits := projectFirst _ _
  let wins : Program _ (List WInfo) I wIsB := projectSecond _ _
  let rest := prodBitEncoding NB (prodBitEncoding cportBits cportBits)
  let tag : Program _ ℕ I NB := (projectFirst NB rest).comp tok
  let p₁ : Program _ (ℕ × Bool) I PB :=
    (projectFirst cportBits cportBits).comp ((projectSecond NB _).comp ((projectSecond NB rest).comp tok))
  let p₂ : Program _ (ℕ × Bool) I PB :=
    (projectSecond cportBits cportBits).comp ((projectSecond NB _).comp ((projectSecond NB rest).comp tok))
  let word (p : Program _ (ℕ × Bool) I PB) : Program _ Word I RB :=
    optCaseE ((portBWProgram KW).comp (p.fanout wins)) (projectFirst _ _) (constant _ RB [])
  let isW : Program _ Bool I BB := andTP (notP (ltP tag (constant _ NB 2))) (notP (ltP (constant _ NB 5) tag))
  ifProgram isW ((singletonFramedList (prodBitEncoding RB RB)).comp ((word p₁).fanout
    (ifProgram (isNatProgram tag 2) (word p₂) (constant _ RB []))))
    (constant _ (listBitEncoding (prodBitEncoding RB RB)) [])

/-- The token words program computes the words of a token. -/
theorem tokWordsProgram_run (KW : ℕ) (t : CToken) (wins : List WInfo) :
    (tokWordsProgram KW).run (t, wins) = tokWords KW wins t := by
  obtain ⟨tag, num, p₁, p₂⟩ := t
  unfold tokWordsProgram tokWords
  simp only [ifProgram_run, andTP_run, notP_run, ltP_run, isNatProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, constant_run, singletonFramedList_run]
  rw [optCaseE_run, optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, portBWProgram_run]
  by_cases h : 2 ≤ tag ∧ tag ≤ 5
  · simp only [show ¬ tag < 2 by omega, show ¬ 5 < tag by omega, decide_false, Bool.not_false, Bool.and_self,
      ↓reduceIte, h, and_self]
    by_cases h2 : tag = 2
    · subst h2
      cases portBW KW wins p₁ <;> cases portBW KW wins p₂ <;> rfl
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases portBW KW wins p₁ <;> rfl
  · by_cases h2 : tag < 2
    · simp [h2, show ¬ (2 ≤ tag ∧ tag ≤ 5) by omega]
    · simp [h2, show 5 < tag by omega, show ¬ (2 ≤ tag ∧ tag ≤ 5) by omega]

/-- **Whether the port words of a token are short** off the windows, as a program. -/
def tokShortProgram (KW : ℕ) : Program (CToken × List WInfo) Bool (prodBitEncoding ctokenBits wIsB) BB :=
  let I := prodBitEncoding ctokenBits wIsB
  let tok : Program _ CToken I ctokenBits := projectFirst _ _
  let wins : Program _ (List WInfo) I wIsB := projectSecond _ _
  let rest := prodBitEncoding NB (prodBitEncoding cportBits cportBits)
  let tag : Program _ ℕ I NB := (projectFirst NB rest).comp tok
  let p₁ : Program _ (ℕ × Bool) I PB :=
    (projectFirst cportBits cportBits).comp ((projectSecond NB _).comp ((projectSecond NB rest).comp tok))
  let p₂ : Program _ (ℕ × Bool) I PB :=
    (projectSecond cportBits cportBits).comp ((projectSecond NB _).comp ((projectSecond NB rest).comp tok))
  let short (p : Program _ (ℕ × Bool) I PB) : Program _ Bool I BB :=
    optCaseE ((portBWProgram KW).comp (p.fanout wins)) (constant _ BB true) (constant _ BB false)
  let isW : Program _ Bool I BB := andTP (notP (ltP tag (constant _ NB 2))) (notP (ltP (constant _ NB 5) tag))
  ifProgram isW (andTP (short p₁) (ifProgram (isNatProgram tag 2) (short p₂) (constant _ BB true))) (constant _ BB true)

/-- The token shortness program decides whether a token is short. -/
theorem tokShortProgram_run (KW : ℕ) (t : CToken) (wins : List WInfo) :
    (tokShortProgram KW).run (t, wins) = tokShort KW wins t := by
  obtain ⟨tag, num, p₁, p₂⟩ := t
  unfold tokShortProgram tokShort
  simp only [ifProgram_run, andTP_run, notP_run, ltP_run, isNatProgram_run, Program.comp_run, projectFirst_run, constant_run]
  rw [optCaseE_run, optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, portBWProgram_run,
    constant_run]
  by_cases h : 2 ≤ tag ∧ tag ≤ 5
  · simp only [show ¬ tag < 2 by omega, show ¬ 5 < tag by omega, decide_false, Bool.not_false, Bool.and_self,
      ↓reduceIte, h, and_self]
    by_cases h2 : tag = 2
    · subst h2
      cases portBW KW wins p₁ <;> cases portBW KW wins p₂ <;> rfl
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases portBW KW wins p₁ <;> rfl
  · by_cases h2 : tag < 2
    · simp [h2, show ¬ (2 ≤ tag ∧ tag ≤ 5) by omega]
    · simp [h2, show 5 < tag by omega, show ¬ (2 ≤ tag ∧ tag ≤ 5) by omega]

end Program

/-! ## The key of a leaf at the frame -/

section Leaf

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (PT : ProbeTables M hsize Λ val) (ML : MultLines M hsize) (code : R.Perms ↪ Fin d)
  (X : CompressedExpansion R.signature) (ws : WordProgram) (wt : Λ → ℕ) (wp : CExpr R.signature → List ℕ)
  (KLF : List (List CToken × List (Word × Word))) (NV NW KT KO KW : ℕ)

local notation "XB" => linBits T LB Gl d
local notation "I" => LIn T Gl d

variable (d) in
/-- The encoding of the key of a leaf. -/
abbrev leafKeyBits : BitEncoding ((List CToken × List (Word × Word)) × List (Fin d) × List (Fin d) × R.Perms ×
    SelWord R) :=
  prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding (prodBitEncoding RB RB)))
    (prodBitEncoding (listBitEncoding (finBitEncoding d)) (prodBitEncoding (listBitEncoding (finBitEncoding d))
      (prodBitEncoding permsBits swBits)))

/-- **The keys of the leaves**: a listed shape key, a tuple of at most `NV` labels, at most `NW (KT + 1)` turn slots, a
twist and a selected word of at most `KO + 1` slots. -/
def leafKeys : List ((List CToken × List (Word × Word)) × List (Fin d) × List (Fin d) × R.Perms × SelWord R) :=
  KLF.flatMap fun k => (listsUpTo (List.finRange d) NV).flatMap fun y =>
    (listsUpTo (List.finRange d) (NW * (KT + 1))).flatMap fun τ => MemoKey.permsList.flatMap fun h =>
      (listsUpTo MemoKey.slotsList (KO + 1)).map fun svw => (k, y, τ, h, svw)

/-- **The table of the leaves** at their keys: the column of the entry at the key. -/
def leafTabP : Program ((List CToken × List (Word × Word)) × List (Fin d) × List (Fin d) × R.Perms × SelWord R)
    (Fin M.blocks → PT.Entry) (leafKeyBits (R := R) d) (pcolBits PT LB) :=
  fixedFiniteValueTableProgram _ _ (leafKeys KLF NV NW KT KO)
    (fun k col => leafKeyVal (laws := laws) ML code hr X ws PT wt wp k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 col)
    (fun _ => leafNone PT wt)

/-- The oracle value at the turn offset of the frame moved by a number. -/
def oAtProgram : Program (ℕ × I) (List (Tok R)) (prodBitEncoding NB XB) (termBits R) :=
  optCaseE ((firstOptionalValueForKey NB (termBits R)).comp ((addP ((lOff T LB Gl d).comp (projectSecond NB XB))
      (projectFirst NB XB)).fanout ((lOr T LB Gl d).comp (projectSecond NB XB))))
    (projectFirst _ _) (constant _ (termBits R) [litTok []])

/-- The output table program reads the table at the offset `i`. -/
theorem oAtProgram_run (i : ℕ) (x : I) : (oAtProgram T LB Gl).run (i, x) = otAt x.1.2.2.2.1 (x.2.2.2.2.1 + i) := by
  unfold oAtProgram otAt
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, addP_run, lOff_run, lOr_run, projectFirst_run,
    projectSecond_run]
  rw [show (firstOptionalValueForKey NB (termBits R)).run (x.2.2.2.2.1 + i, x.1.2.2.2.1) =
    x.1.2.2.2.1.2[x.1.2.2.2.1.1.idxOf (x.2.2.2.2.1 + i)]? from rfl]
  cases x.1.2.2.2.1.2[x.1.2.2.2.1.1.idxOf (x.2.2.2.2.1 + i)]? <;> rfl

/-- The first `KT + 1` turn slots of the oracle value at the turn offset of the frame moved by a number. -/
def turnAtProgram : Program (ℕ × I) (List (Fin d)) (prodBitEncoding NB XB) (listBitEncoding (finBitEncoding d)) :=
  (selTurnsProgram hr).comp (denPrefixProgram.comp (((((lC T LB Gl d).comp (projectSecond NB XB)).fanout
    ((lSl T LB Gl d).comp (projectSecond NB XB))).fanout (oAtProgram T LB Gl)).fanout
      (constant _ (listBitEncoding NB) (List.range (KT + 1)))))

/-- The turn program computes the turn tuple at `i`. -/
theorem turnAtProgram_run (i : ℕ) (x : I) :
    (turnAtProgram T LB Gl hr KT).run (i, x) = selTurns hr (denPrefix x.1.2.1.1.1 x.1.2.1.1.2.1
      (otAt x.1.2.2.2.1 (x.2.2.2.2.1 + i)) (List.range (KT + 1))) := by
  simp only [turnAtProgram, Program.comp_run, Program.fanout_run, selTurnsProgram_run, denPrefixProgram_run, lC_run, lSl_run,
    projectSecond_run, constant_run, oAtProgram_run]

/-- **The turn slots of the word nodes of the subterm at the frame.** -/
def turnsProgram : Program I (List (Fin d)) XB (listBitEncoding (finBitEncoding d)) :=
  (flattenFramedList (finBitEncoding d)).comp ((mapFramedList (turnAtProgram T LB Gl hr KT)).comp
    ((attachRetainedToFramedList NB XB).comp (((framedPrefixRange ctokenBits).comp ((lWordsProgram T LB Gl d).fanout
      (lSliceProgram T LB Gl d))).fanout (Program.identity XB))))

/-- The turns program computes the turn tuples of the slice. -/
theorem turnsProgram_run (x : I) :
    (turnsProgram T LB Gl hr KT).run x = (List.range (min ((sliceAt x.1.1.1.1 x.1.1.1.2 x.2.2.1).map wordInd).sum
      (sliceAt x.1.1.1.1 x.1.1.1.2 x.2.2.1).length)).flatMap fun i => (turnAtProgram T LB Gl hr KT).run (i, x) := by
  simp only [turnsProgram, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, framedPrefixRange_run, lWordsProgram_run, lSliceProgram_run, Program.identity_run,
    List.map_map, Function.comp_def, List.flatMap_def]

/-- The tokens of the subterm at the frame with the addresses of its word nodes erased. -/
def erasedProgram : Program I (List CToken) XB (listBitEncoding ctokenBits) :=
  (mapFramedList eraseTokProgram).comp (lSliceProgram T LB Gl d)

/-- The erased program computes the erased tokens of the slice. -/
theorem erasedProgram_run (x : I) :
    (erasedProgram T LB Gl).run x = (sliceAt x.1.1.1.1 x.1.1.1.2 x.2.2.1).map CExpr.eraseTok := by
  simp only [erasedProgram, Program.comp_run, mapFramedList_run, lSliceProgram_run]
  exact List.map_congr_left fun t _ => eraseTokProgram_run t

/-- The port words of the word nodes of the subterm at the frame, off the windows of the short port words. -/
def keyWordsProgram : Program I (List (Word × Word)) XB (listBitEncoding (prodBitEncoding RB RB)) :=
  (flattenFramedList (prodBitEncoding RB RB)).comp ((mapFramedList (tokWordsProgram KW)).comp
    ((attachRetainedToFramedList ctokenBits wIsB).comp ((lSliceProgram T LB Gl d).fanout (lWins T LB Gl d))))

/-- The key words program computes the words of the slice. -/
theorem keyWordsProgram_run (x : I) :
    (keyWordsProgram T LB Gl KW).run x = (sliceAt x.1.1.1.1 x.1.1.1.2 x.2.2.1).flatMap (tokWords KW x.1.2.2.1) := by
  rw [List.flatMap_def]
  simp only [keyWordsProgram, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, lSliceProgram_run, lWins_run, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => tokWordsProgram_run KW t _

/-- The first `KO + 1` slots of the output selected word of the frame. -/
def svwProgram : Program I (SelWord R) XB swBits :=
  denPrefixProgram.comp ((((lC T LB Gl d).fanout (lSl T LB Gl d)).fanout (lSig T LB Gl d)).fanout
    (constant _ (listBitEncoding NB) (List.range (KO + 1))))

/-- The selected word program computes the selected prefix. -/
theorem svwProgram_run (x : I) :
    (svwProgram T LB Gl KO).run x = denPrefix x.1.2.1.1.1 x.1.2.1.1.2.1 x.2.2.2.2.2.2 (List.range (KO + 1)) := by
  simp only [svwProgram, Program.comp_run, Program.fanout_run, denPrefixProgram_run, lC_run, lSl_run, lSig_run, constant_run]

/-- **The key of the leaf at the frame**: its shape key, the tuple of its variables, the turn slots of its word nodes,
the twist and the first `KO + 1` slots of its output selected word. -/
def leafKeyP : Program I ((List CToken × List (Word × Word)) × List (Fin d) × List (Fin d) × R.Perms × SelWord R) XB
    (leafKeyBits (R := R) d) :=
  ((erasedProgram T LB Gl).fanout (keyWordsProgram T LB Gl KW)).fanout
    ((lYs T LB Gl d (lYv T LB Gl d) (rNV T LB Gl d (lRec T LB Gl d (lProgram T LB Gl d)))).fanout
      ((turnsProgram T LB Gl hr KT).fanout ((lH T LB Gl d).fanout (svwProgram T LB Gl KO))))

/-- Whether the port words of the word nodes of the subterm at the frame are short. -/
def shortProgram : Program I Bool XB BB :=
  allBoolFramedListProgram.comp ((mapFramedList (tokShortProgram KW)).comp
    ((attachRetainedToFramedList ctokenBits wIsB).comp ((lSliceProgram T LB Gl d).fanout (lWins T LB Gl d))))

/-- The shortness program succeeds iff every token of the slice is short. -/
theorem shortProgram_run (x : I) :
    (shortProgram T LB Gl KW).run x = true ↔ ∀ t ∈ sliceAt x.1.1.1.1 x.1.1.1.2 x.2.2.1, tokShort KW x.1.2.2.1 t = true := by
  simp only [shortProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, attachRetainedToFramedList_run,
    lSliceProgram_run, lWins_run, allBoolFramedListProgram_eq_true_iff, List.map_map, List.forall_mem_map,
    Function.comp_apply, tokShortProgram_run]

end Leaf

end EvenProg

end SymPlGH.Evaluation.Odd.Record
