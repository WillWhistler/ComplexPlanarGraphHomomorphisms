module

public import SymPlGH.Paper.Section14PlusDiscFamilyExtractRun
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup

/-!
# The entries of the discs from the raw entries (Lemma 14.36)

A raw entry becomes the entry of the disc (`DiscEntry`): its port spelled, each port cut after `b` letters, read from
the windows of the program of the expansion (`sCapW`), and the key at its position looked up in the list of keys
(`finishE`). Where every port of the family has at most `b` letters, the entries are those of the pruned family
(`finish_famR`); both steps are programs (`finishP`, `finishP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run WInfo winfo WIB wIsB windowsOf windowsOf_getD matePort
  matePort_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run takeP takeP_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData}

/-- **A string of ports spelled, each port cut after `b` letters**, from the windows of a program. -/
def sCapW (b : ℕ) (wins : List WInfo) (ps : List SItem) : Word :=
  ps.flatMap fun q =>
    (if q.2 then ((wins.getD q.1 (winfo b [])).2.1).map mate else (wins.getD q.1 (winfo b [])).1).take b

theorem sCapW_windows (b : ℕ) (W : WordProgram) (ps : List SItem) :
    sCapW b (windowsOf b W) ps = ps.flatMap fun q => (portWordAt W q).take b := by
  unfold sCapW
  apply List.flatMap_congr
  intro q _
  rw [windowsOf_getD]
  obtain ⟨i, d⟩ := q
  cases d
  · simp [winfo, portWordAt]
  · simp only [winfo, portWordAt, if_true]
    simp [WordNode.dualWord, List.map_take, List.take_take]

theorem sCapW_spell (Cat : PlusCatalogue P) (ws : WordProgram) (b : ℕ) (ps : List SItem)
    (h : ∀ q ∈ ps, (portWordAt (Cat.plusProgram ws) q).length ≤ b) :
    sCapW b (windowsOf b (Cat.plusProgram ws)) ps = spellW Cat ws ps := by
  rw [sCapW_windows]
  unfold spellW
  apply List.flatMap_congr
  intro q hq
  exact List.take_of_length_le (h q hq)

/-- The key at a position, by the first key index. -/
theorem discKeyAt_eq (keys : List (List Step × WrapKey)) (p : List Step) :
    discKeyAt keys p = if (keys.map Prod.fst).idxOf p < (keys.map Prod.fst).length then
      (keys.map Prod.snd)[(keys.map Prod.fst).idxOf p]? else none := by
  induction keys with
  | nil => simp [discKeyAt]
  | cons k ks ih =>
      unfold discKeyAt at ih ⊢
      by_cases h : k.1 = p
      · simp [h, List.idxOf_cons_self]
      · simp only [List.find?_cons, h, decide_false, List.map_cons, List.length_cons]
        rw [ih, List.idxOf_cons_ne _ (fun e => h e)]
        split_ifs with h1 h2 h2 <;> simp_all <;> omega

/-- **The entry of a disc from its raw entry.** -/
def finishE (b : ℕ) (wins : List WInfo) (keys : List (List Step × WrapKey)) (r : REntry P) : DiscEntry P :=
  (r.1, sCapW b wins r.2.1, r.2.2.1, r.2.2.2, discKeyAt keys r.2.2.1)

/-- **The entries of the pruned family**, where every port has at most `b` letters. -/
theorem finish_famR (Cat : PlusCatalogue P) (ws : WordProgram) (b : ℕ) (keys : List (List Step × WrapKey))
    (sleaf : SDisc P → Bool) (Δ : SDisc P)
    (hport : ∀ e ∈ discPrunedFamily sleaf Δ, ∀ q ∈ e.1.port, (portWordAt (Cat.plusProgram ws) q).length ≤ b) :
    ((discPrunedFamily sleaf Δ).map fun e => rEntry e.1 e.2).reverse.map
        (finishE b (windowsOf b (Cat.plusProgram ws)) keys) =
      (discPrunedFamily sleaf Δ).reverse.map (sEntry Cat ws keys) := by
  rw [List.map_reverse, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply, finishE, rEntry, sEntry, sCapW_spell Cat ws b _ (hport e he)]

/-! ## The program -/

section Prog

/-- The context of the entries: the windows and the positions and keys of the key list. -/
abbrev FinCtx : Type := List WInfo × (List (List Step) × List WrapKey)

/-- The encoding of the context. -/
abbrev finCtxBits : BitEncoding FinCtx :=
  prodBitEncoding wIsB (prodBitEncoding (listBitEncoding stepsBits) (listBitEncoding wrapKeyBits))

/-- The string of a port cut after `b` letters, as a program on a port and the context. -/
def capPortP (b : ℕ) : Program (SItem × FinCtx) Word (prodBitEncoding sitemBits (finCtxBits)) WB :=
  let q : Program (SItem × FinCtx) SItem _ sitemBits := entProgram _
  let w : Program (SItem × FinCtx) WInfo _ WIB :=
    getDP ((projectFirst NB BB).comp q) (inProgram (projectFirst _ _)) (winfo b [])
  takeP (natProgram b) (ifProgram ((projectSecond NB BB).comp q)
    ((mapFramedList matePort).comp ((projectFirst _ BB).comp ((projectSecond _ _).comp w)))
    ((projectFirst _ _).comp w))

/-- **The entry of a raw entry**, as a program. -/
def finishEntryP (b : ℕ) : Program (REntry P × FinCtx) (DiscEntry P)
    (prodBitEncoding (rentryBits P) (finCtxBits)) (discEntryBits P) :=
  let r : Program (REntry P × FinCtx) (REntry P) _ (rentryBits P) := entProgram _
  let pos : Program (REntry P × FinCtx) (List Step) _ stepsBits :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp r))
  let key : Program (REntry P × FinCtx) (Option WrapKey) _ (optionBitEncoding wrapKeyBits) :=
    (firstOptionalValueForExistingKey stepsBits wrapKeyBits).comp
      (pos.fanout (inProgram (projectSecond _ _)))
  ((projectFirst _ _).comp r).fanout
    ((flatMapWithProgram ((projectFirst _ _).comp ((projectSecond _ _).comp r))
      ((capPortP b).comp ((entProgram _).fanout (inProgram (inProgram (Program.identity _)))))).fanout
    (pos.fanout (((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp r))).fanout key)))

theorem finishEntryP_run (b : ℕ) (r : REntry P) (wins : List WInfo) (keys : List (List Step × WrapKey)) :
    (finishEntryP b).run (r, wins, keys.map Prod.fst, keys.map Prod.snd) = finishE b wins keys r := by
  obtain ⟨tg, ps, pos, lc⟩ := r
  simp only [finishEntryP, capPortP, finishE, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, Program.identity_run, flatMapWithProgram_run,
    firstOptionalValueForExistingKey_run, discKeyAt_eq]
  congr 2

end Prog

end SymPlGH.Paper.Section14Record
