module

public import SymPlGH.Paper.Section14RecordPlusDecoRunMarkers
public import SymPlGH.Paper.Section14RecordDenotes

/-!
# The leaf letter at a letter of a string, as a program (Section 14.10)

The leaf letter at the letter `k` of the datum of the string of a node (`PlusCatalogue.traceLeaf`) is found by a
descent of the program: at a concatenation into the child that holds the letter, at a dual into its child at the
reflected letter, at a leaf the leaf with the letter. The descent is a fold of one step (`traceStep`) over copies of
the program and the numbers of letters of the datum of its nodes (`traceTabP`), whose states are numbers of the input,
so its states grow at most by the size of one copy (`traceStepP_size`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run wordNodeCodeProgram
  wordNodeCodeProgram_run CodeB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run subP subP_run)

/-! ## The descent -/

/-- The state of the descent: stopped, the node, the letter, the leaf letter found. -/
abbrev TState := Bool × ℕ × ℕ × Option (ℕ × ℕ)

/-- **One step of the descent** in the program `ws` whose nodes have `fl` letters of the datum. -/
def traceStep (fl : List ℕ) (ws : WordProgram) (st : TState) : TState :=
  if st.1 then st
  else match ws.getD st.2.1 .empty with
    | .letter _ _ => (true, 0, 0, some (st.2.1, st.2.2.1))
    | .cat a b => if st.2.2.1 < fl.getD a 0 then (if a < st.2.1 then (false, a, st.2.2.1, none) else (true, 0, 0, none))
        else (if b < st.2.1 then (false, b, st.2.2.1 - fl.getD a 0, none) else (true, 0, 0, none))
    | .dual a => if a < st.2.1 then (false, a, fl.getD a 0 - 1 - st.2.2.1, none) else (true, 0, 0, none)
    | .empty => (true, 0, 0, none)

/-- The leaf letter where the descent stopped. -/
def traceRes (st : TState) : Option (ℕ × ℕ) := if st.1 then st.2.2.2 else none

variable {P : PlusData} (Cat : PlusCatalogue P)

theorem traceStep_iterate (ws : WordProgram) (fl : List ℕ) (hfl : ∀ a, fl.getD a 0 = Cat.flatLen ws a) :
    ∀ (f n k : ℕ), traceRes ((traceStep fl ws)^[f] (false, n, k, none)) = Cat.traceLeaf ws f n k
  | 0, n, k => rfl
  | f + 1, n, k => by
      rw [Function.iterate_succ_apply, PlusCatalogue.traceLeaf]
      have hstop : ∀ (g : ℕ) (x : Option (ℕ × ℕ)), (traceStep fl ws)^[g] (true, 0, 0, x) = (true, 0, 0, x) := by
        intro g x
        induction g with
        | zero => rfl
        | succ g ih => rw [Function.iterate_succ_apply]; simp [traceStep, ih]
      cases h : ws.getD n .empty with
      | letter c o =>
          simp only [traceStep, h, Bool.false_eq_true, if_false]
          rw [hstop]; rfl
      | empty =>
          simp only [traceStep, h, Bool.false_eq_true, if_false]
          rw [hstop]; rfl
      | cat a b =>
          simp only [traceStep, h, Bool.false_eq_true, if_false, hfl]
          split
          · split
            · exact traceStep_iterate ws fl hfl f _ _
            · rw [hstop]; rfl
          · split
            · exact traceStep_iterate ws fl hfl f _ _
            · rw [hstop]; rfl
      | dual a =>
          simp only [traceStep, h, Bool.false_eq_true, if_false, hfl]
          split
          · exact traceStep_iterate ws fl hfl f _ _
          · rw [hstop]; rfl

/-! ## The step as a program -/

/-- The encoding of a state of the descent. -/
abbrev TSB : BitEncoding TState :=
  prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB (optionBitEncoding (prodBitEncoding NB NB))))

/-- The encoding of a copy of the program with the numbers of letters of its nodes. -/
abbrev TEB : BitEncoding (WordProgram × List ℕ) := prodBitEncoding (listBitEncoding wordNodeBits) (listBitEncoding NB)

/-- The input of a step. -/
abbrev TIB : BitEncoding (TState × (WordProgram × List ℕ)) := prodBitEncoding TSB TEB

/-- A state of the descent from its parts. -/
abbrev mkTS {J : Type} {eJ : BitEncoding J} (d : Program J Bool eJ BB) (n k : Program J ℕ eJ NB)
    (r : Program J (Option (ℕ × ℕ)) eJ (optionBitEncoding (prodBitEncoding NB NB))) : Program J TState eJ TSB :=
  d.fanout (n.fanout (k.fanout r))

/-- **One step of the descent as a program.** -/
def traceStepP : Program (TState × (WordProgram × List ℕ)) TState TIB TSB :=
  let st : Program _ TState TIB TSB := projectFirst TSB TEB
  let d := (projectFirst BB _).comp st
  let n := (projectFirst NB _).comp ((projectSecond BB _).comp st)
  let k := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp st))
  let ws := (projectFirst _ (listBitEncoding NB)).comp (projectSecond TSB TEB)
  let fl := (projectSecond (listBitEncoding wordNodeBits) _).comp (projectSecond TSB TEB)
  let c := wordNodeCodeProgram.comp (getDP n ws .empty)
  let t := (projectFirst NB _).comp c
  let x := (projectFirst NB NB).comp ((projectSecond NB _).comp c)
  let y := (projectSecond NB NB).comp ((projectSecond NB _).comp c)
  let flx := getDP x fl 0
  let none' := constant TIB (optionBitEncoding (prodBitEncoding NB NB)) none
  ifProgram d st
    (ifProgram (orB (isNatProgram t 1) (isNatProgram t 2))
      (mkTS (constant _ BB true) (natProgram 0) (natProgram 0) ((optionSome (prodBitEncoding NB NB)).comp (n.fanout k)))
      (ifProgram (isNatProgram t 3)
        (ifProgram (ltP k flx)
          (ifProgram (ltP x n) (mkTS (constant _ BB false) x k none') (mkTS (constant _ BB true) (natProgram 0) (natProgram 0) none'))
          (ifProgram (ltP y n) (mkTS (constant _ BB false) y (subP k flx) none')
            (mkTS (constant _ BB true) (natProgram 0) (natProgram 0) none')))
        (ifProgram (isNatProgram t 4)
          (ifProgram (ltP x n) (mkTS (constant _ BB false) x (subP (subP flx (natProgram 1)) k) none')
            (mkTS (constant _ BB true) (natProgram 0) (natProgram 0) none'))
          (mkTS (constant _ BB true) (natProgram 0) (natProgram 0) none'))))

theorem traceStepP_run (st : TState) (ws : WordProgram) (fl : List ℕ) :
    traceStepP.run (st, (ws, fl)) = traceStep fl ws st := by
  obtain ⟨d, n, k, r⟩ := st
  unfold traceStepP traceStep
  cases d
  · cases h : ws.getD n .empty with
    | empty => simp [h, Direct.wordNodeCode, constant_run, List.getD_eq_getElem?_getD] at * <;> simp_all
    | letter a o => cases o <;> simp [h, Direct.wordNodeCode, constant_run] <;> simp_all [List.getD_eq_getElem?_getD]
    | cat a b =>
        simp [h, Direct.wordNodeCode, constant_run]
        simp_all [List.getD_eq_getElem?_getD]
    | dual a =>
        simp [h, Direct.wordNodeCode, constant_run]
        simp_all [List.getD_eq_getElem?_getD]
  · simp [constant_run]

/-! ## The size of a step -/

theorem child_size_le {ws : WordProgram} {n a : ℕ} (h : (∃ b, ws.getD n .empty = .cat a b) ∨
    (∃ b, ws.getD n .empty = .cat b a) ∨ ws.getD n .empty = .dual a) :
    natBitEncoding.size a ≤ (listBitEncoding wordNodeBits).size ws := by
  have hn : n < ws.length := by
    by_contra hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
    rcases h with ⟨b, hb⟩ | ⟨b, hb⟩ | hb <;> cases hb
  have hmem : ws.getD n .empty ∈ ws := by rw [List.getD_eq_getElem _ _ hn]; exact List.getElem_mem hn
  have hel := elementSize_le_listBitEncodingSize wordNodeBits hmem
  have e : ∀ x, wordNodeBits.size x = CodeB.size (Direct.wordNodeCode x) := fun _ => rfl
  rw [e] at hel
  rcases h with ⟨b, hb⟩ | ⟨b, hb⟩ | hb <;> rw [hb] at hel <;>
    simp only [Direct.wordNodeCode, CodeB, CompileProg.NB, prodBitEncoding_size] at hel <;> omega

theorem natSize_sub_le (a b : ℕ) : natBitEncoding.size (a - b) ≤ natBitEncoding.size a :=
  natBitEncoding_size_mono (Nat.sub_le a b)

/-- **A step of the descent grows the state at most by the size of one copy.** -/
theorem traceStepP_size (s : TState) (e : WordProgram × List ℕ) :
    TSB.size (traceStepP.run (s, e)) ≤ TSB.size s + 4 * TEB.size e + 30 := by
  obtain ⟨ws, fl⟩ := e
  rw [traceStepP_run]
  obtain ⟨d, n, k, r⟩ := s
  unfold traceStep
  have h0 : natBitEncoding.size 0 ≤ 1 := by decide
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h : ws.getD n .empty with
    | empty =>
        simp only [TSB, TEB, prodBitEncoding_size, boolBitEncoding_size, CompileProg.NB, Section14Record.NB,
          optionBitEncoding_size_none]
        omega
    | letter a o =>
        simp only [TSB, TEB, prodBitEncoding_size, boolBitEncoding_size, CompileProg.NB, Section14Record.NB,
          optionBitEncoding_size_some]
        omega
    | cat a b =>
        have ha := child_size_le (Or.inl ⟨b, h⟩)
        have hb := child_size_le (a := b) (Or.inr (Or.inl ⟨a, h⟩))
        have hf := lsize_getD_le fl a
        have hs := natSize_sub_le k (fl.getD a 0)
        by_cases hk : k < fl.getD a 0 <;> by_cases ha' : a < n <;> by_cases hb' : b < n <;>
          simp only [hk, ha', hb', ↓reduceIte, TSB, TEB, prodBitEncoding_size, boolBitEncoding_size, CompileProg.NB,
            Section14Record.NB, optionBitEncoding_size_none] <;> omega
    | dual a =>
        have ha := child_size_le (Or.inr (Or.inr h))
        have hf := lsize_getD_le fl a
        have hs := natSize_sub_le (fl.getD a 0 - 1) k
        have hs2 := natSize_sub_le (fl.getD a 0) 1
        by_cases ha' : a < n <;>
          simp only [ha', ↓reduceIte, TSB, TEB, prodBitEncoding_size, boolBitEncoding_size, CompileProg.NB,
            Section14Record.NB, optionBitEncoding_size_none] <;> omega
  · simp only [↓reduceIte, TSB, TEB, prodBitEncoding_size, boolBitEncoding_size, CompileProg.NB,
      Section14Record.NB]
    omega

/-! ## The descent as a program -/

/-- **The descent of `f` steps as a program**, on the start node, the letter, and the copies of the program. -/
def traceFoldP : Program (TState × List (WordProgram × List ℕ)) TState (prodBitEncoding TSB (listBitEncoding TEB))
    TSB :=
  linFold TSB TEB traceStepP 4 30 traceStepP_size

theorem foldl_traceStep (ws : WordProgram) (fl : List ℕ) : ∀ (f : ℕ) (st : TState),
    (List.replicate f (ws, fl)).foldl (fun s x => traceStepP.run (s, x)) st = (traceStep fl ws)^[f] st
  | 0, st => rfl
  | f + 1, st => by
      rw [List.replicate_succ, List.foldl_cons, traceStepP_run, foldl_traceStep ws fl f, Function.iterate_succ_apply]

theorem traceFoldP_run (ws : WordProgram) (fl : List ℕ) (f : ℕ) (st : TState) :
    traceFoldP.run (st, List.replicate f (ws, fl)) = (traceStep fl ws)^[f] st := by
  rw [traceFoldP, linFold_run, foldl_traceStep]

/-! ## The leaf letter of a node as a program -/

/-- **The descent needs no more fuel than the node.** -/
theorem traceLeaf_fuel (ws : WordProgram) : ∀ (n f : ℕ), n + 1 ≤ f → ∀ k,
    Cat.traceLeaf ws f n k = Cat.traceLeaf ws (n + 1) n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf k
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [PlusCatalogue.traceLeaf, PlusCatalogue.traceLeaf]
    cases ws.getD n .empty with
    | cat a b =>
        simp only
        split
        · split
          · rw [ih a ‹_› g (by omega), ih a ‹_› n (by omega)]
          · rfl
        · split
          · rw [ih b ‹_› g (by omega), ih b ‹_› n (by omega)]
          · rfl
    | dual a =>
        simp only
        split
        · rw [ih a ‹_› g (by omega), ih a ‹_› n (by omega)]
        · rfl
    | letter c o => rfl
    | empty => rfl

variable {I : Type} {eI : BitEncoding I} (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits))
  (flP : Program I (List ℕ) eI (listBitEncoding NB)) (nP kP : Program I ℕ eI NB)

/-- The copies of the program with the numbers of letters of its nodes, one more than its nodes. -/
def traceCopiesP : Program I (List (WordProgram × List ℕ)) eI (listBitEncoding TEB) :=
  (repeatFramedListByMarkers TEB).comp (((singletonFramedList TEB).comp (wsP.fanout flP)).fanout
    (EvenProg.consP (constant eI unitBitEncoding ()) ((mapFramedList (constant wordNodeBits unitBitEncoding ())).comp wsP)))

theorem traceCopiesP_run (i : I) :
    (traceCopiesP wsP flP).run i = List.replicate ((wsP.run i).length + 1) (wsP.run i, flP.run i) := by
  simp [traceCopiesP, constant_run]

/-- **The leaf letter at the letter `k` of the node `n` as a program.** -/
def traceLeafP : Program I (Option (ℕ × ℕ)) eI (optionBitEncoding (prodBitEncoding NB NB)) :=
  let st := (constant eI BB false).fanout (nP.fanout (kP.fanout (constant eI (optionBitEncoding (prodBitEncoding NB NB)) none)))
  let fin := traceFoldP.comp (st.fanout (traceCopiesP wsP flP))
  ifProgram ((projectFirst BB _).comp fin)
    ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp fin)))
    (constant eI _ none)

theorem traceLeafP_run (i : I)
    (hfl : ∀ a, (flP.run i).getD a 0 = Cat.flatLen (wsP.run i) a) :
    (traceLeafP wsP flP nP kP).run i = Cat.traceLeaf (wsP.run i) (nP.run i + 1) (nP.run i) (kP.run i) := by
  have key := traceStep_iterate Cat (wsP.run i) (flP.run i) hfl ((wsP.run i).length + 1) (nP.run i) (kP.run i)
  have hfuel : Cat.traceLeaf (wsP.run i) ((wsP.run i).length + 1) (nP.run i) (kP.run i) =
      Cat.traceLeaf (wsP.run i) (nP.run i + 1) (nP.run i) (kP.run i) := by
    by_cases hn : nP.run i < (wsP.run i).length
    · exact traceLeaf_fuel Cat _ _ _ (by omega) _
    · have e : ∀ f, Cat.traceLeaf (wsP.run i) (f + 1) (nP.run i) (kP.run i) = none := by
        intro f
        rw [PlusCatalogue.traceLeaf, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [e, e]
  rw [← hfuel, ← key]
  unfold traceLeafP traceRes
  simp only [ifProgram_run, Program.comp_run, Program.fanout_run, constant_run, traceCopiesP_run, traceFoldP_run,
    projectFirst_run, projectSecond_run]
  try (split <;> simp_all)

end SymPlGH.Paper.Section14Record
