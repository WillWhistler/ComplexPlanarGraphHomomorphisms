module

public import SymPlGH.Paper.Section14PlusDiscFamilyExtractRun
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold

/-!
# The tables of the readout test, as a program (Lemma 14.36)

Whether all letters of the word of a node pass a test, forwards and dual, is read from the nodes it is made of: a
letter, a concatenation (both parts), a dual (the two exchanged), the empty word. One pass over the nodes computes
both tables (`tabFold`, `tabFold_eq`), as a program (`allTabsP`, `allTabsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run notP notP_run andP andP_run wordNodeCodeProgram
  wordNodeCodeProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run)

variable (Q : Letter → Bool)

/-- Whether all letters of a word pass, forwards and dual. -/
def allPair (w : Word) : Bool × Bool := (w.all Q, (WordNode.dualWord w).all Q)

/-- **The pair of a node from the pairs of the earlier nodes.** -/
def tabVal (get : ℕ → Bool × Bool) : WordNode ℕ ℕ → Bool × Bool
  | .empty => (true, true)
  | .letter a o => (Q (a, o), Q (a, !o))
  | .cat x y => ((get x).1 && (get y).1, (get y).2 && (get x).2)
  | .dual x => ((get x).2, (get x).1)

/-- One step of the pass over the nodes. -/
def allTabStep (acc : List (Bool × Bool)) (nd : WordNode ℕ ℕ) : List (Bool × Bool) :=
  acc ++ [tabVal Q (fun z => acc.getD z (true, true)) nd]

theorem allPair_read (acc : List Word) (nd : WordNode ℕ ℕ) :
    allPair Q (nd.read fun i => acc.getD i []) = tabVal Q (fun z => (acc.map (allPair Q)).getD z (true, true)) nd := by
  have hg : ∀ z, (acc.map (allPair Q)).getD z (true, true) = allPair Q (acc.getD z []) := by
    intro z
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases acc[z]? <;> rfl
  rcases nd with _ | ⟨a, o⟩ | ⟨x, y⟩ | x <;> simp only [WordNode.read, tabVal, hg, allPair]
  · rfl
  · simp [WordNode.dualWord]
  · simp [List.all_append, WordNode.dualWord_append]
  · simp [SymPlGH.Record.Direct.dualWord_dualWord]

theorem tabFold_readsFrom : ∀ (ws : WordProgram) (acc : List Word),
    ws.foldl (allTabStep Q) (acc.map (allPair Q)) = (WordProgram.readsFrom acc ws).map (allPair Q)
  | [], acc => rfl
  | n :: ws, acc => by
      rw [List.foldl_cons, WordProgram.readsFrom, ← tabFold_readsFrom ws]
      congr 1
      simp only [allTabStep, List.map_append, List.map_cons, List.map_nil]
      rw [allPair_read]

/-- **The pass gives the pair of every node.** -/
theorem tabFold_eq (W : WordProgram) : W.foldl (allTabStep Q) [] = W.reads.map (allPair Q) := by
  have := tabFold_readsFrom Q W []
  simpa [WordProgram.reads] using this

theorem allTabF_eq (W : WordProgram) : allTabF W Q = (W.foldl (allTabStep Q) []).map Prod.fst := by
  rw [tabFold_eq, List.map_map]
  apply List.ext_getElem
  · simp [allTabF, WordProgram.reads_length]
  · intro i h1 h2
    have hi : i < W.reads.length := by simpa using h2
    simp only [allTabF, List.getElem_map, List.getElem_range, Function.comp_apply, allPair, WordProgram.word,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem allTabD_eq (W : WordProgram) : allTabD W Q = (W.foldl (allTabStep Q) []).map Prod.snd := by
  rw [tabFold_eq, List.map_map]
  apply List.ext_getElem
  · simp [allTabD, WordProgram.reads_length]
  · intro i h1 h2
    have hi : i < W.reads.length := by simpa using h2
    simp only [allTabD, List.getElem_map, List.getElem_range, Function.comp_apply, allPair, WordProgram.word,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-! ## The program -/

section Prog

variable (qP : Program Letter Bool SymPlGH.Record.Direct.CompileProg.PB BB)

/-- The encoding of the pairs. -/
abbrev PairBB : BitEncoding (Bool × Bool) := prodBitEncoding BB BB

/-- The input of a step: the pairs so far and a node. -/
abbrev TabIB : BitEncoding (List (Bool × Bool) × WordNode ℕ ℕ) := prodBitEncoding (listBitEncoding PairBB) wordNodeBits

/-- **The pair of the next node**, as a program. -/
def tabValP : Program (List (Bool × Bool) × WordNode ℕ ℕ) (Bool × Bool) TabIB PairBB :=
  let code : Program _ (ℕ × ℕ × ℕ) TabIB _ := wordNodeCodeProgram.comp (projectSecond _ _)
  let tag : Program _ ℕ TabIB NB := (projectFirst _ _).comp code
  let a : Program _ ℕ TabIB NB := (projectFirst _ _).comp ((projectSecond _ _).comp code)
  let c : Program _ ℕ TabIB NB := (projectSecond _ _).comp ((projectSecond _ _).comp code)
  let acc : Program _ (List (Bool × Bool)) TabIB (listBitEncoding PairBB) := projectFirst _ _
  let get (z : Program _ ℕ TabIB NB) : Program _ (Bool × Bool) TabIB PairBB := getDP z acc (true, true)
  let q (o : Bool) : Program _ Bool TabIB BB := qP.comp (a.fanout (constant _ BB o))
  ifProgram (isNatProgram tag 1) ((q false).fanout (q true))
    (ifProgram (isNatProgram tag 2) ((q true).fanout (q false))
    (ifProgram (isNatProgram tag 3)
      ((andP ((projectFirst _ _).comp (get a)) ((projectFirst _ _).comp (get c))).fanout
        (andP ((projectSecond _ _).comp (get c)) ((projectSecond _ _).comp (get a))))
    (ifProgram (isNatProgram tag 4) (((projectSecond _ _).comp (get a)).fanout ((projectFirst _ _).comp (get a)))
      (constant _ PairBB (true, true)))))

variable {qP}

theorem tabValP_run (hq : ∀ a, qP.run a = Q a) (acc : List (Bool × Bool)) (nd : WordNode ℕ ℕ) :
    (tabValP qP).run (acc, nd) = tabVal Q (fun z => acc.getD z (true, true)) nd := by
  rcases nd with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
    simp [tabValP, tabVal, hq, SymPlGH.Record.Direct.wordNodeCode]

variable (qP)

/-- One step of the pass, as a program. -/
def allTabStepP : Program (List (Bool × Bool) × WordNode ℕ ℕ) (List (Bool × Bool)) TabIB (listBitEncoding PairBB) :=
  appP (projectFirst _ _) (singleProgram (tabValP qP))

theorem allTabStepP_size (s : List (Bool × Bool)) (x : WordNode ℕ ℕ) :
    (listBitEncoding PairBB).size ((allTabStepP qP).run (s, x)) ≤ (listBitEncoding PairBB).size s + 0 * wordNodeBits.size x + 10 := by
  simp only [allTabStepP, appP_run, singleProgram_run, projectFirst_run]
  rw [lsize_snoc]
  have : PairBB.size ((tabValP qP).run (s, x)) = 4 := by
    simp only [PairBB, prodBitEncoding_size]
    have h1 : ∀ b : Bool, boolBitEncoding.size b = 1 := fun b => by cases b <;> rfl
    simp only [BB, h1]
  omega

/-- **The pass computing the two tables**, as a program on the word programs. -/
def allTabsP : Program WordProgram (List (Bool × Bool)) (listBitEncoding wordNodeBits) (listBitEncoding PairBB) :=
  (linFold (listBitEncoding PairBB) wordNodeBits (allTabStepP qP) 0 10 (allTabStepP_size qP)).comp
    ((constant _ (listBitEncoding PairBB) []).fanout (Program.identity _))

variable {qP}

theorem allTabsP_run (hq : ∀ a, qP.run a = Q a) (W : WordProgram) :
    (allTabsP qP).run W = W.foldl (allTabStep Q) [] := by
  simp only [allTabsP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run, linFold_run]
  congr 1
  funext s x
  simp only [allTabStepP, appP_run, singleProgram_run, projectFirst_run, tabValP_run Q hq, allTabStep]

end Prog

end SymPlGH.Paper.Section14Record
