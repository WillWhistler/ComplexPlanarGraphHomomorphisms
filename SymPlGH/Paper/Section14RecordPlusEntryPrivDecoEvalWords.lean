module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoEvalPrinter
public import SymPlGH.Paper.Section14RecordPlusDecoRunMainR
public import SymPlGH.Even.Direct.Core.CoreFuseCtxProg

/-!
# The evaluation program of a record as a program (Section 14.10)

The evaluation program (`Record.evalProgram`) is the program of `D⁺` followed by the words of the island cores of the
detached nodes, node by node (`evalWords_eq_wordsFrom`), the words of the node `i` written after the evaluation
program before it (`evalProgram_eq_flatten`, at `evalBase`). At a node the words of its island core are a program
(`dWordsP`, the crossing writer at the identity table of its ports), and so is the evaluation program
(`evalProgramP`, `evalProgramP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run WInfo windowsOf eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run
  enumProgram enumProgram_run lengthProgram lengthProgram_run flatMapWithProgram flatMapWithProgram_run crossSeqProgram crossSeqProgram_run WPB flattenProgram flattenProgram_run
  portFstProgram portFstProgram_run PortB crossNodesSeq_congr idTable tableAddr_idTable seqOffset)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run)

/-! ## The words of the island cores, node by node -/

section Words

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (ws : WordProgram)

/-- **The words of the island core of a node** written after a program of length `n`. -/
def nodeWordsAt (n : ℕ) : ENode → WordProgram
  | .detached t w => match evalDetached Cat Ev K ws t w with
    | some (s, _, g) =>
        crossNodesSeq id n (islandPortLists (Ev.leafP ws) (Cat.colourLetter s false) (Ev.decZ s) g)
    | none => []
  | _ => []

theorem length_nodeWordsAt (n : ℕ) (e : ENode) :
    (nodeWordsAt Cat Ev K ws n e).length = nodeWordsLen Cat Ev K ws e := by
  cases e
  case detached t w =>
    simp only [nodeWordsAt, nodeWordsLen]
    cases evalDetached Cat Ev K ws t w with
    | none => rfl
    | some sg => exact length_crossNodesSeq _ _ _
  all_goals rfl

/-- **The words of the island cores of a list of nodes**, each written after the earlier ones, from a length `n`. -/
def wordsFrom : ℕ → List ENode → WordProgram
  | _, [] => []
  | n, e :: es => nodeWordsAt Cat Ev K ws n e ++ wordsFrom (n + (nodeWordsAt Cat Ev K ws n e).length) es

/-- **The words written by the evaluation after a program are those of the island cores, node by node.** -/
theorem evalWords_eq_wordsFrom : ∀ (acc : WordProgram) (es : List ENode),
    evalWords Cat Ev K ws acc es = acc ++ wordsFrom Cat Ev K ws acc.length es
  | acc, [] => by simp [evalWords, wordsFrom]
  | acc, e :: es => by
      cases e
      case detached t w =>
        simp only [evalWords, wordsFrom, nodeWordsAt]
        cases evalDetached Cat Ev K ws t w with
        | none => simpa using evalWords_eq_wordsFrom acc es
        | some sg =>
            obtain ⟨s, b, g⟩ := sg
            simp only
            rw [evalWords_eq_wordsFrom, List.length_append, List.append_assoc]
      all_goals (simp only [evalWords, wordsFrom, nodeWordsAt]; simpa using evalWords_eq_wordsFrom acc es)

theorem wordsFrom_eq_flatten : ∀ (es : List ENode) (n : ℕ),
    wordsFrom Cat Ev K ws n es =
      (es.mapIdx fun k e => nodeWordsAt Cat Ev K ws (n + ((es.take k).map (nodeWordsLen Cat Ev K ws)).sum) e).flatten
  | [], _ => rfl
  | e :: es, n => by
      rw [wordsFrom, wordsFrom_eq_flatten es, List.mapIdx_cons, List.flatten_cons, length_nodeWordsAt]
      congr 1
      congr 1
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp [List.getElem_mapIdx, List.take_succ_cons, Nat.add_assoc]

/-- **The evaluation program of a record**: the program of `D⁺`, then the words of the island core of every node
written after the evaluation program before it. -/
theorem evalProgram_eq_flatten (r : Record) :
    Record.evalProgram Cat Ev K r = Cat.plusProgram r.program ++
      (r.exprs.mapIdx fun k e => nodeWordsAt Cat Ev K r.program (evalBase Cat Ev K r k) e).flatten := by
  unfold Record.evalProgram
  rw [evalWords_eq_wordsFrom, wordsFrom_eq_flatten]
  congr 2
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.getElem_mapIdx, evalBase_eq]

end Words

/-! ## The programs -/

section Prog

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)}
  (EP : Ev.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB)

/-- **The words of the island core of a node**, as a program (`nodeWordsAt` after the evaluation program before the
node). -/
def dWordsP : Program TX WordProgram TXB WPB :=
  ifProgram (isNatProgram (enodeTagP xE) 10)
    (ifProgram (isNatProgram (lengthProgram (dSrcP KP)) 1)
      (crossSeqProgram.comp (((dBaseP CP EP KP dZP).fanout (dListsP CP EP KP dZP)).fanout
        (mapWithProgram (flattenProgram (dListsP CP EP KP dZP)) ((portFstProgram (entProgram PortB)).fanout (portFstProgram (entProgram PortB))))))
      (constant _ WPB []))
    (constant _ WPB [])

theorem dWordsP_run (b : ℕ) (r : Record) (legsL : List (Option (List Item × List Item))) (j : ℕ)
    (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r) (hj : j < r.exprs.length) :
    (dWordsP CP EP KP dZP).run (txOf b r legsL j (r.exprs[j])) =
      nodeWordsAt Cat Ev K r.program (evalBase Cat Ev K r j) r.exprs[j] := by
  have hB := dBaseP_run CP EP KP dZP b r legsL j r.exprs[j] hZ
  have hE : xE.run (txOf b r legsL j (r.exprs[j])) = r.exprs[j] := rfl
  have hgetD : r.exprs.getD j (.cup 0) = r.exprs[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  generalize r.exprs[j] = e at hE hgetD hB ⊢
  cases e with
  | detached t w =>
      have hsrc := KP.detSrc_run t r.program w
      have hT : xTree.run (txOf b r legsL j (.detached t w)) = t := by simp [xTree, txOf, ENode.fields]
      have hW : xWs.run (txOf b r legsL j (.detached t w)) = r.program := by simp [xWs, xR, txOf]
      have hw : (numP xE 0).run (txOf b r legsL j (.detached t w)) = w := by simp [numP_run, xE, txOf, ENode.fields]
      have hS : (dSrcP KP).run (txOf b r legsL j (.detached t w)) = (K.detached t r.program w).src := by
        show KP.detSrc.run (xTree.run _, (xWs.run _, (numP xE 0).run _)) = _
        rw [hT, hW, hw, hsrc]
      have htag : (enodeTagP xE).run (txOf b r legsL j (.detached t w)) = 10 := rfl
      have hL : (lengthProgram (dSrcP KP)).run (txOf b r legsL j (.detached t w)) =
          (K.detached t r.program w).src.length := by rw [lengthProgram_run, hS]
      unfold dWordsP nodeWordsAt evalDetached
      rw [ifProgram_run, isNatProgram_run, htag, if_pos (by decide), ifProgram_run, isNatProgram_run, hL]
      rcases hm : (K.detached t r.program w).src with _ | ⟨m, _ | ⟨m', rest⟩⟩
      · simp only [hm]; simp [constant_run]
      · simp only [hm]
        have hM : (dMP KP).run (txOf b r legsL j (.detached t w)) = m := by
          rw [dMP, getDP_run, hS, hm]; rfl
        have hSd : (dSideP CP KP).run (txOf b r legsL j (.detached t w)) = Cat.side m := by
          rw [dSideP, Program.comp_run, hM, CP.side_run]
        have hTr : (dTreeP CP EP KP).run (txOf b r legsL j (.detached t w)) = Ev.gt (Cat.side m) t r.program := by
          show EP.gt.run ((dSideP CP KP).run _, (xTree.run _, xWs.run _)) = _
          rw [hSd, hT, hW, EP.gt_run]
        have hl := dListsP_run CP EP KP dZP (txOf b r legsL j (.detached t w))
        rw [hSd, hTr, hW, islandPortLists_congr _ _ _ _ (hZ j t w m hgetD hm)] at hl
        simp only [List.length_singleton, decide_true, ↓reduceIte, Program.comp_run, Program.fanout_run, hB, hl,
          mapWithProgram_run, flattenProgram_run, entProgram_run, portFstProgram_run, crossSeqProgram_run]
        refine crossNodesSeq_congr _ _ fun q hq => ?_
        have e : ((islandPortLists (Ev.leafP r.program) (Cat.colourLetter (Cat.side m) false)
            (Ev.decZ (Cat.side m)) (Ev.gt (Cat.side m) t r.program)).flatten.map fun a => (a.1, a.1)) =
            idTable (islandPortLists (Ev.leafP r.program) (Cat.colourLetter (Cat.side m) false)
              (Ev.decZ (Cat.side m)) (Ev.gt (Cat.side m) t r.program)) := rfl
        rw [e, tableAddr_idTable hq]
        rfl
      · simp only [hm]; simp [constant_run]
  | _ => simp [dWordsP, ifProgram_run, isNatProgram_run, enodeTagP, txOf, ENode.fields, constant_run, nodeWordsAt]

variable (flLetterP : Program Letter Word PB (listBitEncoding PB)) (b : ℕ)

/-- **The evaluation program of a record**, as a program on its encoding. -/
def evalProgramP : Program Record WordProgram recordData WPB :=
  appP (plusWsRP Cat flLetterP) (flatMapWithProgram (enumProgram (exprsP (Program.identity recordData)))
    ((dWordsP CP EP KP dZP).comp (siteCtxP b KP)))

/-- **The program prints the evaluation program of a record**, when the strings of the listed readouts are read and
the program of `D⁺` is read off the flattened letters. -/
theorem evalProgramP_run (wl : ℕ → Word) (hfl : ∀ a, flLetterP.run a = flatLetter wl a) (r : Record)
    (hflat : Cat.flat r.program = flatD wl r.program) (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r) :
    (evalProgramP CP EP KP dZP flLetterP b).run r = Record.evalProgram Cat Ev K r := by
  have hws : (plusWsRP Cat flLetterP).run r = Cat.plusProgram r.program := by
    rw [plusWsRP, Program.comp_run, eraseProgram_run,
      plusDecoP_runG Cat wl flLetterP (natProgram 0) hfl r (fun _ _ => 0) (fun _ _ _ _ => by simp [natProgram_run]) hflat,
      eraseDecorated_plusDeco Cat wl _ r.program hflat]
  have hnodes : (flatMapWithProgram (enumProgram (exprsP (Program.identity recordData)))
      ((dWordsP CP EP KP dZP).comp (siteCtxP b KP))).run r =
      (r.exprs.mapIdx fun k e => nodeWordsAt Cat Ev K r.program (evalBase Cat Ev K r k) e).flatten := by
    rw [flatMapWithProgram_run, enumProgram_run, exprsP_run, Program.identity_run, List.flatMap_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < r.exprs.length := by simpa using h2
    rw [List.getElem_map, List.getElem_mapIdx, List.getElem_mapIdx, Program.comp_run, siteCtxP_run]
    exact dWordsP_run CP EP KP dZP b r _ j hZ hj
  rw [evalProgram_eq_flatten, evalProgramP, appP_run, hws, hnodes]

end Prog

end SymPlGH.Paper.Section14Record
