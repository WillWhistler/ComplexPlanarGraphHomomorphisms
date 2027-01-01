module

public import SymPlGH.Paper.Section14RecordProgramVacTrees
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOp
public import SymPlGH.Paper.Section14RecordMoveWBTermStages

/-!
# The data of the host visit by machines (proof of Theorem 14.10, `The diagram`)

Whether a stack stands on the stem of the deleted `Q` (`Record.hasQ`) and the data of the visit
(`Record.wbVisitKeys`) are read off the first tokens of the tree on the stem (`stemCode`): the tokens of the tree of
the vertex of `φ i`, from its first further leg on when it is an equality tensor with further legs
(`hasQ_eq`, `wbVisitKeys_eq`). `hasQP` and `visitKeysP` compute them (`hasQP_run`, `visitKeysP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run eqP eqP_run dropP dropP_run listMaxProgram listMaxProgram_run flattenProgram
  flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run isNatProgram isNatProgram_run notP notP_run)

/-- The tokens of the tree on the stem: from the first further leg on, for an equality tensor with further legs. -/
def stemCode (l : List ℕ) : List ℕ := if l.getD 0 0 = 0 ∧ l.getD 1 0 ≠ 0 then l.drop 2 else l

theorem RForest.length_cons_ne (t : RTree) (rest : RForest) : (RForest.cons t rest).length ≠ 0 := by
  simp [RForest.length]

/-- **Whether a stack stands on the stem, from the tokens.** -/
theorem hasQ_eq (r : Record) (i : ℕ) :
    r.hasQ i = decide ((stemCode (r.wbTreeAt (r.graph.F i)).code).getD 0 0 = 1) := by
  unfold Record.hasQ
  generalize r.wbTreeAt (r.graph.F i) = t
  rcases t with cs | ⟨k, p, inv, c⟩ | ⟨a, b, c, d⟩ | c
  · rcases cs with _ | ⟨T, rest⟩
    · simp [stemCode, RTree.code, RForest.code, RForest.length]
    · have hl := RForest.length_cons_ne T rest
      simp only [RTree.code, stemCode, List.getD_cons_zero, List.getD_cons_succ, ne_eq, hl, not_false_eq_true,
        and_self, ite_true, List.drop_succ_cons, List.drop_zero, RForest.code]
      rcases T with cs' | ⟨k, p, inv, c⟩ | ⟨a, b, c, d⟩ | c <;> simp [RTree.code]
  · simp [stemCode, RTree.code]
  · simp [stemCode, RTree.code]
  · simp [stemCode, RTree.code]

/-- **The data of the visit, from the tokens.** -/
theorem wbVisitKeys_eq (r : Record) (i : ℕ) :
    r.wbVisitKeys i =
      if (stemCode (r.wbTreeAt (r.graph.F i)).code).getD 0 0 = 1 then
        ⟨i, (stemCode (r.wbTreeAt (r.graph.F i)).code).getD 1 0, (stemCode (r.wbTreeAt (r.graph.F i)).code).getD 2 0,
          r.visitKeyBound⟩
      else ⟨i, 0, 0, r.visitKeyBound⟩ := by
  unfold Record.wbVisitKeys Record.stemQ
  generalize r.wbTreeAt (r.graph.F i) = t
  rcases t with cs | ⟨k, p, inv, c⟩ | ⟨a, b, c, d⟩ | c
  · rcases cs with _ | ⟨T, rest⟩
    · simp [stemCode, RTree.code, RForest.code, RForest.length]
    · have hl := RForest.length_cons_ne T rest
      simp only [RTree.code, stemCode, List.getD_cons_zero, List.getD_cons_succ, ne_eq, hl, not_false_eq_true,
        and_self, ite_true, List.drop_succ_cons, List.drop_zero, RForest.code]
      rcases T with cs' | ⟨k, p, inv, c⟩ | ⟨a, b, c, d⟩ | c <;> simp [RTree.code]
  · simp [stemCode, RTree.code]
  · simp [stemCode, RTree.code]
  · simp [stemCode, RTree.code]

section Machines

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)

/-- The tokens of the tree on the stem, by a machine. -/
def stemCodeP : Program I (List ℕ) eI LNB :=
  let l := rtreeCodeP (vtTreeP r i)
  ifProgram (SymPlGH.Record.Direct.CompileProg.andP (isNatProgram (getDP (natProgram 0) l 0) 0)
      (notP (isNatProgram (getDP (natProgram 1) l 0) 0)))
    (dropP (natProgram 2) l) l

theorem stemCodeP_run (j : I) : (stemCodeP r i).run j = stemCode ((r.run j).wbTreeAt ((r.run j).graph.F (i.run j))).code := by
  simp only [stemCodeP, ifProgram_run, SymPlGH.Record.Direct.CompileProg.andP_run, isNatProgram_run, getDP_run, natProgram_run,
    rtreeCodeP_run, vtTreeP_run, notP_run, dropP_run, stemCode]
  unfold DartCode.vacPhi
  split_ifs <;> simp_all

/-- **Whether a stack stands on the stem** (`Record.hasQ`). -/
def hasQP : Program I Bool eI BB := isNatProgram (getDP (natProgram 0) (stemCodeP r i) 0) 1

theorem hasQP_run (j : I) : (hasQP r i).run j = (r.run j).hasQ (i.run j) := by
  rw [hasQ_eq]
  simp [hasQP, stemCodeP_run]

/-- One above every key of the trees (`Record.visitKeyBound`). -/
def visitKeyBoundP : Program I ℕ eI NB :=
  addP (listMaxProgram (flattenProgram ((mapFramedList keysProgram).comp (rtreesP r)))) (natProgram 1)

theorem visitKeyBoundP_run (j : I) : (visitKeyBoundP r).run j = (r.run j).visitKeyBound := by
  simp only [visitKeyBoundP, addP_run, listMaxProgram_run, flattenProgram_run, Program.comp_run, Function.comp_apply,
    mapFramedList_run, rtreesP_run, natProgram_run, Record.visitKeyBound, List.flatMap_def]
  rw [show keysProgram.run = RTree.keys from funext keysProgram_run]

/-- The encoding of the data of a visit. -/
abbrev vkBits : BitEncoding (ℕ × ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The data of a visit as a tuple. -/
def WBVisitKeys.tuple (V : WBVisitKeys) : ℕ × ℕ × ℕ × ℕ := (V.i, V.kQ, V.PQ, V.b)

/-- **The data of the visit** (`Record.wbVisitKeys`), by a machine. -/
def visitKeysP : Program I (ℕ × ℕ × ℕ × ℕ) eI vkBits :=
  let s := stemCodeP r i
  i.fanout ((ifProgram (hasQP r i) (getDP (natProgram 1) s 0) (natProgram 0)).fanout
    ((ifProgram (hasQP r i) (getDP (natProgram 2) s 0) (natProgram 0)).fanout (visitKeyBoundP r)))

theorem visitKeysP_run (j : I) : (visitKeysP r i).run j = ((r.run j).wbVisitKeys (i.run j)).tuple := by
  rw [wbVisitKeys_eq]
  simp only [visitKeysP, Program.fanout_run, ifProgram_run, hasQP_run, hasQ_eq, getDP_run, natProgram_run, stemCodeP_run,
    visitKeyBoundP_run]
  split_ifs <;> simp_all [WBVisitKeys.tuple]

end Machines

end SymPlGH.Paper.Section14Record
