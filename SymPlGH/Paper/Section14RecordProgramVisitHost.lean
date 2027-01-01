module

public import SymPlGH.Paper.Section14RecordProgramVisitKeys
public import SymPlGH.Paper.Section14RecordProgramClearData
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitDefs

/-!
# The face of the walk and the visited corners by machines (proof of Theorem 14.10, `The diagram`)

The face `F₁` of the walk (`WBVisitKeys.host`) is the orbit of `R i` under `F` up to its first return
(`cycleFrom_eq`), read off the orbit (`hostP`). A tree is a ghost when its tokens fold to it (`ghostAlg`); the ghost
roots, the roots and the visited corners are tests on the vertex trees (`ghostRootP`, `isRootP`, `visitedP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run eqP eqP_run dropP dropP_run takeP takeP_run idxOfProgram idxOfProgram_run
  memP memP_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run isNatProgram isNatProgram_run notP notP_run ltP ltP_run)

/-! ## The face of the walk -/

theorem orbit_drop_one (f : ℕ → ℕ) (x n : ℕ) :
    ((List.range (n + 1)).map fun k => f^[k] x).drop 1 = (List.range n).map fun k => f^[k + 1] x := by
  rw [List.range_succ_eq_map]
  simp [Function.comp_def]

/-- **The cycle of `f` through `x` is its orbit up to the first return.** -/
theorem cycleFrom_eq (f : ℕ → ℕ) (x n : ℕ) :
    cycleFrom f x n = ((List.range (n + 1)).map fun k => f^[k] x).take
      (if ((List.range n).map fun k => f^[k + 1] x).idxOf x < n then
        ((List.range n).map fun k => f^[k + 1] x).idxOf x + 1 else n) := by
  unfold cycleFrom cyclePeriod
  rw [find?_range_beq (fun k => f^[k + 1] x) x n]
  by_cases hm : x ∈ (List.range n).map fun k => f^[k + 1] x
  · have hlt := List.idxOf_lt_length_of_mem hm
    rw [List.length_map, List.length_range] at hlt
    rw [if_pos hm, if_pos hlt, Option.map_some, Option.getD_some, ← List.map_take, List.take_range]
    congr 2
    omega
  · have he : ((List.range n).map fun k => f^[k + 1] x).idxOf x = n := by
      rw [List.idxOf_eq_length hm, List.length_map, List.length_range]
    rw [if_neg hm, he, if_neg (lt_irrefl n), Option.map_none, Option.getD_none, ← List.map_take, List.take_range]
    congr 2
    omega

section Host

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (iV : Program I ℕ eI NB)

/-- **The face of the walk** (`WBVisitKeys.host`), by a machine. -/
def hostP : Program I (List ℕ) eI LNB :=
  let x := RP (graphP r) iV
  let O := orbitFP (graphP r) x
  let d := idxOfProgram x (dropP (natProgram 1) O)
  let n := countP (graphP r)
  takeP (ifProgram (ltP d n) (addP d (natProgram 1)) n) O

theorem hostP_run (j : I) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) (V : WBVisitKeys)
    (hV : iV.run j = V.i) : (hostP r iV).run j = V.host (r.run j) := by
  have hm : min ((r.run j).graph.count + 1) ((r.run j).graph.left.length + 2) = (r.run j).graph.count + 1 := by
    omega
  have ho : ∀ (f : ℕ → ℕ) (x : ℕ), (r.run j).graph.orbit f x =
      (List.range ((r.run j).graph.count + 1)).map fun k => f^[k] x := by
    intro f x; unfold DartCode.orbit; rw [hm]
  unfold WBVisitKeys.host
  rw [cycleFrom_eq]
  simp only [hostP, takeP_run, ifProgram_run, ltP_run, idxOfProgram_run, RP_run, graphP_run, dropP_run, natProgram_run,
    orbitFP_run, ho, countP_run, addP_run, hV, orbit_drop_one]
  simp only [decide_eq_true_eq]

end Host

/-! ## Ghost trees -/

/-- **The fold of the ghost test.** -/
def ghostAlg : FoldAlg Bool ℕ BB NB where
  v₀ := false
  eqP := (isNatProgram (lengthProgram (projectFirst (listBitEncoding BB) NB)) 0).fanout (projectSecond _ NB)
  crossProgram := ((projectFirst BB NB).comp (projectSecond _ _)).fanout ((projectSecond BB NB).comp (projectSecond _ _))
  readoutP := (constant _ BB false).fanout (projectSecond _ NB)
  cornerP := (constant _ BB false).fanout (projectSecond NB NB)

mutual
theorem ghostAlg_tree : ∀ (t : RTree) (s : ℕ), ghostAlg.tree t s = (t.isGhostR, s)
  | .equality cs, s => by
    rw [FoldAlg.tree, ghostAlg_forest cs s]
    rcases cs with _ | ⟨t, rest⟩
    · simp [ghostAlg, RTree.isGhostR, RForest.trees]
    · simp [ghostAlg, RTree.isGhostR, RForest.trees]
  | .crossing key p inv c, s => by
    rw [FoldAlg.tree, ghostAlg_tree c s]
    simp [ghostAlg, RTree.isGhostR]
  | .readout key k p d, s => by simp [FoldAlg.tree, ghostAlg, RTree.isGhostR]
  | .corner c, s => by simp [FoldAlg.tree, ghostAlg, RTree.isGhostR]

theorem ghostAlg_forest : ∀ (cs : RForest) (s : ℕ), ghostAlg.forest cs s = (cs.trees.map RTree.isGhostR, s)
  | .nil, s => rfl
  | .cons t rest, s => by
    simp only [FoldAlg.forest, ghostAlg_tree t s, ghostAlg_forest rest s, RForest.trees, List.map_cons]
end

theorem ghostGood (M k : ℕ) : ghostAlg.FoldGood M (fun _ _ => True) (fun _ s => s = k) (fun _ => 0) 1 where
  monoV := fun _ _ h => h
  monoS := fun _ _ h => h
  v₀ := fun _ => trivial
  eq := by intro n vs s _ hs; exact ⟨trivial, by simpa [ghostAlg] using hs⟩
  cross := by intro n f v s _ _ _ hs; exact ⟨trivial, by simpa [ghostAlg] using hs⟩
  readout := by intro n f s _ _ _ _ hs; exact ⟨trivial, by simpa [ghostAlg] using hs⟩
  corner := by intro n x s _ hs; exact ⟨trivial, by simpa [ghostAlg] using hs⟩
  μv₀ := by simp
  μeq := by intros; simp
  μcross := by intros; simp
  μreadout := by intros; simp
  μcorner := by intros; simp

/-- The budget of the ghost test. -/
def ghA : ℕ := 10 ^ 6 * 200 ^ 4

/-- **The ghost test of a tree** (`RTree.isGhostR`). -/
def isGhostP : Program RTree Bool rtreeBits BB :=
  (projectFirst BB NB).comp ((ghostAlg.treeP 0 ghA 4).comp ((Program.identity rtreeBits).fanout (constant _ NB 0)))

theorem isGhostP_run (t : RTree) : isGhostP.run t = t.isGhostR := by
  set sz := (FoldAlg.foldTreeInBits NB).size (t, 0) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set W := 200 * (sz + 1) with hW
  have hsz' : sz = 2 * LNB.size t.code + 1 + NB.size 0 := by
    simp only [hsz, FoldAlg.foldTreeInBits, prodBitEncoding_size]; rfl
  have h0 : NB.size 0 = 0 := by rw [natBitEncoding_size_eq_natSize]; rfl
  have hL : t.code.length ≤ LNB.size t.code := length_le_listBitEncodingSize natBitEncoding t.code
  have hm : Nat.size (t.code.foldr max 0) ≤ sz := by
    rcases foldr_max_mem t.code with h | h
    · rw [h]; simp
    · have := elementSize_le_listBitEncodingSize natBitEncoding h
      rw [natBitEncoding_size_eq_natSize] at this
      change Nat.size _ ≤ LNB.size t.code at this
      omega
  have hMs : Nat.size M ≤ sz + 1 := by
    show Nat.size (t.code.foldr max 0 + 1) ≤ sz + 1
    have := natSize_add_le (t.code.foldr max 0) 1
    have : Nat.size 1 = 1 := by decide
    omega
  have hrun := ghostAlg.treeP_run 0 ghA 4 t 0 M W (ghostGood M 0) rfl (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v _ _ => by
      have : BB.size v ≤ 3 := by cases v <;> decide
      omega)
    (fun n hn s' hs' => by subst hs'; rw [h0]; exact Nat.zero_le _)
    (by
      have hb := cr_budget_poly W (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length W ≤
          2 * (2 * (W * (W + 1) + 1)) + 1 +
            (2 * (2 * (W * (16 * (W + 1) + 2 * (W * (crB W + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (crB W + 1) + 1 + crB W)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ W := by omega
        have hs : Nat.size M ≤ W := by omega
        have hc : W ≤ crB W := by unfold crB; omega
        gcongr
      have e : 10 ^ 6 * W ^ 4 = ghA * (sz + 1) ^ 4 := by rw [hW]; unfold ghA; ring
      rw [← hsz]
      omega)
  have e : isGhostP.run t = (ghostAlg.tree t 0).1 := by
    simp only [isGhostP, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run, hrun]
    rfl
  rw [e, ghostAlg_tree]

/-! ## The corners -/

theorem any_eq_mem_ones {α : Type} (p : α → Bool) (l : List α) :
    l.any p = decide (1 ∈ l.map fun a => if p a then 1 else 0) := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

section Corners

variable {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData)

/-- **The corner at a dart is a ghost root** (`WBVisitKeys.ghostRoot`). -/
def ghostRootP (x : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  let v : Program ((ℕ × RTree) × J) (ℕ × RTree) (prodBitEncoding vtreeBits eJ) vtreeBits := entProgram _
  memP (natProgram 1) (mapWithProgram (vertexTreesP r) (ifProgram (SymPlGH.Record.Direct.CompileProg.andP
    (eqP ((projectFirst NB rtreeBits).comp v) (inProgram x)) (isGhostP.comp ((projectSecond NB rtreeBits).comp v)))
    (natProgram 1) (natProgram 0)))

theorem ghostRootP_run (x : Program J ℕ eJ NB) (j : J) :
    (ghostRootP r x).run j = WBVisitKeys.ghostRoot (r.run j) (x.run j) := by
  unfold WBVisitKeys.ghostRoot
  rw [any_eq_mem_ones]
  simp only [ghostRootP, memP_run, natProgram_run, mapWithProgram_run, vertexTreesP_run]
  congr 2
  apply List.map_congr_left
  intro v _
  simp only [ifProgram_run, SymPlGH.Record.Direct.CompileProg.andP_run, eqP_run, Program.comp_run, projectFirst_run,
    entProgram_run, inProgram_run, isGhostP_run, projectSecond_run, natProgram_run, Bool.and_eq_true, beq_iff_eq]
  by_cases h : v.1 = x.run j <;> simp [h]

/-- **The dart is the root dart of a vertex tree** (`WBVisitKeys.isRoot`). -/
def isRootP (x : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  memP x (mapWithProgram (vertexTreesP r) ((projectFirst NB rtreeBits).comp (entProgram vtreeBits)))

theorem isRootP_run (x : Program J ℕ eJ NB) (j : J) : (isRootP r x).run j = WBVisitKeys.isRoot (r.run j) (x.run j) := by
  unfold WBVisitKeys.isRoot
  simp only [isRootP, memP_run, mapWithProgram_run, vertexTreesP_run, Program.comp_run, projectFirst_run, entProgram_run]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true, List.mem_map]
  simp only [beq_iff_eq]

/-- **The corner at a dart is visited** (`WBVisitKeys.visited`), with the face of the walk `host` and the deleted
corner `kb`. -/
def visitedP (host : Program J (List ℕ) eJ LNB) (kb x : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  SymPlGH.Record.Direct.CompileProg.andP
    (SymPlGH.Record.Direct.CompileProg.andP (memP (LP (graphP r) x) host) (notP (eqP x kb)))
    (notP (ghostRootP r x))

theorem visitedP_run (host : Program J (List ℕ) eJ LNB) (kb x : Program J ℕ eJ NB) (j : J) (V : WBVisitKeys)
    (hh : host.run j = V.host (r.run j)) (hk : kb.run j = V.kb (r.run j)) :
    (visitedP r host kb x).run j = V.visited (r.run j) (x.run j) := by
  unfold WBVisitKeys.visited
  simp only [visitedP, SymPlGH.Record.Direct.CompileProg.andP_run, memP_run, LP_run, graphP_run, hh, notP_run,
    eqP_run, hk, ghostRootP_run]
  by_cases h : x.run j = V.kb (r.run j) <;> simp [h]

end Corners

end SymPlGH.Paper.Section14Record
