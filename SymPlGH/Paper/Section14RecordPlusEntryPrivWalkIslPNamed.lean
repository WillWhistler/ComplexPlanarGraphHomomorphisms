module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPForms
public import SymPlGH.Paper.Section14RecordPlusEvalLayout

/-!
# The ports of the island cores of the evaluation of `D⁺` carry words on the names (Lemma 14.43)

The words of the island cores of the evaluation of a record are written one detached node after the other after the
program of `D⁺` (`evalWords`): the program of the evaluation is the program before the island core of a node, the
words of its port lists, and the words of the later cores (`evalProgram_split`, from `evalWords_append` and
`evalWords_prefix`). So on a program extending the program
of the evaluation every port of the island core of a detached node, at its own index, carries a word on a list of
names (`evalIsland_named`), when the ports of the letters and strips of its port lists, its bank port and the empty
word are nodes of the program of `D⁺` carrying words on the names.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)

/-- **The program of the evaluation around the island core of a detached node**: the program before the node, the
words of the port lists of its island core, and the words of the later cores. -/
theorem evalProgram_split (r : Record) {i : ℕ} {t : RTree} {w : ℕ} {sg : Bool × ℕ × GPTree}
    (hi : r.exprs[i]? = some (.detached t w)) (hsg : evalDetached Cat Ev K r.program t w = some sg) :
    ∃ m, Record.evalProgram Cat Ev K r =
      (evalWords Cat Ev K r.program (Cat.plusProgram r.program) (r.exprs.take i) ++
        crossNodesSeq id (evalBase Cat Ev K r i)
          (islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2)) ++ m := by
  have hlt : i < r.exprs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hget : r.exprs[i] = .detached t w := (List.getElem?_eq_some_iff.mp hi).2
  have hsplit : r.exprs = r.exprs.take i ++ (.detached t w :: r.exprs.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i r.exprs]
    rw [List.drop_eq_getElem_cons hlt, hget]
  unfold Record.evalProgram
  rw [hsplit, evalWords_append]
  rw [show r.exprs.take i ++ (.detached t w :: r.exprs.drop (i + 1)) = r.exprs from hsplit.symm]
  simp only [evalWords, hsg]
  exact evalWords_prefix Cat Ev K r.program _ _

/-- The letters of the word read at a port carry the names of the letters of the word at its node. -/
theorem mem_portWord_name {word : ℕ → Word} {p : ℕ × Bool} {x : Letter}
    (hx : x ∈ SymPlGH.Record.Direct.portWord word p) : ∃ y ∈ word p.1, y.1 = x.1 := by
  unfold SymPlGH.Record.Direct.portWord at hx
  split at hx
  · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, rfl⟩
  · exact ⟨x, hx, rfl⟩

/-- **The ports of the island core of a detached node carry words on the names**: on a program
extending the program of the evaluation, at the island core of a detached node at its own index, when the ports of its
port lists, its bank port and the empty word are nodes of the program of `D⁺` whose words carry the names. -/
theorem evalIsland_named (r : Record) (names : List ℕ) (ws : WordProgram)
    (hws : ∃ m, ws = Record.evalProgram Cat Ev K r ++ m) {i : ℕ} {t : RTree} {w : ℕ} {sg : Bool × ℕ × GPTree}
    {core : CExpr P.R.signature} (hi : r.exprs[i]? = some (.detached t w))
    (hsg : evalDetached Cat Ev K r.program t w = some sg)
    (hport : ∀ ξ ∈ islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2,
      ∀ p ∈ ξ, p.1 < (Cat.plusProgram r.program).length ∧
        ∀ x ∈ (Cat.plusProgram r.program).word p.1, x.1 ∈ names)
    (hbank : (Ev.bankP r.program sg.2.1).1 < (Cat.plusProgram r.program).length ∧
      ∀ x ∈ (Cat.plusProgram r.program).word (Ev.bankP r.program sg.2.1).1, x.1 ∈ names)
    (hempty : Cat.emptyAddr r.program < (Cat.plusProgram r.program).length ∧
      ∀ x ∈ (Cat.plusProgram r.program).word (Cat.emptyAddr r.program), x.1 ∈ names)
    (hcr : islandCore (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
        (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1))
        (Ev.bankP r.program sg.2.1) (sg.2.2.toG (Cat.plusProgram r.program).word (Ev.decL sg.1) (Ev.decZ sg.1)) =
          some core) :
    core.AddrsIn (NamedW names ws) := by
  set A := evalWords Cat Ev K r.program (Cat.plusProgram r.program) (r.exprs.take i) with hA
  set PL := islandPortLists (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2 with hPL
  have hbase : evalBase Cat Ev K r i = A.length := rfl
  obtain ⟨m₀, hm₀⟩ := evalWords_prefix Cat Ev K r.program (Cat.plusProgram r.program) (r.exprs.take i)
  obtain ⟨m, hm⟩ := evalProgram_split Cat Ev K r hi hsg
  obtain ⟨m', rfl⟩ := hws
  rw [hm, hbase]
  have hPlen : (Cat.plusProgram r.program).length ≤ A.length := by
    rw [hA, hm₀, List.length_append]; omega
  have hAw : ∀ a, a < (Cat.plusProgram r.program).length → A.word a = (Cat.plusProgram r.program).word a := by
    intro a ha
    rw [hA, hm₀]
    exact WordProgram.word_append _ _ ha
  -- a node of the program of `D⁺` carrying the names
  have hold : ∀ a, a < (Cat.plusProgram r.program).length → (∀ x ∈ (Cat.plusProgram r.program).word a, x.1 ∈ names) →
      NamedW names ((A ++ crossNodesSeq id A.length PL) ++ m ++ m') a := by
    intro a ha hn x hx
    rw [WordProgram.word_append _ _ (by simp only [List.length_append]; omega), WordProgram.word_append _ _
      (by simp only [List.length_append]; omega), WordProgram.word_append _ _ (by omega),
      hAw a ha] at hx
    exact hn x hx
  -- a written word of the core
  have hwr : ∀ k, k < PL.length → NamedW names ((A ++ crossNodesSeq id A.length PL) ++ m ++ m')
      (islandAddr (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) A.length sg.2.2 k) := by
    intro k hk x hx
    obtain ⟨ξ, hξ⟩ : ∃ ξ, PL[k]? = some ξ := ⟨PL[k], List.getElem?_eq_getElem hk⟩
    have hlt := (crossSeqAddress_lt id A.length PL k hk).2
    have hwk := word_islandAddr (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) A sg.2.2
      (fun ξ' hξ' e he => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact (hport ξ' hξ' p hp).1.trans_le hPlen) k ξ hξ
    unfold islandAddr at hx hwk
    rw [← hPL] at hx hwk
    rw [WordProgram.word_append _ _ (by simp only [List.length_append] at hlt ⊢; omega), WordProgram.word_append _ _
      (by simp only [List.length_append] at hlt ⊢; omega)] at hx
    rw [hwk] at hx
    simp only [SymPlGH.Record.Direct.crossWord, List.mem_flatMap] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    obtain ⟨y, hy, hyx⟩ := mem_portWord_name hxp
    have hpm := hport ξ (List.mem_of_getElem? hξ) p hp
    rw [hAw _ hpm.1] at hy
    rw [← hyx]
    exact hpm.2 y hy
  have hroot : 0 < PL.length := by simp [hPL, islandPortLists]
  -- the ports of the dual strand and of the strand are in the root list
  have hrootL : PL[0]? = some [Ev.leafP r.program ((Cat.colourLetter sg.1 false).1, !(Cat.colourLetter sg.1 false).2),
      Ev.leafP r.program (Cat.colourLetter sg.1 false)] := by simp [hPL, islandPortLists]
  have hmem0 := List.mem_of_getElem? hrootL
  refine addrsIn_islandCore _ hcr (hold _ hbank.1 hbank.2) (hwr 0 hroot) (hwr 1 (by simp [hPL, islandPortLists]))
    (hwr 2 (by simp [hPL, islandPortLists])) ?_ ?_ (hold _ hempty.1 hempty.2) ?_
  · have h := hport _ hmem0
      (Ev.leafP r.program ((Cat.colourLetter sg.1 false).1, !(Cat.colourLetter sg.1 false).2)) (by simp)
    exact hold _ h.1 h.2
  · have h := hport _ hmem0 (Ev.leafP r.program (Cat.colourLetter sg.1 false)) (by simp)
    exact hold _ h.1 h.2
  · intro j hj
    refine hwr (3 + j) ?_
    rw [GPTree.islandWords_toG] at hj
    simp only [hPL, islandPortLists, List.length_append, length_islandLists]
    simp
    omega

end SymPlGH.Paper.Section14Record
