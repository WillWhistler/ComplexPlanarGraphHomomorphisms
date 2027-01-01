module

public import SymPlGH.Paper.Section14RecordPlusRunsChainEnds
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs
public import SymPlGH.Paper.Section14RecordProgramEntrance
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenamePlus
public import SymPlGH.Even.Direct.Core.CoreNesting
public import SymPlGH.Evaluation.Odd.Record.Even.EvenNodeSlots

/-!
# The pieces of the ribbons of `D⁺` as programs: roots and slots (Section 14.10, 'Runs and ribbons')

The ribbon of a flattened node `X` is spliced from its pieces: its occurrences that no flattened parent contains (the
direct roots, `Record.directRoots`) and its child slots in the flattened parents (`Record.flatSlots`,
`Record.slotOf`). These are computed here by programs over one context: the program of the expansion, the lengths of
its words (`wordLens`, never the words), the number of flattened nodes and the tokens of the expansion.

* `flatRoots` needs three levels of the program of the expansion (`flatRoots_plus_three`): below `n0` it stops, up to
  `n1` the nodes are the empty node and the letters, up to `2 n1` the duals of earlier nodes, and the remaining nodes
  are concatenations of nodes below `2 n1`. Its levels are programs (`frP`, `frP_run`).
* The leaves of an expression with their numbers are read off its tokens (`leavesFrom_tokens`), and their ports off
  the lengths of the words (`leafPorts_eq`).
* `directRootsP`, `slotOfP`, `flatSlotsP`, with `directRootsP_run`, `slotOfP_run`, `flatSlotsP_run`.

Occurrences are written as tuples (`OccBlock.code`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run andP andP_run wordNodeCodeProgram
  wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run idxsProgram idxsProgram_run wordLens wordLensProgram
  wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run notP notP_run addP addP_run subP subP_run optCaseE optCaseE_run)

/-! ## Codes of occurrences -/

/-- The tuple of an occurrence. -/
abbrev OB := ℕ × ℕ × ℕ × Bool

/-- The encoding of the tuple of an occurrence. -/
abbrev OBB : BitEncoding OB := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB))

/-- **The tuple of an occurrence**: its leaf, port, offset and reversal. -/
def OccBlock.code (B : OccBlock) : OB := (B.leaf, B.port, B.off, B.rev)

/-- The occurrence of a tuple. -/
def OccBlock.ofCode (x : OB) : OccBlock := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩

@[simp] theorem OccBlock.ofCode_code (B : OccBlock) : OccBlock.ofCode B.code = B := rfl

@[simp] theorem OccBlock.code_ofCode (x : OB) : (OccBlock.ofCode x).code = x := rfl

theorem OccBlock.code_injective : Function.Injective OccBlock.code := fun a b h => by
  rw [← OccBlock.ofCode_code a, ← OccBlock.ofCode_code b, h]

/-! ## `flatRoots` at the program of the expansion needs three levels -/

section Three

variable {P : PlusData} (Cat : PlusCatalogue P) (w : WordProgram)

/-- The depth of a node of the program of the expansion above the flattened nodes. -/
def PlusCatalogue.plusRank (a : ℕ) : ℕ :=
  if a < Cat.n1 w then 1 else if a < 2 * Cat.n1 w then 2 else 3

theorem n0_lt_n1_plus : Cat.n0 w < Cat.n1 w := by unfold PlusCatalogue.n1; omega

theorem getD_low_ge (a : ℕ) (h0 : Cat.n0 w ≤ a) (h1 : a < Cat.n1 w) :
    (Cat.plusProgram w).getD a .empty = .empty ∨ ∃ c o, (Cat.plusProgram w).getD a .empty = .letter c o := by
  rw [Cat.getD_low w a h1]
  unfold PlusCatalogue.lowNodes
  have hf : (Cat.flat w).length = Cat.n0 w := rfl
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hf]
  rcases Nat.lt_or_ge (a - Cat.n0 w) 1 with h | h
  · left
    rw [show a - Cat.n0 w = 0 by omega]
    rfl
  · right
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    have hl : a - Cat.n0 w - ([WordNode.empty] : WordProgram).length < Cat.letters.length := by
      simp only [List.length_singleton]
      unfold PlusCatalogue.n1 at h1
      omega
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]
    exact ⟨_, _, rfl⟩

theorem leafAddr_lt_two (a : Letter) : Cat.leafAddr w a < 2 * Cat.n1 w := by
  have : Cat.letters.idxOf a ≤ Cat.letters.length := List.idxOf_le_length
  unfold PlusCatalogue.leafAddr PlusCatalogue.n1
  omega

theorem portNode_lt_two (q : ℕ) (b : Bool) (hq : q < Cat.n1 w) : Cat.portNode w q b < 2 * Cat.n1 w := by
  unfold PlusCatalogue.portNode PlusCatalogue.dualAddr
  cases b <;> simp <;> omega

/-- The nodes of the program of the expansion from `2 n1` on: concatenations of two nodes below `2 n1`, or empty. -/
theorem getD_high_cat (a : ℕ) (ha : 2 * Cat.n1 w ≤ a) :
    (Cat.plusProgram w).getD a .empty = .empty ∨
      ∃ x y, (Cat.plusProgram w).getD a .empty = .cat x y ∧ x < 2 * Cat.n1 w ∧ y < 2 * Cat.n1 w := by
  have hL := Cat.letters_pos
  by_cases h18 : a < 18 * Cat.n1 w
  · right
    obtain ⟨q, r, hq, hr, rfl⟩ : ∃ q r, q < Cat.n1 w ∧ r < 16 ∧ a = 2 * Cat.n1 w + (16 * q + r) :=
      ⟨(a - 2 * Cat.n1 w) / 16, (a - 2 * Cat.n1 w) % 16, by omega, Nat.mod_lt _ (by omega), by omega⟩
    rw [Cat.getD_cat w q r hq hr]
    unfold PlusCatalogue.catNodes
    have hp0 := portNode_lt_two Cat w q false hq
    have hp1 := portNode_lt_two Cat w q true hq
    have hl : ∀ s c, Cat.leafAddr w (Cat.colourLetter s c) < 2 * Cat.n1 w := fun s c => leafAddr_lt_two Cat w _
    interval_cases r <;>
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
        List.getElem_cons_zero, List.getElem_cons_succ] <;>
      exact ⟨_, _, rfl, by first | exact hl _ _ | exact hp0 | exact hp1, by first | exact hl _ _ | exact hp0 | exact hp1⟩
  · by_cases hT : a < 18 * Cat.n1 w + 4 * Cat.letters.length * Cat.n1 w
    · right
      obtain ⟨q, r, hq, hr, rfl⟩ : ∃ q r, q < Cat.n1 w ∧ r < 4 * Cat.letters.length ∧
          a = 18 * Cat.n1 w + (4 * Cat.letters.length * q + r) := by
        refine ⟨(a - 18 * Cat.n1 w) / (4 * Cat.letters.length), (a - 18 * Cat.n1 w) % (4 * Cat.letters.length),
          ?_, Nat.mod_lt _ (by omega), ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega)]
          have : 4 * Cat.letters.length * Cat.n1 w = Cat.n1 w * (4 * Cat.letters.length) := Nat.mul_comm _ _
          omega
        · have := Nat.div_add_mod (a - 18 * Cat.n1 w) (4 * Cat.letters.length)
          omega
      rw [Cat.getD_trans w q r hq hr]
      have hmem : (Cat.transNodes w q)[r]'(by rw [Cat.length_transNodes]; exact hr) ∈ Cat.transNodes w q :=
        List.getElem_mem _
      generalize (Cat.transNodes w q)[r]'(by rw [Cat.length_transNodes]; exact hr) = nd at hmem ⊢
      unfold PlusCatalogue.transNodes at hmem
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hp0 := portNode_lt_two Cat w q false hq
      have hp1 := portNode_lt_two Cat w q true hq
      rcases hmem with ⟨l, -, rfl | rfl⟩ | ⟨l, -, rfl | rfl⟩ <;>
        exact ⟨_, _, rfl, by first | exact leafAddr_lt_two Cat w _ | exact hp0 | exact hp1,
          by first | exact leafAddr_lt_two Cat w _ | exact hp0 | exact hp1⟩
    · left
      exact Cat.getD_high w a (by omega)

abbrev fr (u a : ℕ) : List (ℕ × ℕ × Bool) := flatRoots (Cat.plusProgram w) (Cat.n0 w) u a

theorem flatRoots_plus_one (a u v : ℕ) (ha : a < Cat.n1 w) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    fr Cat w u a = fr Cat w v a := by
  obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  simp only [fr, flatRoots]
  by_cases h0 : a < Cat.n0 w
  · simp [h0]
  simp only [h0, ite_false]
  rcases getD_low_ge Cat w a (by omega) ha with h | ⟨c, o, h⟩ <;> rw [h]

theorem flatRoots_plus_two (a u v : ℕ) (ha : a < 2 * Cat.n1 w) (hu : 2 ≤ u) (hv : 2 ≤ v) :
    fr Cat w u a = fr Cat w v a := by
  by_cases hn1 : a < Cat.n1 w
  · exact flatRoots_plus_one Cat w a u v hn1 (by omega) (by omega)
  obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  have h0 : ¬ a < Cat.n0 w := by have := n0_lt_n1_plus Cat w; omega
  simp only [fr, flatRoots, h0, ite_false]
  have hq : a - Cat.n1 w < Cat.n1 w := by omega
  have hd := Cat.getD_dual w (a - Cat.n1 w) hq
  rw [show Cat.n1 w + (a - Cat.n1 w) = a by omega] at hd
  rw [hd]
  have e := flatRoots_plus_one Cat w (a - Cat.n1 w) u v hq (by omega) (by omega)
  simp only [fr] at e
  simp only [e]

/-- **The levels of `flatRoots` at the program of the expansion**: any two fuels at least the depth of the node give
the same maximal flattened nodes. -/
theorem flatRoots_plus_fuel (a u v : ℕ) (hu : Cat.plusRank w a ≤ u) (hv : Cat.plusRank w a ≤ v) :
    fr Cat w u a = fr Cat w v a := by
  unfold PlusCatalogue.plusRank at hu hv
  by_cases hn2 : a < 2 * Cat.n1 w
  · by_cases hn1 : a < Cat.n1 w
    · simp only [hn1, ite_true] at hu hv
      exact flatRoots_plus_one Cat w a u v hn1 hu hv
    · simp only [hn1, hn2, ite_true, ite_false] at hu hv
      exact flatRoots_plus_two Cat w a u v hn2 hu hv
  simp only [hn2, ite_false] at hu hv
  have hn1 : ¬ a < Cat.n1 w := by omega
  simp only [hn1, ite_false] at hu hv
  obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  have h0 : ¬ a < Cat.n0 w := by have := n0_lt_n1_plus Cat w; omega
  simp only [fr, flatRoots, h0, ite_false]
  rcases getD_high_cat Cat w a (by omega) with h | ⟨x, y, h, hx, hy⟩
  · rw [h]
  · rw [h]
    have ex := flatRoots_plus_two Cat w x u v hx (by omega) (by omega)
    have ey := flatRoots_plus_two Cat w y u v hy (by omega) (by omega)
    simp only [fr] at ex ey
    simp only [ex, ey]

/-- **`flatRoots` at the program of the expansion needs three levels.** -/
theorem flatRoots_plus_three (a : ℕ) :
    flatRoots (Cat.plusProgram w) (Cat.n0 w) (a + 1) a = flatRoots (Cat.plusProgram w) (Cat.n0 w) 3 a := by
  have h1 : 1 ≤ Cat.n1 w := by unfold PlusCatalogue.n1; omega
  apply flatRoots_plus_fuel
  · unfold PlusCatalogue.plusRank; split_ifs <;> omega
  · unfold PlusCatalogue.plusRank; split_ifs <;> omega

end Three

/-! ## The leaves of an expression from its tokens -/

section Leaves

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

theorem filter_letterToks (ls : List (Fin n)) : (ls.map CExpr.letterTok).filter isLeafTok = [] := by
  induction ls with
  | nil => rfl
  | cons a ls ih => simp [List.filter_cons, ih, isLeafTok]

theorem length_filter_leaf (c : CExpr S) : (c.tokens.filter isLeafTok).length = leafCount c := by
  rw [← List.countP_eq_length_filter, countP_leaf_tokens]

/-- **The leaves of an expression with their numbers**, read off its tokens: the leaf tokens, numbered in order. -/
theorem leavesFrom_tokens : ∀ (c : CExpr S) (o : ℕ),
    (leavesFrom c o).map (fun e => (e.1, nodeTok e.2)) = (c.tokens.filter isLeafTok).mapIdx fun k t => (o + k, t)
  | .comp f g, o => by
      simp only [leavesFrom, CExpr.tokens, List.map_append, List.filter_append, leavesFrom_tokens f,
        leavesFrom_tokens g, List.mapIdx_append, length_filter_leaf]
      simp [isLeafTok]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_mapIdx, Prod.mk.injEq, and_true]
      omega
  | .tensor f g, o => by
      simp only [leavesFrom, CExpr.tokens, List.map_append, List.filter_append, leavesFrom_tokens f,
        leavesFrom_tokens g, List.mapIdx_append, length_filter_leaf]
      simp [isLeafTok]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_mapIdx, Prod.mk.injEq, and_true]
      omega
  | .select ls, o => by
      simp [leavesFrom, CExpr.tokens, List.filter_cons, filter_letterToks, nodeTok, isLeafTok]
  | .occ _, o => by simp [leavesFrom, CExpr.tokens, nodeTok, isLeafTok]
  | .read _, o => by simp [leavesFrom, CExpr.tokens, nodeTok, isLeafTok]
  | .table _ _ _, o => by simp [leavesFrom, CExpr.tokens, nodeTok, isLeafTok]
  | .identity _, o => by simp [leavesFrom, CExpr.tokens, nodeTok, isLeafTok]
  | .cup _, o => by simp [leavesFrom, CExpr.tokens, nodeTok, isLeafTok]
  | .cap _, o => by simp [leavesFrom, CExpr.tokens, nodeTok, isLeafTok]

/-- **The ports of the leaf of a token**, with the position of their first letter, from the lengths of the words. -/
def portsOfTok (lens : List ℕ) (t : CToken) : List (ℕ × (ℕ × Bool)) :=
  if t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 then [(0, t.2.2.1)]
  else if t.1 = 2 then [(0, t.2.2.1), (lens.getD t.2.2.1.1 0, t.2.2.2)] else []

theorem length_portWordAt_lens (p : ℕ × Bool) : (portWordAt ws p).length = (wordLens ws).getD p.1 0 := by
  unfold portWordAt
  split <;> simp [length_dualWord, word_length]

theorem leafPorts_eq : ∀ (c : CExpr S) (o : ℕ), ∀ e ∈ leavesFrom c o,
    leafPorts ws e.2 = portsOfTok (wordLens ws) (nodeTok e.2)
  | .comp f g, o, e, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact leafPorts_eq f o e h
      · exact leafPorts_eq g _ e h
  | .tensor f g, o, e, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact leafPorts_eq f o e h
      · exact leafPorts_eq g _ e h
  | .select _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafPorts, portsOfTok, nodeTok, CExpr.tokens]
  | .occ _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafPorts, portsOfTok, nodeTok, CExpr.tokens]
  | .read _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafPorts, portsOfTok, nodeTok, CExpr.tokens]
  | .table _ _ _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h
      simp [leafPorts, portsOfTok, nodeTok, CExpr.tokens, length_portWordAt_lens]
  | .identity _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafPorts, portsOfTok, nodeTok, CExpr.tokens]
  | .cup _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafPorts, portsOfTok, nodeTok, CExpr.tokens]
  | .cap _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafPorts, portsOfTok, nodeTok, CExpr.tokens]

/-- A list mapped through a function that only depends on the image under `g`. -/
theorem flatMap_factor {α β γ : Type} (l : List α) (g : α → β) (F : α → List γ) (G : β → List γ)
    (h : ∀ a ∈ l, F a = G (g a)) : l.flatMap F = (l.map g).flatMap G := by
  rw [List.flatMap_map]
  exact List.flatMap_congr h

end Leaves

/-! ## The direct roots, the slots, by formulas on the lengths -/

section Formulas

variable {n : ℕ} {S : CouponSignature n}

/-- **The direct roots of `X` in an expression** over a program, with the maximal flattened nodes of each port found
with `fuel` levels (`fuel = none`: as many as the address of the port). -/
def directRootsW (ws : WordProgram) (c : CExpr S) (n0 : ℕ) (fuel : Option ℕ) (X : ℕ) : List OccBlock :=
  (leavesFrom c 0).flatMap fun e => (leafPorts ws e.2).flatMap fun bp =>
    ((flatRoots ws n0 (fuel.getD (bp.2.1 + 1)) bp.2.1).filter fun x => x.1 = X).map fun x =>
      if bp.2.2 then ⟨e.1, bp.1, (ws.word bp.2.1).length - x.2.1 - (ws.word X).length, !x.2.2⟩
      else ⟨e.1, bp.1, x.2.1, x.2.2⟩

/-- The place of the child slot `c` of the node `i` of a program. -/
def slotOfW (ws : WordProgram) (i c : ℕ) : Option (ℕ × ℕ × Bool) :=
  match ws.getD i .empty, c with
  | .cat a _, 0 => some (a, 0, false)
  | .cat a b, 1 => some (b, if a < i then (ws.word a).length else 0, false)
  | .dual a, 0 => some (a, 0, true)
  | _, _ => none

/-- The child slots of the node `X` in the nodes below `n0`. -/
def flatSlotsW (ws : WordProgram) (n0 X : ℕ) : List (ℕ × ℕ) :=
  ((List.range n0).filter fun i => X < i).flatMap fun i =>
    ([0, 1].filter fun c => decide ((slotOfW ws i c).map Prod.fst = some X)).map fun c => (i, c)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

theorem directRoots_eq (X : ℕ) : Record.directRoots Cat K r X =
    directRootsW (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.n0 r.program) none X := rfl

theorem slotOf_eq (i c : ℕ) : Record.slotOf Cat K r i c = slotOfW (Record.tws Cat K r) i c := rfl

theorem flatSlots_eq (X : ℕ) : Record.flatSlots Cat K r X = flatSlotsW (Record.tws Cat K r) (Cat.n0 r.program) X := rfl

/-- **The direct roots need three levels** of the program of the expansion. -/
theorem directRoots_three (X : ℕ) : Record.directRoots Cat K r X =
    directRootsW (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.n0 r.program) (some 3) X := by
  rw [directRoots_eq]
  unfold directRootsW
  congr 1; funext e; congr 1; funext bp
  simp only [Option.getD_none, Option.getD_some]
  rw [show Record.tws Cat K r = Cat.plusProgram r.program from rfl, flatRoots_plus_three]

end Formulas

/-! ## The context of the programs -/

/-- **The context of the programs of the chains**: the program, the lengths of its words, the number of flattened
nodes, and the tokens of the expression. -/
abbrev CCtx := WordProgram × (List ℕ × (ℕ × List CToken))

/-- The encoding of the context. -/
abbrev CCtxB : BitEncoding CCtx := prodBitEncoding programBits (prodBitEncoding LNB (prodBitEncoding NB TB))

/-- The context of a program, an expression and a number of flattened nodes. -/
def cctxOf {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (c : CExpr S) (n0 : ℕ) : CCtx :=
  (ws, (wordLens ws, (n0, c.tokens)))

section Ctx

variable {J : Type} {eJ : BitEncoding J} (cx : Program J CCtx eJ CCtxB)

/-- The program of the context. -/
abbrev cWs : Program J WordProgram eJ programBits := (projectFirst programBits _).comp cx
/-- The lengths of the words of the context. -/
abbrev cLens : Program J (List ℕ) eJ LNB := (projectFirst LNB _).comp ((projectSecond programBits _).comp cx)
/-- The number of flattened nodes of the context. -/
abbrev cN0 : Program J ℕ eJ NB :=
  (projectFirst NB TB).comp ((projectSecond LNB _).comp ((projectSecond programBits _).comp cx))
/-- The tokens of the context. -/
abbrev cToks : Program J (List CToken) eJ TB :=
  (projectSecond NB TB).comp ((projectSecond LNB _).comp ((projectSecond programBits _).comp cx))

/-- The length of the word of a node of the context. -/
abbrev cLen (x : Program J ℕ eJ NB) : Program J ℕ eJ NB := getDP x (cLens cx) 0

/-- The code of the node of an address of the context. -/
abbrev cCode (x : Program J ℕ eJ NB) : Program J (ℕ × ℕ × ℕ) eJ CompileProg.CodeB :=
  wordNodeCodeProgram.comp (getDP x (cWs cx) .empty)

end Ctx

/-- A number with the context. -/
abbrev QC := ℕ × CCtx
/-- The encoding of a number with the context. -/
abbrev qCB : BitEncoding QC := prodBitEncoding NB CCtxB

/-- A maximal flattened node with its offset and reversal. -/
abbrev FR := ℕ × ℕ × Bool
/-- The encoding of a maximal flattened node with its offset and reversal. -/
abbrev fRB : BitEncoding FR := prodBitEncoding NB (prodBitEncoding NB BB)

/-! ## `flatRoots` level by level -/

section FlatRoots

/-- The address of the input. -/
abbrev chQ : Program QC ℕ qCB NB := projectFirst NB CCtxB
/-- The context of the input. -/
abbrev chX : Program QC CCtx qCB CCtxB := projectSecond NB CCtxB

/-- The kind of the node of the input. -/
abbrev chT : Program QC ℕ qCB NB := (projectFirst NB _).comp (cCode chX chQ)
/-- The first child of the node of the input. -/
abbrev chA : Program QC ℕ qCB NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (cCode chX chQ))
/-- The second child of the node of the input. -/
abbrev chRootBP : Program QC ℕ qCB NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (cCode chX chQ))

/-- The entry of a map body over a number with the context. -/
abbrev chE : Program (FR × QC) FR (prodBitEncoding fRB qCB) fRB := entProgram fRB
abbrev chE1 : Program (FR × QC) ℕ (prodBitEncoding fRB qCB) NB := (projectFirst NB _).comp chE
abbrev chE2 : Program (FR × QC) ℕ (prodBitEncoding fRB qCB) NB := (projectFirst NB BB).comp ((projectSecond NB _).comp chE)
abbrev chE3 : Program (FR × QC) Bool (prodBitEncoding fRB qCB) BB := (projectSecond NB BB).comp ((projectSecond NB _).comp chE)

/-- The right child of a concatenation shifts by the first child, when it is earlier. -/
def shiftBodyP : Program (FR × QC) FR (prodBitEncoding fRB qCB) fRB :=
  chE1.fanout ((addP chE2 (ifProgram (ltP (inProgram chA) (inProgram chQ)) (inProgram (cLen chX chA)) (natProgram 0))).fanout chE3)

/-- The child of a dual is reflected. -/
def reflBodyP : Program (FR × QC) FR (prodBitEncoding fRB qCB) fRB :=
  chE1.fanout ((subP (subP (inProgram (cLen chX chA)) chE2) (cLen (inProgram chX) chE1)).fanout (notP chE3))

/-- **`fuel` levels of `flatRoots` as a program.** -/
def frP : ℕ → Program QC (List FR) qCB (listBitEncoding fRB)
  | 0 => constant _ _ []
  | k + 1 =>
      ifProgram (ltP chQ (cN0 chX)) (singleProgram (chQ.fanout ((natProgram 0).fanout (constant _ BB false))))
        (ifProgram (isNatProgram chT 3)
          (appP (ifProgram (ltP chA chQ) ((frP k).comp (chA.fanout chX)) (constant _ _ []))
            (ifProgram (ltP chRootBP chQ) (mapWithProgram ((frP k).comp (chRootBP.fanout chX)) shiftBodyP) (constant _ _ [])))
          (ifProgram (isNatProgram chT 4)
            (ifProgram (ltP chA chQ) (mapWithProgram ((frP k).comp (chA.fanout chX)) reflBodyP) (constant _ _ []))
            (constant _ _ [])))

theorem frP_run (ws : WordProgram) (n0 : ℕ) (ts : List CToken) :
    ∀ (k P : ℕ), (frP k).run (P, (ws, (wordLens ws, (n0, ts)))) = flatRoots ws n0 k P
  | 0, P => by simp [frP, flatRoots]
  | k + 1, P => by
      have ih := frP_run ws n0 ts k
      simp only [frP, flatRoots]
      by_cases h0 : P < n0
      · simp [h0]
      simp only [ifProgram_run, ltP_run, Program.comp_run, projectFirst_run, projectSecond_run, h0, decide_false,
        Bool.false_eq_true, ite_false]
      have hg : ∀ nd : WordNode ℕ ℕ, ws.getD P .empty = nd → ws[P]?.getD .empty = nd := fun nd h => by
        rw [← List.getD_eq_getElem?_getD]; exact h
      cases h : ws.getD P .empty with
      | cat a b =>
          have h' := hg _ h
          simp only [isNatProgram_run, getDP_run, wordNodeCodeProgram_run, h, Direct.wordNodeCode, decide_true,
            ite_true, appP_run, ifProgram_run, ltP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
            projectSecond_run, mapWithProgram_run, ih, constant_run]
          by_cases ha : a < P <;> by_cases hb : b < P <;>
            simp [ha, hb, shiftBodyP, word_length, h', Direct.wordNodeCode]
      | dual a =>
          have h' := hg _ h
          simp only [isNatProgram_run, getDP_run, wordNodeCodeProgram_run, h, Direct.wordNodeCode]
          by_cases ha : a < P <;>
            simp [ha, reflBodyP, word_length, ih, h', Direct.wordNodeCode]
      | empty => simp [hg _ h, Direct.wordNodeCode]
      | letter c o => cases o <;> simp [hg _ h, Direct.wordNodeCode]

end FlatRoots

/-! ## The direct roots as a program -/

section Roots

/-- A port with the position of its first letter. -/
abbrev BP := ℕ × (ℕ × Bool)
/-- The encoding of a port with the position of its first letter. -/
abbrev BPB : BitEncoding BP := prodBitEncoding NB PB

/-- A numbered leaf token. -/
abbrev LT := ℕ × CToken
/-- The encoding of a numbered leaf token. -/
abbrev lTB : BitEncoding LT := prodBitEncoding NB ctokenBits

/-- The ports of a leaf token as a program. -/
def portsOfTokP {J : Type} {eJ : BitEncoding J} (lens : Program J (List ℕ) eJ LNB) (t : Program J CToken eJ ctokenBits) :
    Program J (List BP) eJ (listBitEncoding BPB) :=
  let s := (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let u := (projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  ifProgram (orB (isNatProgram (tagP t) 3) (orB (isNatProgram (tagP t) 4) (isNatProgram (tagP t) 5))) (singleProgram ((natProgram 0).fanout s))
    (ifProgram (isNatProgram (tagP t) 2)
      (EvenProg.consP ((natProgram 0).fanout s) (singleProgram ((getDP ((projectFirst NB BB).comp s) lens 0).fanout u)))
      (constant _ _ []))

theorem portsOfTokP_run {J : Type} {eJ : BitEncoding J} (lens : Program J (List ℕ) eJ LNB)
    (t : Program J CToken eJ ctokenBits) (j : J) :
    (portsOfTokP lens t).run j = portsOfTok (lens.run j) (t.run j) := by
  unfold portsOfTokP portsOfTok
  by_cases h3 : (t.run j).1 = 3 <;> by_cases h4 : (t.run j).1 = 4 <;> by_cases h5 : (t.run j).1 = 5 <;>
    by_cases h2 : (t.run j).1 = 2 <;> simp [h3, h4, h5, h2, constant_run, tagP]

/-- Equality of two numbers. -/
def eqNatP {J : Type} {eJ : BitEncoding J} (x y : Program J ℕ eJ NB) : Program J Bool eJ BB := equal.comp (x.fanout y)

@[simp] theorem eqNatP_run {J : Type} {eJ : BitEncoding J} (x y : Program J ℕ eJ NB) (j : J) :
    (eqNatP x y).run j = decide (x.run j = y.run j) := by
  simp [eqNatP]

/-- The context levels of the body of the roots. -/
abbrev R1 := LT × QC
abbrev R1B : BitEncoding R1 := prodBitEncoding lTB qCB
abbrev R2 := BP × R1
abbrev R2B : BitEncoding R2 := prodBitEncoding BPB R1B
abbrev R3 := FR × R2
abbrev R3B : BitEncoding R3 := prodBitEncoding fRB R2B

/-- The occurrence of a maximal flattened node of a port. -/
def rootBodyP : Program R3 OB R3B OBB :=
  let x : Program R3 FR R3B fRB := entProgram fRB
  let bp : Program R3 BP R3B BPB := (projectFirst BPB R1B).comp (projectSecond fRB R2B)
  let e : Program R3 LT R3B lTB := (projectFirst lTB qCB).comp ((projectSecond BPB R1B).comp (projectSecond fRB R2B))
  let q : Program R3 QC R3B qCB := (projectSecond lTB qCB).comp ((projectSecond BPB R1B).comp (projectSecond fRB R2B))
  let cx : Program R3 CCtx R3B CCtxB := (projectSecond NB CCtxB).comp q
  let X : Program R3 ℕ R3B NB := (projectFirst NB CCtxB).comp q
  let leaf : Program R3 ℕ R3B NB := (projectFirst NB ctokenBits).comp e
  let pos : Program R3 ℕ R3B NB := (projectFirst NB PB).comp bp
  let node : Program R3 ℕ R3B NB := (projectFirst NB BB).comp ((projectSecond NB PB).comp bp)
  let dual : Program R3 Bool R3B BB := (projectSecond NB BB).comp ((projectSecond NB PB).comp bp)
  let x2 : Program R3 ℕ R3B NB := (projectFirst NB BB).comp ((projectSecond NB (prodBitEncoding NB BB)).comp x)
  let x3 : Program R3 Bool R3B BB := (projectSecond NB BB).comp ((projectSecond NB _).comp x)
  ifProgram dual (leaf.fanout (pos.fanout ((subP (subP (cLen cx node) x2) (cLen cx X)).fanout (notP x3))))
    (leaf.fanout (pos.fanout (x2.fanout x3)))

/-- **The direct roots of the node of the input**, as tuples. -/
def directRootsP : Program QC (List OB) qCB (listBitEncoding OBB) :=
  flatMapWithProgram (enumProgram (filterWithProgram (cToks chX) (isLeafTokP (entProgram ctokenBits))))
    (flatMapWithProgram (portsOfTokP (cLens (inProgram chX)) ((projectSecond NB ctokenBits).comp (entProgram lTB)))
      (mapWithProgram
        (filterWithProgram ((frP 3).comp
            (((projectFirst NB BB).comp ((projectSecond NB PB).comp (entProgram BPB))).fanout
              ((projectSecond NB CCtxB).comp ((projectSecond lTB qCB).comp (projectSecond BPB R1B)))))
          (eqNatP ((projectFirst NB _).comp (entProgram fRB))
            ((projectFirst NB CCtxB).comp ((projectSecond lTB qCB).comp ((projectSecond BPB R1B).comp
              (projectSecond fRB R2B))))))
        rootBodyP))

theorem directRootsP_run {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (c : CExpr S) (n0 X : ℕ) :
    directRootsP.run (X, cctxOf ws c n0) = (directRootsW ws c n0 (some 3) X).map OccBlock.code := by
  unfold directRootsW
  rw [flatMap_factor (leavesFrom c 0) (fun e => (e.1, nodeTok e.2)) _
    (fun e => (portsOfTok (wordLens ws) e.2).flatMap fun bp =>
      ((flatRoots ws n0 3 bp.2.1).filter fun x => x.1 = X).map fun x =>
        if bp.2.2 then (⟨e.1, bp.1, (ws.word bp.2.1).length - x.2.1 - (ws.word X).length, !x.2.2⟩ : OccBlock)
        else ⟨e.1, bp.1, x.2.1, x.2.2⟩)
    (fun e he => by simp only [Option.getD_some]; rw [leafPorts_eq ws c 0 e he]), leavesFrom_tokens c 0]
  simp only [directRootsP, cctxOf, flatMapWithProgram_run, enumProgram_run, filterWithProgram_run, isLeafTokP_run, entProgram_run,
    portsOfTokP_run, Program.comp_run, projectFirst_run, projectSecond_run, inProgram_run, mapWithProgram_run, Program.fanout_run,
    frP_run, eqNatP_run, List.map_flatMap, List.map_map, Nat.zero_add]
  apply List.flatMap_congr
  intro e _
  apply List.flatMap_congr
  intro bp _
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, rootBodyP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, subP_run, getDP_run, notP_run, word_length]
  cases bp.2.2 <;> rfl

end Roots

/-- **The direct roots of a flattened node, as a program**: three levels of the program of the expansion. -/
theorem directRootsP_record {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (X : ℕ) :
    directRootsP.run (X, cctxOf (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.n0 r.program)) =
      (Record.directRoots Cat K r X).map OccBlock.code := by
  rw [directRoots_three, directRootsP_run]

/-! ## The slots as programs -/

section Slots

/-- A slot with the context. -/
abbrev SC := (ℕ × ℕ) × CCtx
/-- The encoding of a slot with the context. -/
abbrev SCB : BitEncoding SC := prodBitEncoding (prodBitEncoding NB NB) CCtxB

/-- **The place of a child slot as a program.** -/
def slotOfP : Program SC (Option FR) SCB (optionBitEncoding fRB) :=
  let i : Program SC ℕ SCB NB := (projectFirst NB NB).comp (projectFirst _ CCtxB)
  let c : Program SC ℕ SCB NB := (projectSecond NB NB).comp (projectFirst _ CCtxB)
  let cx : Program SC CCtx SCB CCtxB := projectSecond _ CCtxB
  let t := (projectFirst NB _).comp (cCode cx i)
  let a := (projectFirst NB NB).comp ((projectSecond NB _).comp (cCode cx i))
  let b := (projectSecond NB NB).comp ((projectSecond NB _).comp (cCode cx i))
  let some3 (x : Program SC ℕ SCB NB) (y : Program SC ℕ SCB NB) (z : Bool) : Program SC (Option FR) SCB (optionBitEncoding fRB) :=
    (optionSome fRB).comp (x.fanout (y.fanout (constant _ BB z)))
  ifProgram (andP (isNatProgram t 3) (isNatProgram c 0)) (some3 a (natProgram 0) false)
    (ifProgram (andP (isNatProgram t 3) (isNatProgram c 1)) (some3 b (ifProgram (ltP a i) (cLen cx a) (natProgram 0)) false)
      (ifProgram (andP (isNatProgram t 4) (isNatProgram c 0)) (some3 a (natProgram 0) true) (constant _ _ none)))

theorem slotOfP_run (ws : WordProgram) (n0 : ℕ) (ts : List CToken) (i c : ℕ) :
    slotOfP.run ((i, c), (ws, (wordLens ws, (n0, ts)))) = slotOfW ws i c := by
  unfold slotOfP slotOfW
  have hg : ∀ nd : WordNode ℕ ℕ, ws.getD i .empty = nd → ws[i]?.getD .empty = nd := fun nd h => by
    rw [← List.getD_eq_getElem?_getD]; exact h
  cases h : ws.getD i .empty with
  | cat a b =>
      rcases c with _ | _ | c <;> simp [hg _ h, Direct.wordNodeCode, constant_run, optionSome_run, word_length]
  | dual a => rcases c with _ | c <;> simp [hg _ h, Direct.wordNodeCode, constant_run, optionSome_run]
  | empty => simp [hg _ h, Direct.wordNodeCode, constant_run]
  | letter x o => cases o <;> simp [hg _ h, Direct.wordNodeCode, constant_run]

/-- **The child slots of the node of the input, as a program.** -/
def flatSlotsP : Program QC (List (ℕ × ℕ)) qCB (listBitEncoding (prodBitEncoding NB NB)) :=
  let X : Program QC ℕ qCB NB := chQ
  flatMapWithProgram
    (filterWithProgram ((idxsProgram NB).comp (takeP (cN0 chX) (cLens chX))) (ltP (inProgram X) (entProgram NB)))
    (mapWithProgram
      (filterWithProgram (constant _ LNB [0, 1])
        (optCaseE (slotOfP.comp ((((projectFirst NB qCB).comp (projectSecond NB (prodBitEncoding NB qCB))).fanout
            (entProgram NB)).fanout
            (chX.comp ((projectSecond NB qCB).comp (projectSecond NB (prodBitEncoding NB qCB))))))
          (eqNatP ((projectFirst NB _).comp (entProgram fRB))
            (chQ.comp ((projectSecond NB qCB).comp ((projectSecond NB (prodBitEncoding NB qCB)).comp
              (projectSecond fRB _)))))
          (constant _ BB false)))
      (((projectFirst NB qCB).comp (projectSecond NB _)).fanout (entProgram NB)))

theorem flatSlotsP_run (ws : WordProgram) (n0 : ℕ) (ts : List CToken) (X : ℕ) (hn : n0 ≤ ws.length) :
    flatSlotsP.run (X, (ws, (wordLens ws, (n0, ts)))) = flatSlotsW ws n0 X := by
  have hl : (wordLens ws).length = ws.length := by
    rw [SymPlGH.Record.Direct.CoreProg.wordLens_eq, List.length_map, WordProgram.reads, WordProgram.length_readsFrom]; simp
  unfold flatSlotsW
  simp only [flatSlotsP, flatMapWithProgram_run, filterWithProgram_run, Program.comp_run, idxsProgram_run, takeP_run,
    projectFirst_run, projectSecond_run, List.length_take, hl, Nat.min_eq_left hn, mapWithProgram_run, constant_run,
    ltP_run, inProgram_run, entProgram_run, Program.fanout_run]
  apply List.flatMap_congr
  intro i _
  congr 1
  apply List.filter_congr
  intro c _
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, slotOfP_run]
  cases slotOfW ws i c <;> simp
  exact decide_eq_decide.mpr Iff.rfl

end Slots

end SymPlGH.Paper.Section14Record
