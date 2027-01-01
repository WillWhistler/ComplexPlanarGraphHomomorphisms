module

public import SymPlGH.Paper.Section14RecordPlusEntryDecoTurns

/-!
# The input references of the transports of `D⁺` (Section 14.10, proof of Lemma 14.37)

At a transport entry the walk reads the whole input word `Y M` of the table, the travelling word `Y` followed by the
current `M`, as one reference of the decorated program. After a decorated program of length `base`, five nodes are
appended at every word node `u` of the expression, at `a = base + 5 u` (`inSuffix`): at a transport table whose source
node is the concatenation `.cat x y` of the program (`catBlock`), a fresh letter of `Y` when `Y` is one letter and the
empty node otherwise, the decoration `a + 1` of that letter or of the node `x`, a fresh letter of `M`, the decoration
`a + 3` of that letter, and the concatenation of the two decorations, the fresh letters labelled by their source
letters; five empty nodes at every other word node. The input table names the concatenation at every transport
(`inTurns`, `lookup_inTurns_cat`), whose letters are the input word (`word_inSuffix_cat`). Appending the nodes keeps
the erased program below its length and the expansion of the expression (`expandVars_inSuffix`). The values of the
decorations extend the values below `base` by the values of the two decorations of every input reference
(`inVals`, `getD_inVals_Y`, `getD_inVals_M`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (trL : ℕ)

/-- Five empty nodes. -/
def emptyBlock : List DecoNode := List.replicate 5 .empty

/-- **The input nodes of a transport** at the address `a` with the source node `.cat x y`, the label `lab k` of a fresh
letter at the source letter `k`: when the travelling word `Y` of `x` is one letter, a fresh letter of it and its
decoration, otherwise the empty node and the decoration of `x`; then a fresh letter of the current `M`, its decoration
and the concatenation of the two decorations. -/
def catBlock (a x y : ℕ) (lab : ℕ → ℕ × ℕ) : List DecoNode :=
  [if (ws.word x).length = 1 then .letter ((ws.word x).headD (0, false), lab 0) else .empty,
    .deco (a + 1) (if (ws.word x).length = 1 then a else x),
    .letter ((ws.word y).headD (0, false), lab (ws.word x).length), .deco (a + 3) (a + 2), .cat (a + 1) (a + 3)]

/-- **The input nodes of a word node** at the address `a`, the labels `lab k` of the fresh letters at the source
letters `k`: the input nodes of a transport at a transport table whose source node is a concatenation, five empty nodes
otherwise. -/
def inBlock (a : ℕ) (lab : ℕ → ℕ × ℕ) : CExpr S → List DecoNode
  | .table l s _ =>
      if l = trL then
        match ws.getD s.1 .empty with
        | .cat x y => catBlock ws a x y lab
        | _ => emptyBlock
      else emptyBlock
  | _ => emptyBlock

theorem length_inBlock (a : ℕ) (lab : ℕ → ℕ × ℕ) (J : CExpr S) : (inBlock ws trL a lab J).length = 5 := by
  unfold inBlock
  split
  · split_ifs
    · split <;> rfl
    · rfl
  · rfl

/-- **The input nodes of an expression** after a program of length `base`: the input nodes of every word node `u` at
`base + 5 u`, the fresh letter of the source letter `k` of the word node at leaf `o` labelled `lab u o k`. -/
def inSuffix (base : ℕ) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr S) : DecoProgram :=
  (wordNodesFrom c 0 0).flatMap fun e => inBlock ws trL (base + 5 * e.1) (lab e.1 e.2.1) e.2.2

theorem getElem?_flatMap_five {α β : Type} (f : α → List β) (hf : ∀ x, (f x).length = 5) :
    ∀ (l : List α) {i j : ℕ} (hi : i < l.length), j < 5 → (l.flatMap f)[5 * i + j]? = (f l[i])[j]?
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: l, i, j, hi, hj => by
      rw [List.flatMap_cons]
      rcases i with _ | i
      · rw [List.getElem?_append_left (by rw [hf]; omega)]
        simp
      · rw [List.getElem?_append_right (by rw [hf]; omega), hf,
          show 5 * (i + 1) + j - 5 = 5 * i + j by omega]
        exact getElem?_flatMap_five f hf l (by simp at hi; omega) hj

theorem length_wordNodesFrom (c : CExpr S) : (wordNodesFrom c 0 0).length = nWord c := by
  have h := congrArg List.length (offsets_wordNodesFrom c 0 0)
  simpa using h

theorem length_inSuffix (base : ℕ) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr S) :
    (inSuffix ws trL base lab c).length = 5 * nWord c := by
  simp [inSuffix, List.length_flatMap, length_inBlock, length_wordNodesFrom, mul_comm]

/-- **The input nodes of a word node stand at its five addresses.** -/
theorem getElem?_inSuffix (base : ℕ) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr S) {e : ℕ × ℕ × CExpr S}
    (he : e ∈ wordNodesFrom c 0 0) {j : ℕ} (hj : j < 5) :
    (inSuffix ws trL base lab c)[5 * e.1 + j]? = (inBlock ws trL (base + 5 * e.1) (lab e.1 e.2.1) e.2.2)[j]? := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom c he
  unfold inSuffix
  rw [getElem?_flatMap_five _ (fun x => length_inBlock ws trL _ _ x.2.2) _ hl hj, hg]

variable {ws trL}

/-- **The input nodes of a transport stand at the five addresses of its word node.** -/
theorem getElem?_inSuffix_cat (P : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr S) {u o : ℕ}
    {s t : ℕ × Bool} {x y : ℕ} (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0)
    (hs : ws.getD s.1 .empty = .cat x y) (j : ℕ) (hj : j < 5) :
    (P ++ inSuffix ws trL P.length lab c)[P.length + 5 * u + j]? =
      (catBlock ws (P.length + 5 * u) x y (lab u o))[j]? := by
  rw [List.getElem?_append_right (by omega), show P.length + 5 * u + j - P.length = 5 * u + j by omega,
    getElem?_inSuffix ws trL P.length lab c he hj]
  simp only [inBlock, ite_true, ↓reduceIte, hs]

/-- **The letters of the input reference of a transport** are the word of the node `x` of the travelling word
followed by the first letter of the node `y` of the current, when the decorated program carries the word of `x`. -/
theorem word_inSuffix_cat (P : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr S) {u o : ℕ} {s t : ℕ × Bool}
    {x y : ℕ} (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0) (hs : ws.getD s.1 .empty = .cat x y)
    (hx : x < P.length) (hPx : (P.word x).map Prod.fst = ws.word x) :
    ((P ++ inSuffix ws trL P.length lab c).word (P.length + 5 * u + 4)).map Prod.fst =
      ws.word x ++ [(ws.word y).headD (0, false)] := by
  set Q := P ++ inSuffix ws trL P.length lab c
  have hn : ∀ j, j < 5 → Q.node (P.length + 5 * u + j) =
      (catBlock ws (P.length + 5 * u) x y (lab u o)).getD j .empty := by
    intro j hj
    unfold DecoProgram.node
    rw [List.getD_eq_getElem?_getD, getElem?_inSuffix_cat P lab c he hs j hj, ← List.getD_eq_getElem?_getD]
  have hw4 := DecoProgram.word_eq_node Q (P.length + 5 * u + 4)
  rw [hn 4 (by omega)] at hw4
  have hw1 := DecoProgram.word_eq_node Q (P.length + 5 * u + 1)
  rw [hn 1 (by omega)] at hw1
  have hw3 := DecoProgram.word_eq_node Q (P.length + 5 * u + 3)
  rw [hn 3 (by omega)] at hw3
  have hw2 := DecoProgram.word_eq_node Q (P.length + 5 * u + 2)
  rw [hn 2 (by omega)] at hw2
  have hn0 : Q.node (P.length + 5 * u) = (catBlock ws (P.length + 5 * u) x y (lab u o)).getD 0 .empty :=
    hn 0 (by omega)
  have hw0 := DecoProgram.word_eq_node Q (P.length + 5 * u)
  rw [hn0] at hw0
  have hxQ : Q.word x = P.word x := DecoProgram.word_append P _ hx
  by_cases h1 : (ws.word x).length = 1
  · simp only [catBlock, h1, ite_true, List.getD_cons_succ, List.getD_cons_zero,
      DecoNode.read] at hw4 hw1 hw2 hw3 hw0
    rw [hw4, if_pos (by omega), if_pos (by omega), hw1, if_pos (by omega), hw0, hw3,
      if_pos (by omega), hw2]
    obtain ⟨z, hz⟩ : ∃ z, ws.word x = [z] := by
      rcases hw : ws.word x with _ | ⟨z, _ | ⟨z', w⟩⟩
      · rw [hw] at h1; simp at h1
      · exact ⟨z, rfl⟩
      · rw [hw] at h1; simp at h1
    simp [DecoLetter.decorate, hz]
  · simp only [catBlock, h1, ite_false, List.getD_cons_succ, List.getD_cons_zero,
      DecoNode.read] at hw4 hw1 hw2 hw3
    rw [hw4, if_pos (by omega), if_pos (by omega), hw1, if_pos (by omega), hxQ, hw3, if_pos (by omega), hw2]
    simpa [Function.comp_def, DecoLetter.decorate] using hPx

section Table

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws trL)

/-- **The input reference of a word node** at the offset `u` after a program of length `base`: at a transport table
whose source node is a concatenation, the reference of the concatenation of the two decorations at the fifth address of
the word node, read forwards, at the member `0`; nothing at the other word nodes. -/
def inTurnAt (base u : ℕ) : CExpr R₀.signature → DecoSel R₀ ℕ
  | .table l s _ =>
      if l = trL then
        match ws.getD s.1 .empty with
        | .cat _ _ => .ref (base + 5 * u + 4) 0 true
        | _ => .lit []
      else .lit []
  | _ => .lit []

/-- **The input table of an expression**: the input reference of every word node at its offset. -/
def inTurns (base : ℕ) (c : CExpr R₀.signature) : List (ℕ × DecoSel R₀ ℕ) :=
  (wordNodesFrom c 0 0).map fun e => (e.1, inTurnAt ws trL base e.1 e.2.2)

theorem lookup_inTurns (base : ℕ) (c : CExpr R₀.signature) {e : ℕ × ℕ × CExpr R₀.signature}
    (he : e ∈ wordNodesFrom c 0 0) :
    (inTurns ws trL base c).lookup e.1 = some (inTurnAt ws trL base e.1 e.2.2) := by
  have hnd : ((wordNodesFrom c 0 0).map Prod.fst).Nodup := by
    rw [offsets_wordNodesFrom]; exact List.nodup_range'
  exact lookup_map_of_mem (fun x : ℕ × ℕ × CExpr R₀.signature => inTurnAt ws trL base x.1 x.2.2) _ hnd he

/-- **At a transport table whose source node is a concatenation the input table names the concatenation of the two
decorations.** -/
theorem lookup_inTurns_cat (base : ℕ) (c : CExpr R₀.signature) {u o : ℕ} {s t : ℕ × Bool} {x y : ℕ}
    (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0) (hs : ws.getD s.1 .empty = .cat x y) :
    (inTurns ws trL base c).lookup u = some (.ref (base + 5 * u + 4) 0 true) := by
  rw [lookup_inTurns ws trL base c he]
  simp only [inTurnAt, ite_true, ↓reduceIte, hs]

end Table

/-! ## The erased program and the expansion -/

section Erase

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature)

/-- **The erased program with the input nodes** is the erased program followed by the erased input nodes. -/
theorem eraseDecorated_inSuffix (P : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr R₀.signature) :
    eraseDecorated (P ++ inSuffix ws trL P.length lab c) = eraseDecorated P ++
      (inSuffix ws trL P.length lab c).mapIdx fun k n => n.eraseAt (k + P.length) :=
  eraseDecorated_append _ _

/-- **A prefix of the erased program stays a prefix with the input nodes.** -/
theorem eraseDecorated_inSuffix_prefix (P : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr R₀.signature)
    {w₀ m : WordProgram} (hP : eraseDecorated P = w₀ ++ m) :
    ∃ m', eraseDecorated (P ++ inSuffix ws trL P.length lab c) = w₀ ++ m' :=
  ⟨m ++ (inSuffix ws trL P.length lab c).mapIdx fun k n => n.eraseAt (k + P.length), by
    rw [eraseDecorated_inSuffix, hP, List.append_assoc]⟩

/-- **The input nodes keep the expansion** of an expression whose ports stand at nodes of a prefix `w₀` of the erased
program. -/
theorem expandVars_inSuffix (P : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr R₀.signature) {w₀ m : WordProgram}
    (hP : eraseDecorated P = w₀ ++ m) (hc : c.PortsBelow w₀.length) :
    CExpr.expandVars X (eraseDecorated (P ++ inSuffix ws trL P.length lab c)) c = CExpr.expandVars X w₀ c := by
  obtain ⟨m', hm'⟩ := eraseDecorated_inSuffix_prefix (ws := ws) (trL := trL) P lab c hP
  rw [hm']
  exact expandVars_append X w₀ m' c hc

end Erase

/-! ## The values of the decorations of the input references -/

section Values

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {α : Type} (ws trL)

/-- **The values of the decorations of the input nodes of a word node**: at a transport table whose source node is a
concatenation, `vY` at the decoration of the travelling word and `vM` at the decoration of the current, the default
`one` at the three other nodes; five defaults at every other word node. -/
def inValBlock (one vY vM : α) : CExpr R₀.signature → List α
  | .table l s _ =>
      if l = trL then
        match ws.getD s.1 .empty with
        | .cat _ _ => [one, vY, one, vM, one]
        | _ => List.replicate 5 one
      else List.replicate 5 one
  | _ => List.replicate 5 one

theorem length_inValBlock (one vY vM : α) (J : CExpr R₀.signature) : (inValBlock ws trL one vY vM J).length = 5 := by
  unfold inValBlock
  split
  · split_ifs
    · split <;> rfl
    · rfl
  · rfl

/-- **The values of the decorations with the input nodes**: the values `vals` below `base` (padded by the default
`one`), then the values of the input nodes of every word node `u` at leaf `o`, `vY u o` and `vM u o`. -/
def inVals (one : α) (vals : List α) (base : ℕ) (vY vM : ℕ → ℕ → α) (c : CExpr R₀.signature) : List α :=
  vals.take base ++ List.replicate (base - vals.length) one ++
    (wordNodesFrom c 0 0).flatMap fun e => inValBlock ws trL one (vY e.1 e.2.1) (vM e.1 e.2.1) e.2.2

theorem length_take_pad (one : α) (vals : List α) (base : ℕ) :
    (vals.take base ++ List.replicate (base - vals.length) one).length = base := by
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

/-- **Below `base` the values are kept.** -/
theorem getD_inVals_lt (one : α) (vals : List α) (base : ℕ) (vY vM : ℕ → ℕ → α) (c : CExpr R₀.signature) {h : ℕ}
    (hh : h < base) : (inVals ws trL one vals base vY vM c).getD h one = vals.getD h one := by
  unfold inVals
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_take_pad]; exact hh)]
  by_cases hv : h < vals.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take, if_pos hh, ← List.getD_eq_getElem?_getD]
  · rw [List.getElem?_append_right (by simp; omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : vals.length ≤ h)]
    simp only [List.length_take, List.getElem?_replicate]
    split_ifs <;> simp

/-- **The value of the decoration of the travelling word of a transport** at the address `base + 5 u + 1`. -/
theorem getD_inVals_Y (one : α) (vals : List α) (base : ℕ) (vY vM : ℕ → ℕ → α) (c : CExpr R₀.signature) {u o : ℕ}
    {s t : ℕ × Bool} {x y : ℕ} (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0)
    (hs : ws.getD s.1 .empty = .cat x y) :
    (inVals ws trL one vals base vY vM c).getD (base + 5 * u + 1) one = vY u o := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom c he
  unfold inVals
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_take_pad]; omega), length_take_pad,
    show base + 5 * u + 1 - base = 5 * u + 1 by omega,
    getElem?_flatMap_five _ (fun x => length_inValBlock ws trL _ _ _ x.2.2) _ hl (by omega), hg]
  simp only [inValBlock, ite_true, ↓reduceIte, hs]
  rfl

/-- **The value of the decoration of the current of a transport** at the address `base + 5 u + 3`. -/
theorem getD_inVals_M (one : α) (vals : List α) (base : ℕ) (vY vM : ℕ → ℕ → α) (c : CExpr R₀.signature) {u o : ℕ}
    {s t : ℕ × Bool} {x y : ℕ} (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0)
    (hs : ws.getD s.1 .empty = .cat x y) :
    (inVals ws trL one vals base vY vM c).getD (base + 5 * u + 3) one = vM u o := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom c he
  unfold inVals
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_take_pad]; omega), length_take_pad,
    show base + 5 * u + 3 - base = 5 * u + 3 by omega,
    getElem?_flatMap_five _ (fun x => length_inValBlock ws trL _ _ _ x.2.2) _ hl (by omega), hg]
  simp only [inValBlock, ite_true, ↓reduceIte, hs]
  rfl

end Values

end SymPlGH.Paper.Section14Record
