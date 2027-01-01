module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramTokens
public import SymPlGH.Paper.Section14RecordP1Bits

/-!
# The tree of a detached tree as a list of events (Section 14.10)

The map of a detached tree (`PlusCatalogue.treeMap`) is written as a list of events in the order of its tokens
(`treeEvs`): an equality tensor of three legs, a listed readout with its absorbed crossings, the front and the back of
a crossing, fixed tokens, and a failure. An event takes the local tensors at the counter its predecessors leave
(`evCost`). The tokens of the tree are those of its events assembled on a stack of segments (`asmEvs`,
`treeMap_eq_asm`): a token of a composition or a tensor joins the two segments on top (`asmTok`), and the join of the
two further legs of an equality tensor of three legs exchanges them first (`swapTop`), so the legs of the rest come
before the first leg while the local tensors are numbered first leg first. The items of the tree are those of its
events (`items_eq_evs`). A listed readout with `d` absorbed crossings is its chain of crossings around the readout
(`readoutChain`, `tokens_readoutMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-! ## Listed readouts -/

/-- **The absorbed crossings of a readout**: the strings `X` of its `d` crossings, outermost first. -/
def readoutChain : ℕ → ℕ → Option (List ℕ)
  | 0, _ => some []
  | d + 1, p => (readoutSplit ws p).bind fun xz => (readoutChain d xz.2).map (xz.1 :: ·)

/-- The front of an absorbed crossing by the string of the node `x`. -/
def PlusCatalogue.rdPre (s : Bool) (x : ℕ) : List CToken :=
  [idTok (Cat.colourPort ws s false), cupTok (Cat.flatAddr ws x, true), tensTok] ++
    (Cat.crossRight ws s false [(Cat.flatAddr ws x, true)]).tokens ++
    [idTok (Cat.flatAddr ws x, false), tensTok, idTok (Cat.flatAddr ws x, true)]

/-- The back of an absorbed crossing by the string of the node `x`. -/
def rdPost (Cat : PlusCatalogue P) (ws : WordProgram) (x : ℕ) : List CToken :=
  [idTok (Cat.flatAddr ws x, false), tensTok, tensTok, compTok, compTok]

/-- The tokens of the listed readout itself. -/
def PlusCatalogue.rdBase (i : ℕ) (s : Bool) (k j : ℕ) : Option (List CToken) :=
  (Cat.occSelAt ws leg i j (Cat.readout s k) [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))).map
    CExpr.tokens

/-- **The tokens of a listed readout with its absorbed crossings.** -/
theorem tokens_readoutMap (i : ℕ) (s : Bool) (k j : ℕ) : ∀ (d p : ℕ),
    (Cat.readoutMap ws leg i s k d p j).map CExpr.tokens =
      (readoutChain ws d p).bind fun xs => (Cat.rdBase ws leg i s k j).map fun b =>
        xs.flatMap (Cat.rdPre ws s) ++ b ++ xs.reverse.flatMap (rdPost Cat ws)
  | 0, p => by
      simp [PlusCatalogue.readoutMap, readoutChain, PlusCatalogue.rdBase, Function.comp_def]
  | d + 1, p => by
      rw [PlusCatalogue.readoutMap, readoutChain]
      cases h : readoutSplit ws p with
      | none => simp
      | some xz =>
          simp only [Option.bind_some, Option.map_map]
          have ih := tokens_readoutMap i s k j d xz.2
          cases hc : readoutChain ws d xz.2 with
          | none =>
              rw [hc] at ih
              simp only [Option.bind_none] at ih
              cases hr : Cat.readoutMap ws leg i s k d xz.2 j <;> simp_all
          | some xs =>
              rw [hc] at ih
              simp only [Option.bind_some] at ih
              cases hr : Cat.readoutMap ws leg i s k d xz.2 j with
              | none =>
                  rw [hr] at ih
                  cases hb : Cat.rdBase ws leg i s k j <;> simp_all
              | some inner =>
                  rw [hr] at ih
                  cases hb : Cat.rdBase ws leg i s k j with
                  | none => simp_all
                  | some b =>
                      rw [hb] at ih
                      simp only [Option.map_some, Option.some.injEq] at ih
                      simp [Function.comp_def, CExpr.tokens, PlusCatalogue.rdPre, rdPost, ih]

/-! ## Events -/

/-- **An event of the tree of a detached tree**: fixed tokens, an equality tensor of three legs, a listed readout
`k` on the node `p` with `d` absorbed crossings, the front or the back of a crossing by the string of the node `p`,
an equality tensor without further legs, a corner leaf, and the join of the two further legs of an equality tensor of
three legs (`swap`: the segment of its first leg and that of the rest exchanged, then their tensor and the composition
with the equality tensor). -/
inductive Ev
  | lit (ts : List CToken)
  | dup
  | rd (k p d : ℕ)
  | xpre (p : ℕ) (inv : Bool)
  | xpost (p : ℕ) (inv : Bool)
  | empty
  | corner
  | swap

/-- The local tensors an event takes. -/
def evCost : Ev → ℕ
  | .dup => 1
  | .rd _ _ d => d + 1
  | _ => 0

/-- The front of a crossing by the string of the node `p`. -/
def PlusCatalogue.xPreT (s : Bool) (p : ℕ) (inv : Bool) : List CToken :=
  [idTok (Cat.colourPort ws s false), cupTok (Cat.flatAddr ws p, !inv), tensTok] ++
    (Cat.crossRight ws s false [(Cat.flatAddr ws p, !inv)]).tokens ++
    [idTok (Cat.flatAddr ws p, inv), tensTok, idTok (Cat.flatAddr ws p, !inv)]

/-- The back of a crossing by the string of the node `p`. -/
def xPostT (Cat : PlusCatalogue P) (ws : WordProgram) (p : ℕ) (inv : Bool) : List CToken :=
  [idTok (Cat.flatAddr ws p, inv), tensTok, tensTok, compTok, compTok]

/-- **The tokens of an event** at the counter `j`. -/
def PlusCatalogue.evToks (i : ℕ) (s : Bool) (j : ℕ) : Ev → Option (List CToken)
  | .lit ts => some ts
  | .dup => (Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false]).map CExpr.tokens
  | .rd k p d => (Cat.readoutMap ws leg i s k d p j).map CExpr.tokens
  | .xpre p inv => some (Cat.xPreT ws s p inv)
  | .xpost p inv => some (xPostT Cat ws p inv)
  | .empty => none
  | .corner => none
  | .swap => some [tensTok, compTok]

/-- The concatenation of the tokens of a list of events from the counter `j`, with the counter they leave. -/
def PlusCatalogue.expandEvs (i : ℕ) (s : Bool) : ℕ → List Ev → Option (List CToken × ℕ)
  | j, [] => some ([], j)
  | j, e :: es => (Cat.evToks ws leg i s j e).bind fun t =>
      (PlusCatalogue.expandEvs i s (j + evCost e) es).map fun r => (t ++ r.1, r.2)

theorem expandEvs_append (i : ℕ) (s : Bool) : ∀ (j : ℕ) (a b : List Ev),
    Cat.expandEvs ws leg i s j (a ++ b) = (Cat.expandEvs ws leg i s j a).bind fun r =>
      (Cat.expandEvs ws leg i s r.2 b).map fun r' => (r.1 ++ r'.1, r'.2)
  | j, [], b => by
      simp only [List.nil_append, PlusCatalogue.expandEvs, Option.bind_some, List.nil_append]
      cases Cat.expandEvs ws leg i s j b <;> rfl
  | j, e :: a, b => by
      simp only [List.cons_append, PlusCatalogue.expandEvs, expandEvs_append i s _ a b]
      cases Cat.evToks ws leg i s j e with
      | none => rfl
      | some t =>
          simp only [Option.bind_some]
          cases Cat.expandEvs ws leg i s (j + evCost e) a with
          | none => rfl
          | some r =>
              simp only [Option.bind_some, Option.map_some, Option.map_map]
              cases Cat.expandEvs ws leg i s r.2 b <;> simp

mutual
/-- **The events of a tree** in the order of its tokens. -/
def treeEvs : RTree → List Ev
  | .equality cs => forestEvs cs
  | .crossing _ p inv c => .xpre p inv :: treeEvs c ++ [.xpost p inv]
  | .readout _ k p d => [.rd k p d]
  | .corner _ => [.corner]

/-- The events of the further legs of an equality tensor. -/
def forestEvs : RForest → List Ev
  | .nil => [.empty]
  | .cons t .nil => treeEvs t
  | .cons t (.cons u rest) => .dup :: treeEvs t ++ forestEvs (.cons u rest) ++ [.swap]
end

/-! ## The assembly of the tokens -/

/-- **One token on a stack of segments**: a composition or a tensor joins the two segments on top, a letter of a
selection extends the segment on top, and any other token is a segment of its own. -/
def asmTok (σ : List (List CToken)) (x : CToken) : List (List CToken) :=
  if x.1 = 8 ∨ x.1 = 9 then (σ.getD 1 [] ++ σ.getD 0 [] ++ [x]) :: σ.drop 2
  else if x.1 = 7 then (σ.getD 0 [] ++ [x]) :: σ.drop 1
  else [x] :: σ

/-- The two segments on top of a stack exchanged. -/
def swapTop (σ : List (List CToken)) : List (List CToken) := σ.getD 1 [] :: σ.getD 0 [] :: σ.drop 2

theorem asm_letters {m : ℕ} (r : List (List CToken)) : ∀ (ls : List (Fin m)) (a : List CToken),
    (ls.map CExpr.letterTok).foldl asmTok (a :: r) = (a ++ ls.map CExpr.letterTok) :: r
  | [], a => by simp
  | l :: ls, a => by
      rw [List.map_cons, List.foldl_cons]
      have h : asmTok (a :: r) (CExpr.letterTok l) = (a ++ [CExpr.letterTok l]) :: r := by
        simp [asmTok, CExpr.letterTok]
      rw [h, asm_letters r ls]
      simp

/-- **The tokens of an expression are one segment on the stack.** -/
theorem asm_tokens (e : CExpr P.R.signature) : ∀ σ : List (List CToken), e.tokens.foldl asmTok σ = e.tokens :: σ := by
  induction e with
  | occ k => intro σ; simp [CExpr.tokens, asmTok]
  | read a => intro σ; simp [CExpr.tokens, asmTok]
  | table l a b => intro σ; simp [CExpr.tokens, asmTok]
  | identity w => intro σ; simp [CExpr.tokens, asmTok]
  | cup w => intro σ; simp [CExpr.tokens, asmTok]
  | cap w => intro σ; simp [CExpr.tokens, asmTok]
  | select ls =>
      intro σ
      rw [CExpr.tokens, List.foldl_cons]
      have h : asmTok σ (6, 0, (0, false), (0, false)) = [(6, 0, (0, false), (0, false))] :: σ := by simp [asmTok]
      rw [h, asm_letters]
      simp
  | comp f g ihf ihg =>
      intro σ
      rw [CExpr.tokens, List.foldl_append, List.foldl_append, ihf, ihg]
      simp [asmTok]
  | tensor f g ihf ihg =>
      intro σ
      rw [CExpr.tokens, List.foldl_append, List.foldl_append, ihf, ihg]
      simp [asmTok]

/-- The tokens of an expression around the tokens of a subexpression are one segment. -/
theorem asm_wrap (e c : CExpr P.R.signature) (A B : List CToken) (h : e.tokens = A ++ c.tokens ++ B)
    (σ : List (List CToken)) : B.foldl asmTok (c.tokens :: A.foldl asmTok σ) = e.tokens :: σ := by
  rw [← asm_tokens e σ, h, List.foldl_append, List.foldl_append, asm_tokens c]

/-- The event exchanging the two segments on top. -/
def Ev.isSwap : Ev → Bool
  | .swap => true
  | _ => false

/-- **One event on the stack of segments**, with its tokens `t`: the exchange of the two segments on top first if it
is the join of an equality tensor of three legs. -/
def evAsm (e : Ev) (t : List CToken) (σ : List (List CToken)) : List (List CToken) :=
  t.foldl asmTok (if e.isSwap then swapTop σ else σ)

/-- **The assembly of a list of events** from the counter `j` on the stack `σ`, the tokens of an event at its counter
by `F`; with the counter it leaves. -/
def asmEvsG (F : ℕ → Ev → Option (List CToken)) : ℕ → List (List CToken) → List Ev →
    Option (List (List CToken) × ℕ)
  | j, σ, [] => some (σ, j)
  | j, σ, e :: es => (F j e).bind fun t => asmEvsG F (j + evCost e) (evAsm e t σ) es

theorem asmEvsG_append (F : ℕ → Ev → Option (List CToken)) : ∀ (j : ℕ) (σ : List (List CToken)) (a b : List Ev),
    asmEvsG F j σ (a ++ b) = (asmEvsG F j σ a).bind fun r => asmEvsG F r.2 r.1 b
  | j, σ, [], b => by simp [asmEvsG]
  | j, σ, e :: a, b => by
      simp only [List.cons_append, asmEvsG]
      cases F j e with
      | none => rfl
      | some t =>
          simp only [Option.bind_some]
          exact asmEvsG_append F _ _ a b

/-- **The tokens of a list of events** from the counter `j`, assembled on a stack of segments, with the counter they
leave. -/
def PlusCatalogue.asmEvs (i : ℕ) (s : Bool) (j : ℕ) (evs : List Ev) : Option (List CToken × ℕ) :=
  (asmEvsG (Cat.evToks ws leg i s) j [] evs).map fun r => (r.1.reverse.flatten, r.2)

mutual
/-- **The events of a tree put the tokens of its map on the stack.** -/
theorem treeMap_asm (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ) (σ : List (List CToken)),
    asmEvsG (Cat.evToks ws leg i s) j σ (treeEvs t) =
      (Cat.treeMap ws leg i s t j).map fun p => (p.1.tokens :: σ, p.2)
  | .equality cs, j, σ => by
      rw [PlusCatalogue.treeMap, treeEvs]
      exact forestMap_asm i s cs j σ
  | .crossing _ p inv c, j, σ => by
      rw [PlusCatalogue.treeMap, treeEvs, List.cons_append, asmEvsG]
      simp only [PlusCatalogue.evToks, Option.bind_some, evCost, Nat.add_zero]
      rw [asmEvsG_append, treeMap_asm i s c j]
      cases Cat.treeMap ws leg i s c j with
      | none => simp
      | some cj =>
          simp only [Option.map_some, Option.bind_some, asmEvsG, PlusCatalogue.evToks, evCost, Nat.add_zero, evAsm,
            Ev.isSwap, Bool.false_eq_true, ↓reduceIte]
          rw [asm_wrap _ cj.1 (Cat.xPreT ws s p inv) (xPostT Cat ws p inv)]
          cases inv <;> simp [CExpr.tokens, PlusCatalogue.xPreT, xPostT]
  | .readout _ k p d, j, σ => by
      rw [PlusCatalogue.treeMap, treeEvs]
      simp only [asmEvsG, PlusCatalogue.evToks, evCost]
      cases Cat.readoutMap ws leg i s k d p j <;>
        simp [evAsm, Ev.isSwap, asm_tokens, Nat.add_assoc]
  | .corner _, j, σ => by simp [PlusCatalogue.treeMap, treeEvs, asmEvsG, PlusCatalogue.evToks]

/-- **The events of a forest put the tokens of its map on the stack.** -/
theorem forestMap_asm (i : ℕ) (s : Bool) : ∀ (cs : RForest) (j : ℕ) (σ : List (List CToken)),
    asmEvsG (Cat.evToks ws leg i s) j σ (forestEvs cs) =
      (Cat.forestMap ws leg i s cs j).map fun p => (p.1.tokens :: σ, p.2)
  | .nil, j, σ => by simp [PlusCatalogue.forestMap, forestEvs, asmEvsG, PlusCatalogue.evToks]
  | .cons t .nil, j, σ => by
      rw [PlusCatalogue.forestMap, forestEvs]
      exact treeMap_asm i s t j σ
  | .cons t (.cons u rest), j, σ => by
      rw [PlusCatalogue.forestMap, forestEvs, List.cons_append, List.cons_append, asmEvsG]
      on_goal 2 => simp
      simp only [PlusCatalogue.evToks, evCost]
      cases Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false] with
      | none => simp
      | some dup =>
          simp only [Option.map_some, Option.bind_some, Option.bind_some, evAsm, Ev.isSwap, Bool.false_eq_true,
            ↓reduceIte, asm_tokens]
          rw [asmEvsG_append, asmEvsG_append, treeMap_asm i s t (j + 1)]
          cases Cat.treeMap ws leg i s t (j + 1) with
          | none => simp
          | some tj =>
              simp only [Option.map_some, Option.bind_some]
              rw [forestMap_asm i s (.cons u rest) tj.2]
              cases Cat.forestMap ws leg i s (.cons u rest) tj.2 with
              | none => simp
              | some rj =>
                  simp [asmEvsG, PlusCatalogue.evToks, evCost, evAsm, Ev.isSwap, swapTop, asmTok, CExpr.tokens]
end

/-- **The tokens of the tree of a detached tree are those of its events**, assembled on a stack of segments. -/
theorem treeMap_eq_asm (i : ℕ) (s : Bool) (t : RTree) (j : ℕ) :
    (Cat.treeMap ws leg i s t j).map (fun p => (p.1.tokens, p.2)) = Cat.asmEvs ws leg i s j (treeEvs t) := by
  rw [PlusCatalogue.asmEvs, treeMap_asm]
  cases Cat.treeMap ws leg i s t j <;> simp

/-! ## The items of a tree from its events -/

/-- The items of an event. -/
def evItems : Ev → List Item
  | .xpre p inv => [if inv then Item.node p false else Item.node p true]
  | .xpost p inv => [if inv then Item.node p true else Item.node p false]
  | .rd _ p _ => [Item.node p false]
  | _ => []

/-- An event is a corner leaf. -/
def Ev.isCorner : Ev → Bool
  | .corner => true
  | _ => false

/-- **The items of a list of events**: none at a corner leaf. -/
def itemsOfEvs (es : List Ev) : Option (List Item) :=
  if es.any Ev.isCorner then none else some (es.flatMap evItems)

theorem itemsOfEvs_append (a b : List Ev) :
    itemsOfEvs (a ++ b) = (itemsOfEvs a).bind fun l => (itemsOfEvs b).map (l ++ ·) := by
  unfold itemsOfEvs
  by_cases ha : a.any Ev.isCorner <;> by_cases hb : b.any Ev.isCorner <;> simp [ha, hb]

mutual
/-- **The items of a tree are those of its events.** -/
theorem items_eq_evs : ∀ t : RTree, t.items = itemsOfEvs (treeEvs t)
  | .equality cs => by rw [RTree.items, treeEvs]; exact forest_items_eq_evs cs
  | .crossing _ p inv c => by
      rw [RTree.items, treeEvs, items_eq_evs c]
      unfold itemsOfEvs
      by_cases h : (treeEvs c).any Ev.isCorner <;> cases inv <;> simp [h, evItems, Ev.isCorner]
  | .readout _ k p d => by simp [RTree.items, treeEvs, itemsOfEvs, evItems, Ev.isCorner]
  | .corner _ => by simp [RTree.items, treeEvs, itemsOfEvs, Ev.isCorner]

theorem forest_items_eq_evs : ∀ cs : RForest, cs.items = itemsOfEvs (forestEvs cs)
  | .nil => by simp [RForest.items, forestEvs, itemsOfEvs, Ev.isCorner, evItems]
  | .cons t .nil => by
      rw [RForest.items, forestEvs, items_eq_evs t, RForest.items]
      unfold itemsOfEvs
      by_cases h : (treeEvs t).any Ev.isCorner <;> simp [h]
  | .cons t (.cons u rest) => by
      rw [RForest.items, forestEvs, items_eq_evs t, forest_items_eq_evs (.cons u rest)]
      unfold itemsOfEvs
      by_cases h1 : (treeEvs t).any Ev.isCorner <;> by_cases h2 : (forestEvs (.cons u rest)).any Ev.isCorner <;>
        simp [h1, h2, evItems, Ev.isCorner]
end

/-! ## The events from the tokens of a tree -/

mutual
/-- **The records of a tree** in preorder: a tag and its fields. -/
def treeRecs : RTree → List (List ℕ)
  | .equality cs => [0, cs.length] :: forestRecs cs
  | .crossing key p inv c => [1, key, p, inv.toNat] :: treeRecs c
  | .readout key k p d => [[2, key, k, p, d]]
  | .corner c => [[3, c]]

/-- The records of a forest. -/
def forestRecs : RForest → List (List ℕ)
  | .nil => []
  | .cons t rest => treeRecs t ++ forestRecs rest
end

/-- The number of fields of a record of the tag `t`. -/
def recArity : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | _ => 0

/-- **One step of the reading of the tokens of a tree into records**: the token joins the record being read, which
is complete when it has its fields. -/
def parseStep (st : List ℕ × List (List ℕ)) (x : ℕ) : List ℕ × List (List ℕ) :=
  if (st.1 ++ [x]).length = recArity ((st.1 ++ [x]).headD 0) + 1 then ([], st.2 ++ [st.1 ++ [x]])
  else (st.1 ++ [x], st.2)

mutual
/-- **The reading of the tokens of a tree gives its records.** -/
theorem parse_tree : ∀ (t : RTree) (acc : List (List ℕ)) (rest : List ℕ),
    (t.code ++ rest).foldl parseStep ([], acc) = rest.foldl parseStep ([], acc ++ treeRecs t)
  | .equality cs, acc, rest => by
      rw [RTree.code, treeRecs, List.cons_append, List.cons_append, List.foldl_cons, List.foldl_cons]
      have h1 : parseStep ([], acc) 0 = ([0], acc) := by simp [parseStep, recArity]
      have h2 : parseStep ([0], acc) cs.length = ([], acc ++ [[0, cs.length]]) := by simp [parseStep, recArity]
      rw [h1, h2, parse_forest cs]
      simp
  | .crossing key p inv c, acc, rest => by
      rw [RTree.code, treeRecs]
      simp only [List.cons_append, List.foldl_cons]
      have h : parseStep (parseStep (parseStep (parseStep ([], acc) 1) key) p) inv.toNat =
          ([], acc ++ [[1, key, p, inv.toNat]]) := by simp [parseStep, recArity]
      rw [h, parse_tree c]
      simp
  | .readout key k p d, acc, rest => by
      simp [RTree.code, treeRecs, parseStep, recArity]
  | .corner c, acc, rest => by
      simp [RTree.code, treeRecs, parseStep, recArity]

theorem parse_forest : ∀ (cs : RForest) (acc : List (List ℕ)) (rest : List ℕ),
    (cs.code ++ rest).foldl parseStep ([], acc) = rest.foldl parseStep ([], acc ++ forestRecs cs)
  | .nil, acc, rest => by simp [RForest.code, forestRecs]
  | .cons t more, acc, rest => by
      rw [RForest.code, forestRecs, List.append_assoc, parse_tree t, parse_forest more]
      simp
end

/-- A frame of the stack: the further legs still to be read and the events at its end. -/
abbrev Frame := ℕ × List Ev

/-- **The end of a subtree**: the frames whose legs are all read are closed with their events; at the next frame an
equality tensor of three legs is placed before every further leg but the last. -/
def cascade : List Frame → List Ev → List Frame × List Ev
  | [], evs => ([], evs)
  | (rem, post) :: st, evs =>
      if rem ≤ 1 then cascade st (evs ++ post)
      else if 2 ≤ rem - 1 then ((rem - 1, post ++ [Ev.swap]) :: st, evs ++ [Ev.dup])
      else ((rem - 1, post) :: st, evs)

/-- **One step of the reading of the records of a tree into events**: an equality tensor opens a frame of its
further legs (none: a failure; several: an equality tensor of three legs first), a crossing opens a frame of one leg
with its front, a readout leaf and a corner leaf end a subtree. -/
def machStep (st : List Frame × List Ev) (r : List ℕ) : List Frame × List Ev :=
  if r.length = 2 ∧ r.headD 0 = 0 then
    if r.getD 1 0 = 0 then cascade st.1 (st.2 ++ [Ev.empty])
    else if r.getD 1 0 = 1 then ((1, []) :: st.1, st.2)
    else ((r.getD 1 0, [Ev.swap]) :: st.1, st.2 ++ [Ev.dup])
  else if r.length = 4 ∧ r.headD 0 = 1 then
    ((1, [Ev.xpost (r.getD 2 0) (r.getD 3 0 == 1)]) :: st.1, st.2 ++ [Ev.xpre (r.getD 2 0) (r.getD 3 0 == 1)])
  else if r.length = 5 ∧ r.headD 0 = 2 then cascade st.1 (st.2 ++ [Ev.rd (r.getD 2 0) (r.getD 3 0) (r.getD 4 0)])
  else cascade st.1 (st.2 ++ [Ev.corner])

/-- The events of a forest read with its frame of further legs and the events `post`. -/
def forestTail : List RTree → List Ev → List Ev
  | [], post => post
  | [t], post => treeEvs t ++ post
  | t :: u :: more, post =>
      if 2 ≤ (u :: more).length then
        treeEvs t ++ [Ev.dup] ++ forestTail (u :: more) (post ++ [Ev.swap])
      else treeEvs t ++ forestTail (u :: more) post

/-- The trees of a forest. -/
def RForest.toList : RForest → List RTree
  | .nil => []
  | .cons t rest => t :: rest.toList

theorem RForest.length_toList : ∀ cs : RForest, cs.toList.length = cs.length
  | .nil => rfl
  | .cons t rest => by simp [RForest.toList, RForest.length, RForest.length_toList rest]

/-- The events of the further legs of an equality tensor, on the list of its trees. -/
def forestEvsL : List RTree → List Ev
  | [] => [Ev.empty]
  | [t] => treeEvs t
  | t :: u :: more => Ev.dup :: treeEvs t ++ forestEvsL (u :: more) ++ [Ev.swap]

theorem forestEvs_eq : ∀ cs : RForest, forestEvs cs = forestEvsL cs.toList
  | .nil => rfl
  | .cons t .nil => rfl
  | .cons t (.cons u more) => by
      rw [forestEvs, forestEvs_eq (.cons u more)]
      rfl

theorem rep_snoc (n : ℕ) (x : Ev) : List.replicate n x ++ [x] = x :: List.replicate n x := by
  rw [← List.replicate_succ', List.replicate_succ]

theorem forestTail_dup : ∀ (t u : RTree) (more : List RTree) (n : ℕ),
    [Ev.dup] ++ forestTail (t :: u :: more) (List.replicate (n + 1) (Ev.swap)) =
      forestEvsL (t :: u :: more) ++ List.replicate n (Ev.swap)
  | t, u, [], n => by
      simp [forestTail, forestEvsL, List.replicate_succ, rep_snoc]
  | t, u, v :: more, n => by
      have h2 : 2 ≤ (u :: v :: more).length := by simp
      rw [forestTail, if_pos h2]
      have ih := forestTail_dup u v more (n + 1)
      have hr : List.replicate (n + 1) (Ev.swap) ++ [Ev.swap] =
          List.replicate (n + 1 + 1) (Ev.swap) := by
        rw [← List.replicate_succ']
      rw [hr, forestEvsL]
      have : [Ev.dup] ++ (treeEvs t ++ [Ev.dup] ++
          forestTail (u :: v :: more) (List.replicate (n + 1 + 1) (Ev.swap))) =
          [Ev.dup] ++ treeEvs t ++ ([Ev.dup] ++
            forestTail (u :: v :: more) (List.replicate (n + 1 + 1) (Ev.swap))) := by
        simp
      rw [this, ih]
      simp [List.replicate_succ, rep_snoc]

mutual
/-- **The reading of the records of a tree** leaves the frames below it closed by its events. -/
theorem mach_tree : ∀ (t : RTree) (st : List Frame) (evs : List Ev) (rest : List (List ℕ)),
    (treeRecs t ++ rest).foldl machStep (st, evs) = rest.foldl machStep (cascade st (evs ++ treeEvs t))
  | .equality .nil, st, evs, rest => by
      simp [treeRecs, machStep, forestRecs, forestEvs, RForest.length, treeEvs]
  | .equality (.cons t .nil), st, evs, rest => by
      rw [treeRecs, List.cons_append, List.foldl_cons, treeEvs]
      have hl : (RForest.cons t .nil).length = 1 := rfl
      simp only [machStep, hl, List.length_cons, List.length_nil, List.headD_cons, List.getD_cons_succ,
        List.getD_cons_zero, and_self, ↓reduceIte, one_ne_zero]
      have := mach_forest (.cons t .nil) [] st evs rest (by simp [RForest.toList])
      simp only [RForest.toList, List.length_singleton] at this
      rw [this, forestTail, forestEvs, List.append_nil]
  | .equality (.cons t (.cons u more)), st, evs, rest => by
      rw [treeRecs, List.cons_append, List.foldl_cons, treeEvs]
      have hl : (RForest.cons t (.cons u more)).length = more.length + 2 := by simp [RForest.length]
      have hk0 : more.length + 2 ≠ 0 := by omega
      have hk1 : more.length + 2 ≠ 1 := by omega
      simp only [machStep, hl, List.length_cons, List.length_nil, List.headD_cons, List.getD_cons_succ,
        List.getD_cons_zero, and_self, ↓reduceIte, hk0, hk1]
      have hlen : (RForest.cons t (.cons u more)).toList.length = more.length + 2 := by
        rw [RForest.length_toList, hl]
      have := mach_forest (.cons t (.cons u more)) [Ev.swap] st (evs ++ [Ev.dup]) rest
        (by rw [hlen]; omega)
      rw [hlen] at this
      rw [this, forestEvs_eq, List.append_assoc]
      congr 3
      have h := forestTail_dup t u more.toList 0
      simp only [List.replicate_zero, List.append_nil, List.replicate_one] at h
      simpa [RForest.toList] using h
  | .crossing key p inv c, st, evs, rest => by
      rw [treeRecs, List.cons_append, List.foldl_cons]
      have : machStep (st, evs) [1, key, p, inv.toNat] =
          ((1, [Ev.xpost p inv]) :: st, evs ++ [Ev.xpre p inv]) := by
        cases inv <;> simp [machStep]
      rw [this, mach_tree c, treeEvs]
      simp [cascade]
  | .readout key k p d, st, evs, rest => by simp [treeRecs, machStep, treeEvs]
  | .corner c, st, evs, rest => by simp [treeRecs, machStep, treeEvs]

theorem mach_forest : ∀ (cs : RForest) (post : List Ev) (st : List Frame) (evs : List Ev) (rest : List (List ℕ)),
    0 < cs.toList.length →
    (forestRecs cs ++ rest).foldl machStep ((cs.toList.length, post) :: st, evs) =
      rest.foldl machStep (cascade st (evs ++ forestTail cs.toList post))
  | .nil, _, _, _, _, h => by simp [RForest.toList] at h
  | .cons t .nil, post, st, evs, rest, _ => by
      simp only [forestRecs, List.append_nil, RForest.toList, List.length_singleton]
      rw [mach_tree t]
      simp [cascade, forestTail]
  | .cons t (.cons u more), post, st, evs, rest, _ => by
      rw [forestRecs, List.append_assoc, mach_tree t]
      have hpos : 0 < (RForest.cons u more).toList.length := by simp [RForest.toList]
      have hlen : (RForest.cons t (.cons u more)).toList.length = (RForest.cons u more).toList.length + 1 := by
        simp [RForest.toList]
      rw [hlen]
      by_cases h2 : 2 ≤ (RForest.cons u more).toList.length
      · have hc : cascade (((RForest.cons u more).toList.length + 1, post) :: st) (evs ++ treeEvs t) =
            (((RForest.cons u more).toList.length, post ++ [Ev.swap]) :: st,
              evs ++ treeEvs t ++ [Ev.dup]) := by
          have h1 : ¬ ((RForest.cons u more).toList.length + 1 ≤ 1) := by omega
          rw [cascade, if_neg h1, if_pos (by omega), Nat.add_sub_cancel]
        rw [hc, mach_forest (.cons u more) _ st _ rest hpos]
        have hf : forestTail (RForest.cons t (.cons u more)).toList post =
            treeEvs t ++ [Ev.dup] ++
              forestTail (RForest.cons u more).toList (post ++ [Ev.swap]) := by
          simp only [RForest.toList] at h2 ⊢
          rw [forestTail, if_pos h2]
        rw [hf]
        simp
      · have hc : cascade (((RForest.cons u more).toList.length + 1, post) :: st) (evs ++ treeEvs t) =
            (((RForest.cons u more).toList.length, post) :: st, evs ++ treeEvs t) := by
          have h1 : ¬ ((RForest.cons u more).toList.length + 1 ≤ 1) := by omega
          rw [cascade, if_neg h1, if_neg (by omega), Nat.add_sub_cancel]
        rw [hc, mach_forest (.cons u more) _ st _ rest hpos]
        have hf : forestTail (RForest.cons t (.cons u more)).toList post =
            treeEvs t ++ forestTail (RForest.cons u more).toList post := by
          simp only [RForest.toList] at h2 ⊢
          rw [forestTail, if_neg h2]
        rw [hf]
        simp
end

/-- **The events of a tree from its tokens**: the records, then the events. -/
theorem treeEvs_of_code (t : RTree) :
    ((t.code.foldl parseStep ([], [])).2.foldl machStep ([], [])).2 = treeEvs t := by
  have h1 := parse_tree t [] []
  simp only [List.append_nil, List.foldl_nil, List.nil_append] at h1
  rw [h1]
  have h2 := mach_tree t [] [] []
  simp only [List.append_nil, List.foldl_nil, List.nil_append] at h2
  rw [h2]
  rfl

end SymPlGH.Paper.Section14Record
