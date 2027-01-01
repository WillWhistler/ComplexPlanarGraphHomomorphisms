module

public import SymPlGH.Paper.Section14DiscLinkedShapes
public import SymPlGH.Paper.Section14DiscAtomShapesA
public import SymPlGH.Paper.Section14DiscAtomShapesB
public import SymPlGH.Paper.Section14DiscAtomShapesC

/-!
# The parts of all nodes of a record have their blocks and shapes (Section 14.10, Lemma 14.55)

Along the expressions of a record (`partsFrom`), at the legs of the discs, the parts of every node have their blocks
and their shapes (`NodeFacts`), node by node: the parts of a node have them when those of the earlier nodes do
(`nodeFacts_node`), and a node that is not yet written has no parts. So the disc of every node, in particular that of
the root, has the shapes of its parts (`atomShapes_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The parts of one node of a record have their blocks and shapes**, at the legs of the discs, when those of the
earlier nodes do. -/
theorem nodeFacts_node (hL : Cat.WordsListed r.program) (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hsp : ∀ t w m, ENode.detached t w ∈ r.exprs → (K.detached t r.program w).src = [m] →
      t.SpellsV Cat r.program (Cat.side m))
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P)
    (henv : ∀ j, NodeFacts Cat r.program (env j)) {i : ℕ} {e : ENode} (he : r.exprs[i]? = some e) :
    NodeFacts Cat r.program (nodeParts Cat r.program (Record.discLeg Cat K r) K legs G env i e) := by
  have hmem : e ∈ r.exprs := List.mem_of_getElem? he
  cases e with
  | fixed t s g => exact nodeFacts_fixed Cat K r he legs G env
  | cup p => exact nodeFacts_cup Cat r.program _ K legs G env i hL henv p
  | juxt a b => exact nodeFacts_juxt Cat r.program _ K legs G env i hL henv a b
  | placeCup p a n => exact nodeFacts_placeCup (Cat := Cat) (ws := r.program) _ K legs G env i henv p a n
  | rotate a k => exact nodeFacts_rotate (Cat := Cat) (ws := r.program) _ K legs G env i hL henv a k
  | close a n p => exact nodeFacts_close (Cat := Cat) (ws := r.program) _ K legs G env i hL henv a n p
  | apply m a => exact nodeFacts_apply Cat r.program _ K legs G env i hL henv m a
  | scalar c a => exact nodeFacts_scalar Cat r.program _ K legs G env i hL henv c a
  | fixedMap t s g => exact nodeFacts_fixedMap Cat K r he legs G env
  | transport p w inv => simp only [nodeParts]; exact nodeFacts_none Cat r.program
  | detached t w =>
      exact nodeFacts_detached Cat K r hL hB he (hbelow _ hmem) (fun m hm => hsp t w m hmem hm) legs G env
  | mtensor a b => exact nodeFacts_mtensor Cat r.program _ K legs G env i hL henv a b
  | mcomp a b => exact nodeFacts_mcomp Cat r.program _ K legs G env i hL henv a b
  | bend a n => exact nodeFacts_bend Cat r.program _ K legs G env i hL henv a n
  | ident p => exact nodeFacts_ident Cat r.program _ K legs G env i hL henv p
  | rotMap tR tL j k => exact nodeFacts_rotMap Cat K r hL he legs G env (henv j)

/-- **The parts of the nodes of a record written along its expressions have their blocks and shapes.** -/
theorem nodeFacts_partsFrom (hL : Cat.WordsListed r.program) (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hsp : ∀ t w m, ENode.detached t w ∈ r.exprs → (K.detached t r.program w).src = [m] →
      t.SpellsV Cat r.program (Cat.side m))
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) :
    ∀ (rest : List ENode) (acc : List (NodeParts P)), r.exprs.drop acc.length = rest →
      (∀ x ∈ acc, NodeFacts Cat r.program x) →
      ∀ x ∈ partsFrom Cat r.program (Record.discLeg Cat K r) K legs G acc.length acc rest,
        NodeFacts Cat r.program x
  | [], acc, _, hacc => by simpa [partsFrom] using hacc
  | e :: rest, acc, hsplit, hacc => by
      have he : r.exprs[acc.length]? = some e := by
        have := congrArg (fun l => l[0]?) hsplit
        simpa [List.getElem?_drop] using this
      have henv : ∀ j, NodeFacts Cat r.program (acc.getD j ⟨none, none, none⟩) := by
        intro j
        rw [List.getD_eq_getElem?_getD]
        rcases h : acc[j]? with _ | x
        · exact nodeFacts_none Cat r.program
        · exact hacc x (List.mem_of_getElem? h)
      have hnew := nodeFacts_node Cat K r hL hB hbelow hsp legs G _ henv he
      have hrec := nodeFacts_partsFrom hL hB hbelow hsp legs G rest
        (acc ++ [nodeParts Cat r.program (Record.discLeg Cat K r) K legs G
          (fun j => acc.getD j ⟨none, none, none⟩) acc.length e])
        (by
          rw [List.length_append, List.length_singleton, ← List.drop_drop, hsplit]
          rfl)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hacc x hx
          · simp only [List.mem_singleton] at hx; subst hx; exact hnew)
      simpa [partsFrom, List.length_append] using hrec

/-- **The disc of every node of a record has the shapes of its parts**, and is built from blocks with their starts, at
the legs of the discs (Lemma 14.55): in particular the disc of the root. -/
theorem atomShapes_root (hL : Cat.WordsListed r.program) (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hsp : ∀ t w m, ENode.detached t w ∈ r.exprs → (K.detached t r.program w).src = [m] →
      t.SpellsV Cat r.program (Cat.side m)) (i : ℕ) :
    NodeFacts Cat r.program ((partsFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
      (Record.gapPlan Cat K r) 0 [] r.exprs).getD i ⟨none, none, none⟩) := by
  have h := nodeFacts_partsFrom Cat K r hL hB hbelow hsp (r.exprLegs K) (Record.gapPlan Cat K r) r.exprs []
    (by simp) (by simp)
  rw [List.getD_eq_getElem?_getD]
  rcases hx : (partsFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) (Record.gapPlan Cat K r) 0 []
    r.exprs)[i]? with _ | x
  · exact nodeFacts_none Cat r.program
  · exact h x (List.mem_of_getElem? hx)

end SymPlGH.Paper.Section14Composite
