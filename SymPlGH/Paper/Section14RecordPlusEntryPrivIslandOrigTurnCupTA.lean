module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnKitTA

/-!
# The agreement of the second cups of an island tree with its strip tables (Section 14.10; proof of Lemma 14.23)

The **agreement of the second cups** of a tree of a detached tree and of its enlarged tree (`islandCupTA`) is built by
the recursion on the tree like the agreement of the turn tuples (`islandTA`), on the same slices: at every crossing
node every slot of the cup of the inverse crossing carries the value of the slot of the strip table at the same place
(`islandCupStripTA`), accumulated over the forests of the equality tensors, around the listed readouts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

section Agreement

variable {Q : PlusData} (Cat : PlusCatalogue Q) (X X' : CompressedExpansion Q.R.signature) (wsC ws ws₂ : WordProgram)
  (letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (s : Bool) (I : IslandPorts Q.R.signature) (word : ℕ → Word) {d : ℕ}

/-- **The agreement of the second cup at a crossing node** on the string of the node `p` (the port `(p, b)` of the
flattened node) at the written words from `kk` on, around the subtree `cj` and the enlarged subtree `e` with the
agreement `TA`: the slot `2 |Y| + k` of the crossing node (the slot `k` of the cup of the inverse crossing) and the slot
`k` of the strip table carry one value, for every `k < 2 |Y|`, and `TA` holds on the slices of the subtrees. -/
def islandCupStripTA (p : ℕ) (b : Bool) (kk : ℕ) (cj e : CExpr Q.R.signature)
    (TA : List (Fin d) → List (Fin d) → Prop) (t t' : List (Fin d)) : Prop :=
  (∀ k < 2 * (portWordAt ws (Cat.flatAddr wsC p, b)).length,
      TurnEq t t' (2 * (portWordAt ws (Cat.flatAddr wsC p, b)).length + k) k) ∧
    TA ((t.drop (nTurns X ws letterCup (.tensor (.identity (Cat.colourPort wsC s false)) (.cup (Cat.flatAddr wsC p, b))) +
          nTurns X ws letterCup (Cat.crossRight wsC s false [(Cat.flatAddr wsC p, b)]))).take (nTurns X ws letterCup cj))
      ((t'.drop (nTurns X' ws₂ letterCup'
          (.table (I.labSl (SymPlGH.Record.Direct.portWord word (Cat.nodePort wsC p b))) I.leg (I.wp (kk + 2))))).take
        (nTurns X' ws₂ letterCup' e))

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature) (i : ℕ) (lab : ℕ → ℕ) (Zw : ℕ → Word)

/-- **The agreement of the second cups of a tree of a detached tree with the strip tables of its enlarged tree**, at
the counter `j` and the written words from `kk` on: the agreement of the second cup at every crossing node
(`islandCupStripTA`), accumulated over the forests of the equality tensors (`accTA`), around the listed readouts. -/
def islandCupTA (t : RTree) (j kk : ℕ) : List (Fin d) → List (Fin d) → Prop :=
  treeTAG Cat wsC leg i s I word lab Zw (islandCupStripTA Cat X X' wsC ws ws₂ letterCup letterCup' s I word)
    (fun F₁ e₁ TA₁ L => accTA X ws letterCup X' ws₂ letterCup' (.identity (0, false))
      (.table I.labDp I.leg I.leg2) L F₁ e₁ TA₁) t j kk

end Agreement

end SymPlGH.Paper.Section14Record
