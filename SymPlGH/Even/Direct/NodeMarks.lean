module

public import SymPlGH.Even.Direct.OwnerOccNode

/-!
# The starts of the nodes of a state

See Section 12. Every node of a state has one list of starts (`nodeMarksOf`). A coupon
node has the reader variables of its leaving letters and the read variables of its strand starts (`couponNodeMarks`);
a coupon node of list `1` reads no letter of its row, and its starts are its reads (`nodeMarksOf_listOne`).
An owner has the start variables among its carried variables (the reader variables of the outputs of its occurrences
and the variables of its tables), with the labels of their decorated letters, and the read variables of its strand
starts (`ownerMarks`). A junction has no carried variable, so its starts are its reads (`ownerMarks_junction`), as
`live_junctionNode` asks. An owner read from the empty word reads no input, its read layers included
(`inLen_nodeExprReads_owner`). With these, `live_couponNode`,
`live_junctionNode` and `live_occTreeNode` give the live state of each node at the starts `nodeMarksOf`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)

/-- **The starts of an owner** (Lemma 14.34): the start variables among its carried variables, the reader
variables of the outputs of its occurrences and the variables of its tables, with the labels of their decorated
letters, then the read variables of its strand starts. -/
def ownerMarks (p : MacroState) (v : MacroVertex) (recipe : Recipe) : StartMarks :=
  (startMarks (compressDeco progOf addrOf p)
    (passCarried NT (compressWords progOf addrOf p) (raOf p) (fun _ => []) (segsAt p)
      (cwDecoOf NT progOf addrOf raOf (fun _ _ => []) segsAt memOf p v)
        (cvDecoOf NT progOf addrOf raOf (fun _ _ => []) segsAt memOf p v)
      (compressDeco progOf addrOf p) recipe 0 0 [])
    (recipeStart NT (compressWords progOf addrOf p) (raOf p) recipe 0) ++
    readsMarks (compressDeco progOf addrOf p) (readEnd (compressDeco progOf addrOf p)) v.2
      (nVars (recipeC NT (compressWords progOf addrOf p) (raOf p) (fun _ => []) recipe))
        (startPieces progOf addrOf p), [])

/-- **The starts of the nodes of a state**: those of a coupon node, only its reads at a coupon node of list `1`, and
those of an owner. -/
def nodeMarksOf (p : MacroState) (v : MacroVertex) : StartMarks :=
  match v.1 with
  | .inl l => if NT.listOne l then
      (readsMarks (compressDeco progOf addrOf p) (readEnd (compressDeco progOf addrOf p)) v.2
        (nVars (nodeExpr NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) v))
        (startPieces progOf addrOf p), [])
    else couponNodeMarks NT T progOf addrOf raOf segsAt p v
  | .inr recipe => ownerMarks NT progOf addrOf raOf segsAt memOf p v recipe

end SymPlGH.Record.Direct
