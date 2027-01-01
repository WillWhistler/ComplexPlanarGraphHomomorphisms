module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVPrime

/-!
# Reading the distributed trees back from the tree input

Lemma 15.24 (u, v : R -> T are physical bimodule maps, given by bounded tensor
trees on consecutive intervals; the two trees of the tree input:
the tree state `u` and the compressed cup state `v′ = P_U v`; the trees of intervals are
read off these trees).

The tree input of a shaped input writes each of its two trees in preorder, the physical nodes numbered by the
codes of the physical alphabet (`recordTreeEncodingV`). The trees are read back in three steps:

* `Phase.parseTree`: a preorder word of node types read backwards with a stack, every node taking its children
  from the top of the stack, first child on top (`parseStep`); on the preorder word of a tree whose nodes have one
  child for each child edge (`PArity`, implied by well-typedness `PWT`) it returns the tree
  (`parseTree_preorder`);
* the codes decoded (`PhysCodes.dec`, `ptreeMap_dec_enc`);
* `RecordDatum.unphysRoot`: the physical root and slot nodes stripped, giving back the distributed tree with the
  types of its leaf positions (`unphysRoot_physRootOf`).

`RecordDatum.rawTree` composes the three; on the preorder word of the physical tree of a representing distributed
tree it returns that tree and its leaf types (`rawTree_physRootOf`). At the tree input of a shaped input whose two
trees are actual, the first raw tree reads back as the tree of its tree state and the second as the compressed cup
tree of its cap system (`rawTree_raw_fst`, `rawTree_raw_snd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open SymPlGH SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)

namespace PTree

variable {N : Type}

mutual
/-- **Relabelling twice is relabelling by the composite.** -/
theorem map_map {N' N'' : Type} (g : N → N') (g' : N' → N'') :
    ∀ t : PTree N, map g' (map g t) = map (g' ∘ g) t
  | node k cs => by
    simp only [map, Function.comp_apply, mapL_mapL g g' cs]
/-- Mapping a tree list twice is mapping by the composite. -/
theorem mapL_mapL {N' N'' : Type} (g : N → N') (g' : N' → N'') :
    ∀ cs : List (PTree N), mapL g' (mapL g cs) = mapL (g' ∘ g) cs
  | [] => rfl
  | c :: cs => by
    simp only [mapL, map_map g g' c, mapL_mapL g g' cs]
end

mutual
/-- **Relabelling by the identity.** -/
theorem map_id' : ∀ t : PTree N, map (fun k => k) t = t
  | node k cs => by
    simp only [map, mapL_id' cs]
/-- Mapping a tree list by the identity leaves it unchanged. -/
theorem mapL_id' : ∀ cs : List (PTree N), mapL (fun k => k) cs = cs
  | [] => rfl
  | c :: cs => by
    simp only [mapL, map_id' c, mapL_id' cs]
end

end PTree

variable {L : ExactFieldPresentation} {S : SiteAlphabet} (T : TreeAlphabet L S)

/-- **One node of the stack reading of a preorder word, read backwards**: the node takes its children from the top
of the stack, first child on top. -/
def parseStep (stack : Option (List (PTree (Fin T.nodes)))) (k : Fin T.nodes) :
    Option (List (PTree (Fin T.nodes))) :=
  stack.bind fun st =>
    if childCount T k ≤ st.length then
      some (PTree.node k (st.take (childCount T k)) :: st.drop (childCount T k))
    else none

/-- **The tree written by a preorder word**, when the word is one tree. -/
def parseTree (preorder : List (Fin T.nodes)) : Option (PTree (Fin T.nodes)) :=
  match preorder.reverse.foldl (parseStep T) (some []) with
  | some [t] => some t
  | _ => none



/-- The values of a tree list form a list of the same length. -/
theorem length_pvalueL : ∀ cs : List (PTree (Fin T.nodes)), (pvalueL T cs).length = cs.length
  | [] => rfl
  | _ :: cs => by simp only [pvalueL, List.length_cons, length_pvalueL cs]


end SymPlGH.Evaluation.Odd.Phase

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Phase (PTree TreeAlphabet parseTree PWT)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)



end RecordDatum

end SymPlGH.Evaluation.Odd.Record
