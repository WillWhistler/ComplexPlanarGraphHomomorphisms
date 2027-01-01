module

public import SymPlGH.Evaluation.Odd.Record.BondFixedTree

/-!
# The instructions of the record tree of a tree with bonds

Lemmas 12.7 and 12.8 (at a node of the tree all permitted local choices and all combinations of child list
members are taken), Lemma 15.23.

The record tree of a tree with bonds (`fixedOf`) has as postorder instructions the blocks of the items of the tree in
reversed preorder (`postorder_fixedOf`): a leaf gives its leaf instruction, a node with `n` children its `n - 1`
binary instructions and its unary instruction (`itemBlock`, `nodeBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record

namespace DTree

section Items

variable {ν : Type}

mutual
/-- **The items of a tree in preorder**, its leaves numbered from `p` on: the index of a leaf, a node with its number
of children. -/
def preItems : DTree ν → ℕ → List (ℕ ⊕ (ν × ℕ))
  | leaf, p => [Sum.inl p]
  | node k cs, p => Sum.inr (k, cs.length) :: preItemsL cs p
/-- The items of a list of trees in preorder. -/
def preItemsL : List (DTree ν) → ℕ → List (ℕ ⊕ (ν × ℕ))
  | [], _ => []
  | c :: cs, p => preItems c p ++ preItemsL cs (p + c.leaves)
end

end Items

variable {K : Type} {A : DAlphabet K} {Ch Lf U Bx : Type} {B : ℕ}
variable (tagAt : ℕ → Lf) (allowed : Lf → List Ch) (c₀ : Ch)

/-- **The instructions of a node with `n` children**: the binary instructions of its children after the first, then
its unary instruction. -/
def nodeBlock (k : A.node) (n : ℕ) :
    List (FixedRecordInstruction Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx)) :=
  (List.range' 1 (n - 1)).map (fun t => Sum.inr (Sum.inr (Sum.inl (k, ⟨t % (B + 1),
    Nat.mod_lt _ (Nat.succ_pos B)⟩), [c₀]))) ++ [Sum.inr (Sum.inl (Sum.inl k, [c₀]))]

/-- **The instructions of an item**: a leaf with its permitted choices, or a node. -/
def itemBlock : ℕ ⊕ (A.node × ℕ) → List (FixedRecordInstruction Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx))
  | Sum.inl q => [Sum.inl (tagAt q, allowed (tagAt q))]
  | Sum.inr kn => nodeBlock (U := U) (Bx := Bx) (B := B) c₀ kn.1 kn.2

mutual
/-- **The postorder of the record tree of a tree with bonds** is the instructions of its items in reversed
preorder. -/
theorem postorder_fixedOf (hne : ∀ k, A.outputs k ≠ []) : ∀ (T : DTree A.node) (p : ℕ), WF A T →
    (fixedOf (B := B) (U := U) (Bx := Bx) tagAt allowed c₀ T p).postorder =
      (preItems T p).reverse.flatMap (itemBlock (U := U) (Bx := Bx) (B := B) tagAt allowed c₀)
  | leaf, p, _ => by simp [fixedOf, preItems, itemBlock, FixedRecordTree.postorder]
  | node k [], _, hT => absurd (List.length_eq_zero_iff.mp hT.1) (hne k)
  | node k (c :: cs), p, hT => by
    obtain ⟨-, hc, hcs⟩ := hT
    rw [fixedOf, FixedRecordTree.postorder, postorder_fixedChain hne k 1 (fixedOf tagAt allowed c₀ c p) cs
      (p + c.leaves) hcs, postorder_fixedOf hne c p hc]
    simp only [preItems, preItemsL, List.reverse_cons, List.reverse_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, itemBlock, nodeBlock, List.length_cons,
      Nat.add_sub_cancel, List.append_assoc]
/-- The postorder of the binary nodes of the children of a node from its `i`-th child on. -/
theorem postorder_fixedChain (hne : ∀ k, A.outputs k ≠ []) : ∀ (k : A.node) (i : ℕ)
    (acc : FixedRecordTree Ch Lf (A.node ⊕ U) ((A.node × Fin (B + 1)) ⊕ Bx)) (cs : List (DTree A.node)) (p : ℕ),
    WFL A cs →
    (fixedChain tagAt allowed c₀ k i acc cs p).postorder =
      (preItemsL cs p).reverse.flatMap (itemBlock (U := U) (Bx := Bx) (B := B) tagAt allowed c₀) ++
        acc.postorder ++ (List.range' i cs.length).map (fun t => Sum.inr (Sum.inr (Sum.inl (k, ⟨t % (B + 1),
          Nat.mod_lt _ (Nat.succ_pos B)⟩), [c₀])))
  | k, i, acc, [], p, _ => by simp [fixedChain, preItemsL]
  | k, i, acc, c :: cs, p, hcs => by
    obtain ⟨hc, hcs⟩ := hcs
    rw [fixedChain, postorder_fixedChain hne k (i + 1) _ cs (p + c.leaves) hcs, FixedRecordTree.postorder,
      postorder_fixedOf hne c p hc]
    simp only [preItemsL, List.reverse_append, List.flatMap_append, List.length_cons, List.range'_succ,
      List.map_cons, List.append_assoc, List.singleton_append]
end

end DTree

end SymPlGH.Evaluation.Odd.Record
