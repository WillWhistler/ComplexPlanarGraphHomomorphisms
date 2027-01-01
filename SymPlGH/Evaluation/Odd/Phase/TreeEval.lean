module

public import SymPlGH.Evaluation.Odd.Phase.TreeOverlap

/-!
# Trees given in preorder

Lemma 15.24 (bounded tensor trees, each node composing its children
by a fixed bounded map).

A tree of node types, written in preorder, is evaluated by `evalTree` to the value computed
node by node from the values of the children.

* `PTree`: rose trees of node types; `preorder`.
* `pvalue`: the value of a tree, node by node (`nodeCoordinates`, `nodeWord`).
* `PWT`: every node has its children with the input types of its child edges.
* `evalTree_preorder`: `evalTree T (preorder t) = some (pvalue T t)` for well-typed `t`.
* `sumCodes`, `sum_assignment`: sums over the assignments of a word as nested sums over codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-- **A tree of node types**: a node and its children, in the order of its child edges. -/
inductive PTree (N : Type) where
  | node : N → List (PTree N) → PTree N

namespace PTree

variable {N : Type}

mutual
/-- The node types of a tree in preorder. -/
def preorder : PTree N → List N
  | node k cs => k :: preorderL cs
/-- The node types of a list of trees in preorder, one after the other. -/
def preorderL : List (PTree N) → List N
  | [] => []
  | c :: cs => preorder c ++ preorderL cs
end

mutual
/-- Relabel the nodes of a tree. -/
def map {N' : Type} (g : N → N') : PTree N → PTree N'
  | node k cs => node (g k) (mapL g cs)
/-- Relabel the nodes of a list of trees. -/
def mapL {N' : Type} (g : N → N') : List (PTree N) → List (PTree N')
  | [] => []
  | c :: cs => map g c :: mapL g cs
end

mutual
/-- The preorder of a mapped tree is the mapped preorder. -/
theorem preorder_map {N' : Type} (g : N → N') : ∀ t : PTree N, preorder (map g t) = (preorder t).map g
  | node k cs => by
    simp only [map, preorder, List.map_cons, preorderL_mapL g cs]
/-- The preorder of relabelled trees is the relabelled preorder. -/
theorem preorderL_mapL {N' : Type} (g : N → N') :
    ∀ cs : List (PTree N), preorderL (mapL g cs) = (preorderL cs).map g
  | [] => rfl
  | c :: cs => by
    simp only [mapL, preorderL, List.map_append, preorder_map g c, preorderL_mapL g cs]
end

end PTree

variable {L : ExactFieldPresentation} {S : SiteAlphabet} (T : TreeAlphabet L S)

mutual
/-- **The value of a tree**, node by node. -/
def pvalue : PTree (Fin T.nodes) → SubtreeValue L S T.edges
  | .node k cs => (T.input k, nodeWord T (T.outputs k) (pvalueL cs),
      fun i leaves => nodeCoordinates T k i [] (T.outputs k) (pvalueL cs) leaves)
/-- The values of a list of trees. -/
def pvalueL : List (PTree (Fin T.nodes)) → List (SubtreeValue L S T.edges)
  | [] => []
  | c :: cs => pvalue c :: pvalueL cs
end

mutual
/-- **Well-typed trees**: every node has one child for each child edge, of its input type. -/
def PWT : PTree (Fin T.nodes) → Prop
  | .node k cs => (pvalueL T cs).length = childCount T k ∧
      (pvalueL T cs).map Prod.fst = (T.outputs k).filterMap Sum.getRight? ∧ PWTL cs
/-- Well-typed lists of trees. -/
def PWTL : List (PTree (Fin T.nodes)) → Prop
  | [] => True
  | c :: cs => PWT c ∧ PWTL cs
end

mutual
/-- Evaluating the reversed preorder of a well-typed tree on a stack pushes the value of the tree. -/
theorem fold_preorder (st : List (SubtreeValue L S T.edges)) :
    ∀ t : PTree (Fin T.nodes), PWT T t →
      (PTree.preorder t).reverse.foldl (stackStep T) (some st) = some (pvalue T t :: st)
  | .node k cs, ⟨h1, h2, h3⟩ => by
    rw [PTree.preorder, List.reverse_cons, List.foldl_append, fold_preorderL st cs h3]
    simp only [List.foldl_cons, List.foldl_nil, stackStep, Option.bind_some]
    have ht : (pvalueL T cs ++ st).take (childCount T k) = pvalueL T cs := by
      rw [← h1, List.take_left']
      rfl
    have hd : (pvalueL T cs ++ st).drop (childCount T k) = st := by
      rw [← h1, List.drop_left']
      rfl
    simp only [ht, hd, h1, h2, and_self, ite_true]
    rfl
/-- Evaluating the reversed preorder of a well-typed forest on a stack pushes the values of the
    trees. -/
theorem fold_preorderL (st : List (SubtreeValue L S T.edges)) :
    ∀ cs : List (PTree (Fin T.nodes)), PWTL T cs →
      (PTree.preorderL cs).reverse.foldl (stackStep T) (some st) = some (pvalueL T cs ++ st)
  | [], _ => rfl
  | c :: cs, ⟨h1, h2⟩ => by
    rw [PTree.preorderL, List.reverse_append, List.foldl_append, fold_preorderL st cs h2,
      fold_preorder _ c h1]
    rfl
end

/-- **A well-typed tree written in preorder evaluates to its value.** -/
theorem evalTree_preorder (t : PTree (Fin T.nodes)) (ht : PWT T t) :
    evalTree T (PTree.preorder t) = some (pvalue T t) := by
  unfold evalTree
  rw [fold_preorder T [] t ht]


/-- **Nested sums over codes**: `Σ_{c₁ < d₁} Σ_{c₂ < d₂} … f [c₁, c₂, …]`. -/
def sumCodes {M : Type} [AddCommMonoid M] : List ℕ → (List ℕ → M) → M
  | [], f => f []
  | d :: ds, f => ∑ c ∈ Finset.range d, sumCodes ds fun cs => f (c :: cs)

/-- A sum over codes of a concatenation is an iterated sum. -/
theorem sumCodes_append {M : Type} [AddCommMonoid M] :
    ∀ (ds ds' : List ℕ) (f : List ℕ → M),
      sumCodes (ds ++ ds') f = sumCodes ds fun cs => sumCodes ds' fun cs' => f (cs ++ cs')
  | [], _, _ => rfl
  | d :: ds, ds', f => by
    simp only [List.cons_append, sumCodes]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sumCodes_append ds ds']

/-- Scalars on the left factor out of code sums. -/
theorem sumCodes_mul {M : Type} [CommRing M] (a : M) :
    ∀ (ds : List ℕ) (f : List ℕ → M), a * sumCodes ds f = sumCodes ds fun cs => a * f cs
  | [], _ => rfl
  | d :: ds, f => by
    simp only [sumCodes, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => sumCodes_mul a ds _

/-- Scalars on the right factor out of code sums. -/
theorem sumCodes_mul_right {M : Type} [CommRing M] (a : M) :
    ∀ (ds : List ℕ) (f : List ℕ → M), sumCodes ds (fun cs => f cs * a) = sumCodes ds f * a
  | [], _ => rfl
  | d :: ds, f => by
    simp only [sumCodes, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => sumCodes_mul_right a ds _

/-- Code sums commute with finite sums. -/
theorem sumCodes_sum {M ι : Type} [AddCommMonoid M] (s : Finset ι) :
    ∀ (ds : List ℕ) (f : ι → List ℕ → M),
      sumCodes ds (fun cs => ∑ i ∈ s, f i cs) = ∑ i ∈ s, sumCodes ds (f i)
  | [], _ => rfl
  | d :: ds, f => by
    simp only [sumCodes]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => sumCodes_sum s ds _

/-- Code sums depend only on the values at valid codes. -/
theorem sumCodes_congr {M : Type} [AddCommMonoid M] :
    ∀ (ds : List ℕ) (f g : List ℕ → M),
      (∀ cs, cs.length = ds.length → (∀ i (h₁ : i < cs.length) (h₂ : i < ds.length), cs[i] < ds[i]) →
        f cs = g cs) → sumCodes ds f = sumCodes ds g
  | [], f, g, h => h [] rfl fun i h₁ => by simp at h₁
  | d :: ds, f, g, h => by
    simp only [sumCodes]
    refine Finset.sum_congr rfl fun c hc => sumCodes_congr ds _ _ fun cs hl hlt => ?_
    refine h (c :: cs) (by simp [hl]) fun i h₁ h₂ => ?_
    cases i with
    | zero => simpa using Finset.mem_range.mp hc
    | succ i => simpa using hlt i (by simpa using h₁) (by simpa using h₂)

/-- **Sums over the assignments of a word** are nested sums over the codes of its positions. -/
theorem sum_assignment {M : Type} [AddCommMonoid M] :
    ∀ (word : List (Fin S.types)) (F : List ℕ → M),
      ∑ x : Overlap.Assignment (S := S) word, F ((List.range word.length).map (letterAt x)) =
        sumCodes (word.map S.spin) F
  | [], F => by
    simp [sumCodes]
  | a :: word, F => by
    refine (Fintype.sum_equiv
      (Fin.consEquiv fun i : Fin ((a :: word).length) => Fin (S.spin (a :: word)[i])).symm _
      (fun p => F ((List.range (a :: word).length).map (letterAt (S := S) (word := a :: word)
        ((Fin.consEquiv fun i : Fin ((a :: word).length) => Fin (S.spin (a :: word)[i])) p))))
      (fun x => by rw [Equiv.apply_symm_apply])).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [List.map_cons, sumCodes]
    rw [← Fin.sum_univ_eq_sum_range (fun c => sumCodes (word.map S.spin) fun cs => F (c :: cs))]
    refine Fintype.sum_congr _ _ fun y => ?_
    rw [← sum_assignment word fun cs => F (y.val :: cs)]
    refine Fintype.sum_congr _ _ fun x => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    change List.map _ (List.range (word.length + 1)) = _
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hp' : p < word.length := List.mem_range.mp hp
    have hp'' : p + 1 < (a :: word).length := by simpa using hp'
    simp only [Function.comp_apply, letterAt, hp', hp'', dite_true]
    rfl

end SymPlGH.Evaluation.Odd.Phase
