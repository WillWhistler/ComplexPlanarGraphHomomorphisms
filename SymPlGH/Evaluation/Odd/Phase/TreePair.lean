module

public import SymPlGH.Evaluation.Odd.Phase.TreeEval

/-!
# The pairing of two trees of the same shape

See Section 13.

For two trees of the same shape (node types with the same input edge type and the same outputs at corresponding
places), the pairing `Σ_x conj(v(j, x)) u(i, x)` over the assignments of their common leaf word is computed node by
node: at a node, a letter output contributes one shared index, a child output a sum over the two child indices
against the pairing of the two children (`pairCoordinates`). The pairing matrices of the subtrees are carried by a
stack along the two preorders read from the right (`pairStep`, `evalPair`), as the values in `evalTree`.

* `PairValue`, `pairCoordinates`, `pairWord`: the pairing data of a pair of subtrees and of a pair of nodes.
* `SameShape`, `pairValue`: pairs of trees of the same shape and their pairing data, node by node.
* `pairValue_spec`: the pairing data are the input edge type, the leaf word and the pairing matrix of the two values.
* `pairStep`, `evalPair`, `evalPair_preorder`: the stack evaluation along the two preorders.
* `treePairCoefficient`, `treePairCoefficient_preorder`: `Σ_{i,j} reading i j Σ_x conj(v(j,x)) u(i,x)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open SymPlGH SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} (T : TreeAlphabet L S) (conj : L.K →+* L.K)

/-- **The pairing data of a pair of subtrees**: the input edge type, the leaf word and the pairing matrix. -/
abbrev PairValue (L : ExactFieldPresentation) (S : SiteAlphabet) (edges : ℕ) :=
  Fin edges × List (Fin S.types) × (ℕ → ℕ → L.K)

/-- **The pairing of two nodes with the same outputs** from the pairings of their children, the outputs read in order:
a letter output takes one index shared by the two nodes, a child output sums over the two child indices against the
pairing of the two children. -/
def pairCoordinates (k k' : Fin T.nodes) (i j : ℕ) :
    List ℕ → List ℕ → List (Fin S.types ⊕ Fin T.edges) → List (PairValue L S T.edges) → L.K
  | pre, pre', [], _ => conj (T.coeff k' j pre') * T.coeff k i pre
  | pre, pre', .inl a :: outs, children =>
      ∑ c ∈ Finset.range (S.spin a), pairCoordinates k k' i j (pre ++ [c]) (pre' ++ [c]) outs children
  | pre, pre', .inr e :: outs, children =>
      match children with
      | [] => 0
      | child :: rest =>
          ∑ j₁ : Fin (T.edgeDim e), ∑ j₂ : Fin (T.edgeDim e),
            child.2.2 j₁ j₂ * pairCoordinates k k' i j (pre ++ [j₁.val]) (pre' ++ [j₂.val]) outs rest

/-- The leaf word of a pair of nodes from the leaf words of the children. -/
def pairWord : List (Fin S.types ⊕ Fin T.edges) → List (PairValue L S T.edges) → List (Fin S.types)
  | [], _ => []
  | .inl a :: outs, children => a :: pairWord outs children
  | .inr _ :: outs, [] => pairWord outs []
  | .inr _ :: outs, child :: rest => child.2.1 ++ pairWord outs rest

/-- **Aligned children**: the two subtree values have the same leaf word, the first and the pairing data have the
same input edge type and leaf word, and the pairing matrix is the pairing of the two values. -/
def Aligned : List (SubtreeValue L S T.edges) → List (SubtreeValue L S T.edges) → List (PairValue L S T.edges) → Prop
  | [], [], [] => True
  | U :: Us, V :: Vs, P :: Ps =>
      U.2.1 = V.2.1 ∧ P.1 = U.1 ∧ P.2.1 = U.2.1 ∧
        (∀ j₁ j₂, P.2.2 j₁ j₂ = sumCodes (U.2.1.map S.spin) fun l => conj (V.2.2 j₂ l) * U.2.2 j₁ l) ∧
        Aligned Us Vs Ps
  | _, _, _ => False

variable {T conj}

/-- Aligned pair values have the shapes of the first values. -/
theorem Aligned.map_fst : ∀ {Us Vs : List (SubtreeValue L S T.edges)} {Ps : List (PairValue L S T.edges)},
    Aligned T conj Us Vs Ps → Ps.map Prod.fst = Us.map Prod.fst
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨_, h2, _, _, h⟩ => by
    simp only [List.map_cons, h2, Aligned.map_fst h]
  | [], _ :: _, _, h => h.elim
  | [], [], _ :: _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

/-- Aligned pair values have the length of the first values. -/
theorem Aligned.length : ∀ {Us Vs : List (SubtreeValue L S T.edges)} {Ps : List (PairValue L S T.edges)},
    Aligned T conj Us Vs Ps → Ps.length = Us.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨_, _, _, _, h⟩ => by simp only [List.length_cons, Aligned.length h]
  | [], _ :: _, _, h => h.elim
  | [], [], _ :: _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

/-- **The node identity**: for aligned children, the two nodes have the same leaf word and their pairing over the
assignments of it is the pairing of the two nodes. -/
theorem sumCodes_node (k k' : Fin T.nodes) (i j : ℕ) :
    ∀ (outs : List (Fin S.types ⊕ Fin T.edges)) (Us Vs : List (SubtreeValue L S T.edges))
      (Ps : List (PairValue L S T.edges)) (pre pre' : List ℕ), Aligned T conj Us Vs Ps →
      nodeWord T outs Us = nodeWord T outs Vs ∧ pairWord T outs Ps = nodeWord T outs Us ∧
        sumCodes ((nodeWord T outs Us).map S.spin)
            (fun leaves => conj (nodeCoordinates T k' j pre' outs Vs leaves) *
              nodeCoordinates T k i pre outs Us leaves) =
          pairCoordinates T conj k k' i j pre pre' outs Ps
  | [], Us, Vs, Ps, pre, pre', _ => by
    refine ⟨rfl, rfl, ?_⟩
    simp only [nodeWord, List.map_nil, sumCodes, nodeCoordinates, pairCoordinates]
  | .inl a :: outs, Us, Vs, Ps, pre, pre', h => by
    obtain ⟨hw, hp, -⟩ := sumCodes_node k k' i j outs Us Vs Ps pre pre' h
    refine ⟨by simp only [nodeWord, hw], by simp only [pairWord, nodeWord, hp], ?_⟩
    simp only [nodeWord, List.map_cons, sumCodes, pairCoordinates]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [nodeCoordinates, List.headD_cons, List.tail_cons]
    exact (sumCodes_node k k' i j outs Us Vs Ps (pre ++ [c]) (pre' ++ [c]) h).2.2
  | .inr e :: outs, [], [], [], pre, pre', h => by
    obtain ⟨_, hp, _⟩ := sumCodes_node k k' i j outs [] [] [] pre pre' h
    refine ⟨rfl, by simp only [pairWord, nodeWord, hp], ?_⟩
    simp only [nodeWord, nodeCoordinates, pairCoordinates, map_zero, zero_mul]
    induction ((nodeWord T outs []).map S.spin) with
    | nil => rfl
    | cons d ds ih => simp [sumCodes, ih]
  | .inr e :: outs, U :: Us, V :: Vs, P :: Ps, pre, pre', ⟨hUV, hPU, hPw, hP, h⟩ => by
    obtain ⟨hw, hp, _⟩ := sumCodes_node k k' i j outs Us Vs Ps pre pre' h
    refine ⟨by simp only [nodeWord, hw, hUV], by simp only [pairWord, nodeWord, hp, hPw], ?_⟩
    simp only [nodeWord, List.map_append, sumCodes_append, pairCoordinates]
    -- split the leaves at the end of the child's leaf word
    have hsplit : ∀ lc : List ℕ, lc.length = (U.2.1.map S.spin).length → ∀ lr : List ℕ,
        conj (nodeCoordinates T k' j pre' (.inr e :: outs) (V :: Vs) (lc ++ lr)) *
            nodeCoordinates T k i pre (.inr e :: outs) (U :: Us) (lc ++ lr) =
          ∑ j₁ : Fin (T.edgeDim e), ∑ j₂ : Fin (T.edgeDim e),
            (conj (V.2.2 j₂ lc) * U.2.2 j₁ lc) *
              (conj (nodeCoordinates T k' j (pre' ++ [j₂.val]) outs Vs lr) *
                nodeCoordinates T k i (pre ++ [j₁.val]) outs Us lr) := by
      intro lc hlc lr
      have hlc' : lc.length = U.2.1.length := by simpa using hlc
      have hlcV : lc.length = V.2.1.length := by rw [hlc', hUV]
      simp only [nodeCoordinates]
      rw [List.take_left' hlcV, List.drop_left' hlcV, List.take_left' hlc', List.drop_left' hlc', map_sum,
        Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      rw [map_mul]
      ring
    rw [sumCodes_congr _ _ (fun lc => sumCodes ((nodeWord T outs Us).map S.spin) fun lr =>
        ∑ j₁ : Fin (T.edgeDim e), ∑ j₂ : Fin (T.edgeDim e),
          (conj (V.2.2 j₂ lc) * U.2.2 j₁ lc) *
            (conj (nodeCoordinates T k' j (pre' ++ [j₂.val]) outs Vs lr) *
              nodeCoordinates T k i (pre ++ [j₁.val]) outs Us lr))
      (fun lc hlc _ => sumCodes_congr _ _ _ fun lr _ _ => hsplit lc hlc lr)]
    simp only [sumCodes_sum]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [hP j₁ j₂]
    simp only [← sumCodes_mul, ← sumCodes_mul_right]
    rw [(sumCodes_node k k' i j outs Us Vs Ps (pre ++ [j₁.val]) (pre' ++ [j₂.val]) h).2.2]
  | .inr _ :: _, [], [], _ :: _, _, _, h => h.elim
  | .inr _ :: _, [], _ :: _, _, _, _, h => h.elim
  | .inr _ :: _, _ :: _, [], _, _, _, h => h.elim
  | .inr _ :: _, _ :: _, _ :: _, [], _, _, h => h.elim

variable (T conj)

mutual
/-- **Trees of the same shape**: corresponding nodes have the same input edge type and the same outputs. -/
def SameShape : PTree (Fin T.nodes) → PTree (Fin T.nodes) → Prop
  | .node k cs, .node k' cs' => T.input k = T.input k' ∧ T.outputs k = T.outputs k' ∧ SameShapeL cs cs'
/-- Lists of trees of the same shapes. -/
def SameShapeL : List (PTree (Fin T.nodes)) → List (PTree (Fin T.nodes)) → Prop
  | [], [] => True
  | c :: cs, c' :: cs' => SameShape c c' ∧ SameShapeL cs cs'
  | _, _ => False
end

mutual
/-- **The pairing data of two trees**, node by node. -/
def pairValue : PTree (Fin T.nodes) → PTree (Fin T.nodes) → PairValue L S T.edges
  | .node k cs, .node k' cs' => (T.input k, pairWord T (T.outputs k) (pairValueL cs cs'),
      fun i j => pairCoordinates T conj k k' i j [] [] (T.outputs k) (pairValueL cs cs'))
/-- The pairing data of two lists of trees. -/
def pairValueL : List (PTree (Fin T.nodes)) → List (PTree (Fin T.nodes)) → List (PairValue L S T.edges)
  | c :: cs, c' :: cs' => pairValue c c' :: pairValueL cs cs'
  | _, _ => []
end

mutual
/-- **The pairing data of two well-typed trees of the same shape**: the two trees have the same leaf word and input
edge type, and the pairing data are that edge type, that leaf word and the pairing matrix of the two values over the
assignments of the leaf word. -/
theorem pairValue_spec : ∀ (t t' : PTree (Fin T.nodes)), SameShape T t t' → PWT T t → PWT T t' →
    (pvalue T t).2.1 = (pvalue T t').2.1 ∧ (pvalue T t').1 = (pvalue T t).1 ∧
      (pairValue T conj t t').1 = (pvalue T t).1 ∧ (pairValue T conj t t').2.1 = (pvalue T t).2.1 ∧
      ∀ i j, (pairValue T conj t t').2.2 i j =
        sumCodes ((pvalue T t).2.1.map S.spin) fun l => conj ((pvalue T t').2.2 j l) * (pvalue T t).2.2 i l
  | .node k cs, .node k' cs', ⟨hin, hout, hcs⟩, ⟨_, _, h1⟩, ⟨_, _, h2⟩ => by
    have ha := pairValueL_spec cs cs' hcs h1 h2
    obtain ⟨hw, hp, -⟩ := sumCodes_node k k' 0 0 (T.outputs k) (pvalueL T cs) (pvalueL T cs')
      (pairValueL T conj cs cs') [] [] ha
    refine ⟨?_, hin.symm, rfl, hp, fun i j => ?_⟩
    · show nodeWord T (T.outputs k) (pvalueL T cs) = nodeWord T (T.outputs k') (pvalueL T cs')
      rw [← hout]
      exact hw
    · show pairCoordinates T conj k k' i j [] [] (T.outputs k) (pairValueL T conj cs cs') =
        sumCodes ((nodeWord T (T.outputs k) (pvalueL T cs)).map S.spin) fun l =>
          conj (nodeCoordinates T k' j [] (T.outputs k') (pvalueL T cs') l) *
            nodeCoordinates T k i [] (T.outputs k) (pvalueL T cs) l
      rw [← hout]
      exact (sumCodes_node k k' i j (T.outputs k) _ _ _ [] [] ha).2.2.symm
/-- The pairing data of two lists of well-typed trees of the same shapes are aligned with their values. -/
theorem pairValueL_spec : ∀ (cs cs' : List (PTree (Fin T.nodes))), SameShapeL T cs cs' → PWTL T cs → PWTL T cs' →
    Aligned T conj (pvalueL T cs) (pvalueL T cs') (pairValueL T conj cs cs')
  | [], [], _, _, _ => trivial
  | c :: cs, c' :: cs', ⟨hc, hcs⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩ => by
    obtain ⟨hw, -, he, hpw, hm⟩ := pairValue_spec c c' hc h1 h2
    exact ⟨hw, he, hpw, hm, pairValueL_spec cs cs' hcs h1' h2'⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
end

/-! ## The stack evaluation of a pair -/

/-- **One step of the stack evaluation of a pair**: a pair of nodes with the same input edge type and the same outputs
takes its children from the top of the stack, first child on top, and checks their input edge types. -/
def pairStep (stack : Option (List (PairValue L S T.edges))) (kk : Fin T.nodes × Fin T.nodes) :
    Option (List (PairValue L S T.edges)) :=
  stack.bind fun st =>
    if T.input kk.1 = T.input kk.2 ∧ T.outputs kk.1 = T.outputs kk.2 ∧
        (st.take (childCount T kk.1)).length = childCount T kk.1 ∧
        (st.take (childCount T kk.1)).map Prod.fst = (T.outputs kk.1).filterMap Sum.getRight? then
      some ((T.input kk.1, pairWord T (T.outputs kk.1) (st.take (childCount T kk.1)),
        fun i j => pairCoordinates T conj kk.1 kk.2 i j [] [] (T.outputs kk.1) (st.take (childCount T kk.1))) ::
          st.drop (childCount T kk.1))
    else none

mutual
/-- Folding the pairing step along two same-shaped trees pushes their pair value. -/
theorem fold_pair_preorder : ∀ (st : List (PairValue L S T.edges)) (t t' : PTree (Fin T.nodes)),
    SameShape T t t' → PWT T t → PWT T t' →
      ((PTree.preorder t).zip (PTree.preorder t')).reverse.foldl (pairStep T conj) (some st) =
        some (pairValue T conj t t' :: st) ∧ (PTree.preorder t).length = (PTree.preorder t').length
  | st, .node k cs, .node k' cs', ⟨hin, hout, hcs⟩, ⟨h1, h2, h3⟩, ⟨_, _, h3'⟩ => by
    obtain ⟨hf, hlen⟩ := fold_pair_preorderL st cs cs' hcs h3 h3'
    have ha := pairValueL_spec T conj cs cs' hcs h3 h3'
    refine ⟨?_, by simp [PTree.preorder, hlen]⟩
    rw [PTree.preorder, PTree.preorder, List.zip_cons_cons, List.reverse_cons, List.foldl_append, hf]
    have hlenP : (pairValueL T conj cs cs').length = childCount T k := by rw [ha.length]; exact h1
    have ht : (pairValueL T conj cs cs' ++ st).take (childCount T k) = pairValueL T conj cs cs' := by
      rw [← hlenP]
      exact List.take_left' rfl
    have hd : (pairValueL T conj cs cs' ++ st).drop (childCount T k) = st := by
      rw [← hlenP]
      exact List.drop_left' rfl
    have hfst : (pairValueL T conj cs cs').map Prod.fst = (T.outputs k).filterMap Sum.getRight? := by
      rw [ha.map_fst]; exact h2
    have hcond : T.input k = T.input k' ∧ T.outputs k = T.outputs k' ∧
        ((pairValueL T conj cs cs' ++ st).take (childCount T k)).length = childCount T k ∧
        ((pairValueL T conj cs cs' ++ st).take (childCount T k)).map Prod.fst =
          (T.outputs k).filterMap Sum.getRight? := ⟨hin, hout, by rw [ht, hlenP], by rw [ht, hfst]⟩
    simp only [List.foldl_cons, List.foldl_nil, pairStep, Option.bind_some]
    split_ifs
    rw [ht, hd]
    rfl
/-- Evaluating the zipped reversed preorders of two forests of the same shape pushes their pair
    values, and the preorders have equal length. -/
theorem fold_pair_preorderL : ∀ (st : List (PairValue L S T.edges)) (cs cs' : List (PTree (Fin T.nodes))),
    SameShapeL T cs cs' → PWTL T cs → PWTL T cs' →
      ((PTree.preorderL cs).zip (PTree.preorderL cs')).reverse.foldl (pairStep T conj) (some st) =
        some (pairValueL T conj cs cs' ++ st) ∧ (PTree.preorderL cs).length = (PTree.preorderL cs').length
  | _, [], [], _, _, _ => ⟨rfl, rfl⟩
  | st, c :: cs, c' :: cs', ⟨hc, hcs⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩ => by
    obtain ⟨hf2, hl2⟩ := fold_pair_preorderL st cs cs' hcs h1' h2'
    obtain ⟨hf1, hl1⟩ := fold_pair_preorder (pairValueL T conj cs cs' ++ st) c c' hc h1 h2
    refine ⟨?_, by simp [PTree.preorderL, hl1, hl2]⟩
    rw [PTree.preorderL, PTree.preorderL, List.zip_append hl1, List.reverse_append, List.foldl_append, hf2, hf1]
    rfl
  | _, [], _ :: _, h, _, _ => h.elim
  | _, _ :: _, [], h, _, _ => h.elim
end

end SymPlGH.Evaluation.Odd.Phase
