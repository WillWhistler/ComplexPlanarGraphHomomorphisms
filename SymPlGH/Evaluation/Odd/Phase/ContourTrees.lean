module

public import SymPlGH.Evaluation.Odd.Phase.TreePair
public import SymPlGH.Evaluation.Odd.Record.SumRangeMul
public import SymPlGH.Evaluation.Odd.Record.RawTreeParse

/-!
# Trees with a contour along their leaves

See Section 15.

A contour of a tree alphabet (`ContourData`) has contour types, one dimension of the contour indices, a default type,
and a map at every leaf, taking the leaf index of a plain tree and the contour index before the leaf to the leaf index
of a query and the contour index after it, between the contour types before and after the leaf. In the contour
alphabet (`ContourData.alphabet`) every edge carries, beside its index, the contour indices at the two ends of its
interval, and every node records the contour types before and after its front letter. Every node of a tree is replaced
by a node of the query, routing the contour through its outputs in order and applying the leaf map at its front letter
(`ContourData.qCoeff`), or by a node of the pinned tree, keeping the plain coefficients with every contour index at `0`
(`ContourData.pCoeff`); the two trees (`ContourData.contourTree`) have the same shape, and a node of either depends on
the positions only through the types around its front letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open SymPlGH SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- **A contour along the leaves of trees**: contour types, the dimension of the contour indices, a default type, and
the map at a leaf: `leaf a c c' x x' m m'` takes the leaf index `x'` of the plain tree and the contour index `m` before
the leaf, of type `c`, to the leaf index `x` of the query and the contour index `m'` after it, of type `c'`. -/
structure ContourData (L : ExactFieldPresentation) (S : SiteAlphabet) where
  types : ℕ
  dim : ℕ
  start : Fin types
  leaf : Fin S.types → Fin types → Fin types → ℕ → ℕ → ℕ → ℕ → L.K

namespace ContourData
/-! ### Codes of the contour indices -/

/-- The code of an index `j` of an edge of dimension `D` with the contour indices `m` (of dimension `d`) and `m'` at the
two ends of its interval. -/
def cJ (D d j m m' : ℕ) : ℕ := j + D * (m + d * m')

/-- The index of an edge of dimension `D` from a code. -/
def jOf (D J : ℕ) : ℕ := J % D

/-- The contour index at the left end from a code. -/
def mOf (D d J : ℕ) : ℕ := J / D % d

/-- The contour index at the right end from a code. -/
def nOf (D d J : ℕ) : ℕ := J / D / d

/-- The first component of an encoded triple is `j`. -/
theorem jOf_cJ {D d j m m' : ℕ} (hj : j < D) : jOf D (cJ D d j m m') = j := by
  simp [jOf, cJ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- The second component of an encoded triple is `m`. -/
theorem mOf_cJ {D d j m m' : ℕ} (hj : j < D) (hm : m < d) : mOf D d (cJ D d j m m') = m := by
  have hD : 0 < D := by omega
  simp only [mOf, cJ]
  rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hm]

/-- The third component of an encoded triple is `m'`. -/
theorem nOf_cJ {D d j m m' : ℕ} (hj : j < D) (hm : m < d) : nOf D d (cJ D d j m m') = m' := by
  have hD : 0 < D := by omega
  have hd : 0 < d := by omega
  simp only [nOf, cJ]
  rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_div_left _ _ hd,
    Nat.div_eq_of_lt hm, Nat.zero_add]

/-- **Sums over the codes of an edge with its contour indices** are triple sums. -/
theorem sum_range_cJ {M : Type} [AddCommMonoid M] (D d d' : ℕ) (g : ℕ → M) :
    ∑ J ∈ Finset.range (D * (d * d')), g J =
      ∑ j ∈ Finset.range D, ∑ m ∈ Finset.range d, ∑ m' ∈ Finset.range d', g (cJ D d j m m') := by
  rw [SymPlGH.Evaluation.Odd.Record.sum_range_mul_eq D g (d * d')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [SymPlGH.Evaluation.Odd.Record.sum_range_mul_eq d (fun m => g (j + D * m)) d']
  rfl

/-! ### The contraction of children along edge outputs -/

/-- **The contraction of children along edge outputs**: the sum over the indices of the children of the product of
their values with `F` of the indices. -/
def edgeContract (T : TreeAlphabet L S) : List (Fin T.edges) → List (SubtreeValue L S T.edges) →
    (List ℕ → L.K) → List ℕ → L.K
  | [], _, F, _ => F []
  | e :: es, child :: rest, F, leaves => ∑ j ∈ Finset.range (T.edgeDim e),
      child.2.2 j (leaves.take child.2.1.length) *
        edgeContract T es rest (fun Js => F (j :: Js)) (leaves.drop child.2.1.length)
  | _ :: _, [], _, _ => 0

/-- The coordinates of a node whose remaining outputs are edges are the contraction of its children. -/
theorem nodeCoordinates_edges (T : TreeAlphabet L S) (k : Fin T.nodes) (i : ℕ) :
    ∀ (pre : List ℕ) (es : List (Fin T.edges)) (children : List (SubtreeValue L S T.edges)) (leaves : List ℕ),
      nodeCoordinates T k i pre (es.map Sum.inr) children leaves =
        edgeContract T es children (fun Js => T.coeff k i (pre ++ Js)) leaves
  | pre, [], _, _ => by simp [nodeCoordinates, edgeContract]
  | pre, e :: es, [], leaves => by simp [nodeCoordinates, edgeContract]
  | pre, e :: es, child :: rest, leaves => by
    simp only [List.map_cons, nodeCoordinates, edgeContract]
    rw [Fin.sum_univ_eq_sum_range (fun j => child.2.2 j (leaves.take child.2.1.length) *
      nodeCoordinates T k i (pre ++ [j]) (es.map Sum.inr) rest (leaves.drop child.2.1.length))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nodeCoordinates_edges T k i (pre ++ [j]) es rest]
    simp only [List.append_assoc, List.singleton_append]

/-- The contraction is additive in the function of the indices. -/
theorem edgeContract_sum (T : TreeAlphabet L S) {ι : Type} (s : Finset ι) :
    ∀ (es : List (Fin T.edges)) (children : List (SubtreeValue L S T.edges)) (F : ι → List ℕ → L.K)
      (leaves : List ℕ), edgeContract T es children (fun Js => ∑ x ∈ s, F x Js) leaves =
        ∑ x ∈ s, edgeContract T es children (F x) leaves
  | [], _, F, _ => by simp [edgeContract]
  | e :: es, [], F, leaves => by simp [edgeContract]
  | e :: es, child :: rest, F, leaves => by
    simp only [edgeContract]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [edgeContract_sum T s es rest (fun x Js => F x (j :: Js)), Finset.mul_sum]

/-- The contraction is homogeneous in the function of the indices. -/
theorem edgeContract_mul (T : TreeAlphabet L S) (c : L.K) :
    ∀ (es : List (Fin T.edges)) (children : List (SubtreeValue L S T.edges)) (F : List ℕ → L.K)
      (leaves : List ℕ),
      edgeContract T es children (fun Js => c * F Js) leaves = c * edgeContract T es children F leaves
  | [], _, F, _ => by simp [edgeContract]
  | e :: es, [], F, leaves => by simp [edgeContract]
  | e :: es, child :: rest, F, leaves => by
    simp only [edgeContract]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [edgeContract_mul T c es rest (fun Js => F (j :: Js))]
    ring

/-- The contraction of the zero function vanishes. -/
theorem edgeContract_zero (T : TreeAlphabet L S) (es : List (Fin T.edges)) (children : List (SubtreeValue L S T.edges))
    (leaves : List ℕ) : edgeContract T es children (fun _ => 0) leaves = 0 := by
  have h := edgeContract_mul T 0 es children (fun _ => 0) leaves
  simp only [zero_mul] at h
  exact h

/-! ### The contour map along a word of leaves -/

variable (C : ContourData L S) in
/-- **The contour map along a word of leaves** from the position `p`: from the plain leaf indices `ys` and the contour
index `m` before the first leaf to the query leaf indices `xs` and the contour index `m'` after the last, through the
leaf maps in order. -/
def chainVal (τ : ℕ → Fin C.types) : ℕ → List (Fin S.types) → List ℕ → List ℕ → ℕ → ℕ → L.K
  | _, [], _, _, m, m' => if m = m' then 1 else 0
  | p, a :: w, xs, ys, m, m' => ∑ m₁ ∈ Finset.range C.dim,
      C.leaf a (τ p) (τ (p + 1)) (xs.headD 0) (ys.headD 0) m m₁ * chainVal τ (p + 1) w xs.tail ys.tail m₁ m'

/-- One step of the contour map at the head of the words of indices. -/
theorem chainVal_cons (C : ContourData L S) (τ : ℕ → Fin C.types) (p : ℕ) (a : Fin S.types)
    (w : List (Fin S.types)) (xs ys : List ℕ) (m m' : ℕ) :
    chainVal C τ p (a :: w) xs ys m m' = ∑ m₁ ∈ Finset.range C.dim,
      C.leaf a (τ p) (τ (p + 1)) (xs.headD 0) (ys.headD 0) m m₁ * chainVal C τ (p + 1) w xs.tail ys.tail m₁ m' := rfl

/-- **The contour map along a joined word** is the contour map along the first part followed by the one along the
second, summed over the contour index between them. -/
theorem chainVal_append (C : ContourData L S) (τ : ℕ → Fin C.types) (w' : List (Fin S.types)) :
    ∀ (w : List (Fin S.types)) (p : ℕ) (xs ys : List ℕ) (m m' : ℕ), m < C.dim →
    chainVal C τ p (w ++ w') xs ys m m' = ∑ m₁ ∈ Finset.range C.dim,
      chainVal C τ p w (xs.take w.length) (ys.take w.length) m m₁ *
        chainVal C τ (p + w.length) w' (xs.drop w.length) (ys.drop w.length) m₁ m'
  | [], p, xs, ys, m, m', hm => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero, List.drop_zero, chainVal]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_range.mpr hm) h)]
    simp
  | a :: w, p, xs, ys, m, m', hm => by
    have key : ∀ m₁, m₁ < C.dim → chainVal C τ (p + 1) (w ++ w') xs.tail ys.tail m₁ m' =
        ∑ m₂ ∈ Finset.range C.dim,
          chainVal C τ (p + 1) w (xs.tail.take w.length) (ys.tail.take w.length) m₁ m₂ *
            chainVal C τ (p + (w.length + 1)) w' (xs.tail.drop w.length) (ys.tail.drop w.length) m₂ m' := by
      intro m₁ hm₁
      rw [chainVal_append C τ w' w (p + 1) xs.tail ys.tail m₁ m' hm₁,
        show p + 1 + w.length = p + (w.length + 1) by omega]
    have hx1 : (xs.take (w.length + 1)).headD 0 = xs.headD 0 := by cases xs <;> simp
    have hx2 : (xs.take (w.length + 1)).tail = xs.tail.take w.length := by cases xs <;> simp
    have hx3 : xs.drop (w.length + 1) = xs.tail.drop w.length := by cases xs <;> simp
    have hy1 : (ys.take (w.length + 1)).headD 0 = ys.headD 0 := by cases ys <;> simp
    have hy2 : (ys.take (w.length + 1)).tail = ys.tail.take w.length := by cases ys <;> simp
    have hy3 : ys.drop (w.length + 1) = ys.tail.drop w.length := by cases ys <;> simp
    simp only [List.cons_append, List.length_cons, chainVal_cons, hx1, hx2, hx3, hy1, hy2, hy3, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
    rw [key m₁ (Finset.mem_range.mp hm₁), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    ring

variable (T : TreeAlphabet L S) (C : ContourData L S)

/-! ### The contour alphabet -/

/-- The flag of the query (`1`) and of the pinned tree (`0`). -/
def flagIdx (b : Bool) : Fin 2 := if b then 1 else 0

/-- **The node types of the contour alphabet**: the flag, a node of the alphabet and the contour types before and after
its front letter. -/
def nodeCode (b : Bool) (k : Fin T.nodes) (c c' : Fin C.types) : Fin (2 * (T.nodes * (C.types * C.types))) :=
  finProdFinEquiv (flagIdx b, finProdFinEquiv (k, finProdFinEquiv (c, c')))

/-- The flag of a node type of the contour alphabet. -/
def nodeFlag (K : Fin (2 * (T.nodes * (C.types * C.types)))) : Bool := decide ((finProdFinEquiv.symm K).1 = 1)

/-- The node of the alphabet of a node type of the contour alphabet. -/
def nodeK (K : Fin (2 * (T.nodes * (C.types * C.types)))) : Fin T.nodes :=
  (finProdFinEquiv.symm (finProdFinEquiv.symm K).2).1

/-- The contour type before the front letter of a node type of the contour alphabet. -/
def nodeC (K : Fin (2 * (T.nodes * (C.types * C.types)))) : Fin C.types :=
  (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm K).2).2).1

/-- The contour type after the front letter of a node type of the contour alphabet. -/
def nodeC' (K : Fin (2 * (T.nodes * (C.types * C.types)))) : Fin C.types :=
  (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm K).2).2).2

/-- The flag of an encoded node is `b`. -/
@[simp] theorem nodeFlag_nodeCode (b : Bool) (k : Fin T.nodes) (c c' : Fin C.types) :
    nodeFlag T C (nodeCode T C b k c c') = b := by
  cases b <;> simp [nodeFlag, nodeCode, flagIdx]

/-- The node of an encoded node is `k`. -/
@[simp] theorem nodeK_nodeCode (b : Bool) (k : Fin T.nodes) (c c' : Fin C.types) :
    nodeK T C (nodeCode T C b k c c') = k := by
  simp [nodeK, nodeCode]

/-- The first contour type of an encoded node is `c`. -/
@[simp] theorem nodeC_nodeCode (b : Bool) (k : Fin T.nodes) (c c' : Fin C.types) :
    nodeC T C (nodeCode T C b k c c') = c := by
  simp [nodeC, nodeCode]

/-- The second contour type of an encoded node is `c'`. -/
@[simp] theorem nodeC'_nodeCode (b : Bool) (k : Fin T.nodes) (c c' : Fin C.types) :
    nodeC' T C (nodeCode T C b k c c') = c' := by
  simp [nodeC', nodeCode]

/-- The dimensions of the child edges of a node, with the dimension of the contour indices. -/
def cDims : List (Fin S.types ⊕ Fin T.edges) → List (ℕ × ℕ)
  | [] => []
  | .inl _ :: outs => cDims outs
  | .inr e :: outs => (T.edgeDim e, C.dim) :: cDims outs

/-- **The links of the contour through the children**: each child starts where the one before it ended (at `m` for the
first), and the last ends at `m'`. -/
def cLink : ℕ → ℕ → List (ℕ × ℕ) → List ℕ → L.K
  | m, m', [], [] => if m = m' then 1 else 0
  | m, m', Dd :: ds, J :: Js => (if mOf Dd.1 Dd.2 J = m then 1 else 0) * cLink (nOf Dd.1 Dd.2 J) m' ds Js
  | _, _, _, _ => 0

/-- The contour indices of the children are all `0`. -/
def cZero : List (ℕ × ℕ) → List ℕ → L.K
  | [], [] => 1
  | Dd :: ds, J :: Js => (if mOf Dd.1 Dd.2 J = 0 ∧ nOf Dd.1 Dd.2 J = 0 then 1 else 0) * cZero ds Js
  | _, _ => 0

/-- The indices of the children from their codes. -/
def cZip (ds : List (ℕ × ℕ)) (Js : List ℕ) : List ℕ := List.zipWith (fun Dd J => jOf Dd.1 J) ds Js

/-- **The coefficient of a node of the query**: at a front letter, the leaf map from the plain leaf index to the given
one between the contour types `c` and `c'` and through the contour from `m`; then the contour through the children,
ending at `m'`. -/
def qCoeff (k : Fin T.nodes) (c c' : Fin C.types) (j m m' : ℕ) (pre : List ℕ) : L.K :=
  match T.outputs k, pre with
  | .inl a :: outs, x :: Js =>
      ∑ x' ∈ Finset.range (S.spin a), ∑ m₁ ∈ Finset.range C.dim,
        C.leaf a c c' x x' m m₁ * (cLink m₁ m' (cDims T C outs) Js * T.coeff k j (x' :: cZip (cDims T C outs) Js))
  | outs, Js => cLink m m' (cDims T C outs) Js * T.coeff k j (cZip (cDims T C outs) Js)

/-- **The coefficient of a node of the pinned tree**: the plain coefficient, every contour index `0`. -/
def pCoeff (k : Fin T.nodes) (j m m' : ℕ) (pre : List ℕ) : L.K :=
  (if m = 0 ∧ m' = 0 then 1 else 0) *
    match T.outputs k, pre with
    | .inl _ :: outs, x :: Js => cZero (cDims T C outs) Js * T.coeff k j (x :: cZip (cDims T C outs) Js)
    | outs, Js => cZero (cDims T C outs) Js * T.coeff k j (cZip (cDims T C outs) Js)

/-- The coefficient of a node type of the contour alphabet, on the code of its input index. -/
def nodeCoeff (b : Bool) (k : Fin T.nodes) (c c' : Fin C.types) (i : ℕ) (pre : List ℕ) : L.K :=
  if b then qCoeff T C k c c' (jOf (T.edgeDim (T.input k)) i) (mOf (T.edgeDim (T.input k)) C.dim i)
    (nOf (T.edgeDim (T.input k)) C.dim i) pre
  else pCoeff T C k (jOf (T.edgeDim (T.input k)) i) (mOf (T.edgeDim (T.input k)) C.dim i)
    (nOf (T.edgeDim (T.input k)) C.dim i) pre

/-- **The contour alphabet** of a tree alphabet. -/
abbrev alphabet : TreeAlphabet L S where
  edges := T.edges
  edgeDim e := T.edgeDim e * (C.dim * C.dim)
  root := T.root
  nodes := 2 * (T.nodes * (C.types * C.types))
  input K := T.input (nodeK T C K)
  outputs K := T.outputs (nodeK T C K)
  coeff K i pre := nodeCoeff T C (nodeFlag T C K) (nodeK T C K) (nodeC T C K) (nodeC' T C K) i pre

/-! ### The contour trees -/

/-- The number of leaves of a tree. -/
def leafCount (t : PTree (Fin T.nodes)) : ℕ := (pvalue T t).2.1.length

/-- The positions at which the intervals of the children of a node start. -/
def childOffsets : ℕ → List (Fin S.types ⊕ Fin T.edges) → List (PTree (Fin T.nodes)) → List ℕ
  | _, [], _ => []
  | p, .inl _ :: outs, cs => childOffsets (p + 1) outs cs
  | p, .inr _ :: outs, c :: cs => p :: childOffsets (p + leafCount T c) outs cs
  | _, .inr _ :: _, [] => []

/-- The contour types before and after the front letter of a node whose interval starts at the position `p`, the
default type at a node without letters. -/
def frontTypes (τ : ℕ → Fin C.types) (p : ℕ) (k : Fin T.nodes) : Fin C.types × Fin C.types :=
  match T.outputs k with
  | .inl _ :: _ => (τ p, τ (p + 1))
  | _ => (C.start, C.start)

/-- The node type of the contour alphabet of a node of a tree whose interval starts at the position `p`. -/
def nodeAt (b : Bool) (τ : ℕ → Fin C.types) (p : ℕ) (k : Fin T.nodes) : Fin (alphabet T C).nodes :=
  nodeCode T C b k (frontTypes T C τ p k).1 (frontTypes T C τ p k).2

mutual
/-- **The contour tree** of a tree whose interval starts at the position `p`: the query (`true`) or the pinned tree
(`false`), the contour types at the positions given by `τ`. -/
def contourTree (b : Bool) (τ : ℕ → Fin C.types) : ℕ → PTree (Fin T.nodes) → PTree (Fin (alphabet T C).nodes)
  | p, .node k cs => .node (nodeAt T C b τ p k) (contourTreeL b τ (childOffsets T p (T.outputs k) cs) cs)
/-- The contour trees of a list of trees at the given starting positions. -/
def contourTreeL (b : Bool) (τ : ℕ → Fin C.types) : List ℕ → List (PTree (Fin T.nodes)) →
    List (PTree (Fin (alphabet T C).nodes))
  | _, [] => []
  | ps, c :: cs => contourTree b τ (ps.headD 0) c :: contourTreeL b τ ps.tail cs
end

/-! ### The node data of the contour trees -/

/-- The flag of the node placed at `p` is `b`. -/
@[simp] theorem nodeFlag_nodeAt (b : Bool) (τ : ℕ → Fin C.types) (p : ℕ) (k : Fin T.nodes) :
    nodeFlag T C (nodeAt T C b τ p k) = b := by
  simp [nodeAt]

/-- The node placed at `p` is `k`. -/
@[simp] theorem nodeK_nodeAt (b : Bool) (τ : ℕ → Fin C.types) (p : ℕ) (k : Fin T.nodes) :
    nodeK T C (nodeAt T C b τ p k) = k := by
  simp [nodeAt]

/-- The first contour type of the node placed at `p` is the first front type there. -/
@[simp] theorem nodeC_nodeAt (b : Bool) (τ : ℕ → Fin C.types) (p : ℕ) (k : Fin T.nodes) :
    nodeC T C (nodeAt T C b τ p k) = (frontTypes T C τ p k).1 := by
  simp [nodeAt]

/-- The second contour type of the node placed at `p` is the second front type there. -/
@[simp] theorem nodeC'_nodeAt (b : Bool) (τ : ℕ → Fin C.types) (p : ℕ) (k : Fin T.nodes) :
    nodeC' T C (nodeAt T C b τ p k) = (frontTypes T C τ p k).2 := by
  simp [nodeAt]

/-- The coefficient of a placed node in the contour alphabet is the node coefficient at its front
    types. -/
theorem alphabet_coeff_nodeAt (b : Bool) (τ : ℕ → Fin C.types) (p : ℕ) (k : Fin T.nodes) (i : ℕ) (pre : List ℕ) :
    (alphabet T C).coeff (nodeAt T C b τ p k) i pre =
      nodeCoeff T C b k (frontTypes T C τ p k).1 (frontTypes T C τ p k).2 i pre := by
  simp [nodeAt]

/-! ### The shape of the contour trees -/

/-- **A node type with its letters in front**: its outputs are child edges, after at most one letter. -/
def FrontLetter (k : Fin T.nodes) : Prop :=
  (∃ es : List (Fin T.edges), T.outputs k = es.map Sum.inr) ∨
    ∃ (a : Fin S.types) (es : List (Fin T.edges)), T.outputs k = .inl a :: es.map Sum.inr

mutual
/-- Every node of the tree has its letters in front. -/
def AllFront : PTree (Fin T.nodes) → Prop
  | .node k cs => FrontLetter T k ∧ AllFrontL cs
/-- Every node of the trees has its letters in front. -/
def AllFrontL : List (PTree (Fin T.nodes)) → Prop
  | [] => True
  | c :: cs => AllFront c ∧ AllFrontL cs
end

/-- Adding a contour keeps the number of trees. -/
theorem length_contourTreeL (b : Bool) (τ : ℕ → Fin C.types) : ∀ (ps : List ℕ) (cs : List (PTree (Fin T.nodes))),
    (contourTreeL T C b τ ps cs).length = cs.length
  | _, [] => rfl
  | ps, _ :: cs => by simp [contourTreeL, length_contourTreeL b τ ps.tail cs]

mutual
/-- **The leaf word of a contour tree** is that of the tree. -/
theorem word_contourTree (b : Bool) (τ : ℕ → Fin C.types) : ∀ (p : ℕ) (t : PTree (Fin T.nodes)),
    (pvalue (alphabet T C) (contourTree T C b τ p t)).2.1 = (pvalue T t).2.1
  | p, .node k cs => by
    simp only [contourTree, pvalue, nodeK_nodeAt]
    exact nodeWord_contourTreeL b τ (childOffsets T p (T.outputs k) cs) (T.outputs k) cs
/-- The leaf words of the outputs of a node with contour trees as children. -/
theorem nodeWord_contourTreeL (b : Bool) (τ : ℕ → Fin C.types) : ∀ (ps : List ℕ)
    (outs : List (Fin S.types ⊕ Fin T.edges)) (cs : List (PTree (Fin T.nodes))),
    nodeWord (alphabet T C) outs (pvalueL (alphabet T C) (contourTreeL T C b τ ps cs)) =
      nodeWord T outs (pvalueL T cs)
  | _, [], _ => rfl
  | ps, .inl a :: outs, cs => by
    simp only [nodeWord]
    rw [nodeWord_contourTreeL b τ ps outs cs]
  | _, .inr _ :: outs, [] => nodeWord_contourTreeL b τ [] outs []
  | ps, .inr _ :: outs, c :: cs => by
    simp only [contourTreeL, pvalueL, nodeWord]
    rw [word_contourTree b τ (ps.headD 0) c, nodeWord_contourTreeL b τ ps.tail outs cs]
end

/-- The input edge of a contour tree is that of the tree. -/
theorem fst_contourTree (b : Bool) (τ : ℕ → Fin C.types) : ∀ (p : ℕ) (t : PTree (Fin T.nodes)),
    (pvalue (alphabet T C) (contourTree T C b τ p t)).1 = (pvalue T t).1
  | p, .node k cs => by
    simp only [contourTree, pvalue, nodeK_nodeAt]

/-- Adding a contour keeps the first components of the tree values. -/
theorem fst_contourTreeL (b : Bool) (τ : ℕ → Fin C.types) : ∀ (ps : List ℕ) (cs : List (PTree (Fin T.nodes))),
    (pvalueL (alphabet T C) (contourTreeL T C b τ ps cs)).map Prod.fst = (pvalueL T cs).map Prod.fst
  | _, [] => rfl
  | ps, c :: cs => by
    simp only [contourTreeL, pvalueL, List.map_cons]
    rw [fst_contourTree, fst_contourTreeL b τ ps.tail cs]

mutual
/-- **The contour trees of a well-typed tree are well typed.** -/
theorem pwt_contourTree (b : Bool) (τ : ℕ → Fin C.types) : ∀ (p : ℕ) (t : PTree (Fin T.nodes)),
    PWT T t → PWT (alphabet T C) (contourTree T C b τ p t)
  | p, .node k cs, ⟨h1, h2, h3⟩ => by
    refine ⟨?_, ?_, pwt_contourTreeL b τ _ cs h3⟩
    · rw [length_pvalueL, length_contourTreeL]
      rw [length_pvalueL] at h1
      simpa [childCount] using h1
    · rw [fst_contourTreeL]
      simpa using h2
/-- The contour trees of well-typed trees are well typed. -/
theorem pwt_contourTreeL (b : Bool) (τ : ℕ → Fin C.types) : ∀ (ps : List ℕ) (cs : List (PTree (Fin T.nodes))),
    PWTL T cs → PWTL (alphabet T C) (contourTreeL T C b τ ps cs)
  | _, [], _ => trivial
  | ps, c :: cs, ⟨h1, h2⟩ => ⟨pwt_contourTree b τ _ c h1, pwt_contourTreeL b τ ps.tail cs h2⟩
end

mutual
/-- **The pinned tree and the query have the same shape.** -/
theorem sameShape_contourTree (τ : ℕ → Fin C.types) : ∀ (p : ℕ) (t : PTree (Fin T.nodes)),
    SameShape (alphabet T C) (contourTree T C false τ p t) (contourTree T C true τ p t)
  | p, .node k cs => by
    refine ⟨?_, ?_, sameShapeL_contourTreeL τ _ cs⟩
    · show T.input (nodeK T C (nodeAt T C false τ p k)) = T.input (nodeK T C (nodeAt T C true τ p k))
      rw [nodeK_nodeAt, nodeK_nodeAt]
    · show T.outputs (nodeK T C (nodeAt T C false τ p k)) = T.outputs (nodeK T C (nodeAt T C true τ p k))
      rw [nodeK_nodeAt, nodeK_nodeAt]
/-- The pinned trees and the queries of a list of trees have the same shapes. -/
theorem sameShapeL_contourTreeL (τ : ℕ → Fin C.types) : ∀ (ps : List ℕ) (cs : List (PTree (Fin T.nodes))),
    SameShapeL (alphabet T C) (contourTreeL T C false τ ps cs) (contourTreeL T C true τ ps cs)
  | _, [] => trivial
  | ps, c :: cs => ⟨sameShape_contourTree τ _ c, sameShapeL_contourTreeL τ ps.tail cs⟩
end

/-! ### The coefficients at the two shapes of nodes -/

/-- For a node with only edge outputs, the coefficient `q` is the link of the contour indices times
    the node coefficient. -/
theorem qCoeff_edges {k : Fin T.nodes} {es : List (Fin T.edges)} (hes : T.outputs k = es.map Sum.inr)
    (c c' : Fin C.types) (j m m' : ℕ) (pre : List ℕ) :
    qCoeff T C k c c' j m m' pre = cLink m m' (cDims T C (es.map Sum.inr)) pre *
      T.coeff k j (cZip (cDims T C (es.map Sum.inr)) pre) := by
  unfold qCoeff
  rw [hes]
  cases es <;> rfl

/-- For a node with a front leaf, the coefficient `q` sums the leaf coefficient against the link
    and the node coefficient. -/
theorem qCoeff_front {k : Fin T.nodes} {a : Fin S.types} {es : List (Fin T.edges)}
    (hes : T.outputs k = .inl a :: es.map Sum.inr) (c c' : Fin C.types) (j m m' x : ℕ) (Js : List ℕ) :
    qCoeff T C k c c' j m m' (x :: Js) = ∑ x' ∈ Finset.range (S.spin a), ∑ m₁ ∈ Finset.range C.dim,
      C.leaf a c c' x x' m m₁ * (cLink m₁ m' (cDims T C (es.map Sum.inr)) Js *
        T.coeff k j (x' :: cZip (cDims T C (es.map Sum.inr)) Js)) := by
  unfold qCoeff
  rw [hes]

/-- For a node with only edge outputs, the coefficient `p` is the indicator of zero contour indices
    times the node coefficient. -/
theorem pCoeff_edges {k : Fin T.nodes} {es : List (Fin T.edges)} (hes : T.outputs k = es.map Sum.inr)
    (j m m' : ℕ) (pre : List ℕ) :
    pCoeff T C k j m m' pre = (if m = 0 ∧ m' = 0 then 1 else 0) *
      (cZero (cDims T C (es.map Sum.inr)) pre * T.coeff k j (cZip (cDims T C (es.map Sum.inr)) pre)) := by
  unfold pCoeff
  rw [hes]
  cases es <;> rfl

/-- For a node with a front leaf, the coefficient `p` is the indicator of zero contour indices
    times the node coefficient. -/
theorem pCoeff_front {k : Fin T.nodes} {a : Fin S.types} {es : List (Fin T.edges)}
    (hes : T.outputs k = .inl a :: es.map Sum.inr) (j m m' x : ℕ) (Js : List ℕ) :
    pCoeff T C k j m m' (x :: Js) = (if m = 0 ∧ m' = 0 then 1 else 0) *
      (cZero (cDims T C (es.map Sum.inr)) Js * T.coeff k j (x :: cZip (cDims T C (es.map Sum.inr)) Js)) := by
  unfold pCoeff
  rw [hes]

/-- The front types of a node with a front leaf at `p` are the types at `p` and `p + 1`. -/
theorem frontTypes_front {k : Fin T.nodes} {a : Fin S.types} {es : List (Fin T.edges)}
    (hes : T.outputs k = .inl a :: es.map Sum.inr) (τ : ℕ → Fin C.types) (p : ℕ) :
    frontTypes T C τ p k = (τ p, τ (p + 1)) := by
  unfold frontTypes
  rw [hes]

/-! ### The values of the pinned trees -/

/-- Collapsing two sums over contour indices at `0`. -/
theorem sum_sum_zero {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') (F : ℕ → ℕ → L.K)
    (hF : ∀ m ∈ Finset.range d, ∀ m' ∈ Finset.range d', ¬ (m = 0 ∧ m' = 0) → F m m' = 0) :
    ∑ m ∈ Finset.range d, ∑ m' ∈ Finset.range d', F m m' = F 0 0 := by
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · intro b hb hb0; exact hF 0 (Finset.mem_range.mpr hd) b hb (fun h => hb0 h.2)
  · intro h; exact absurd (Finset.mem_range.mpr hd') h
  · intro b hb hb0; exact Finset.sum_eq_zero fun m' hm' => hF b hb m' hm' (fun h => hb0 h.1)
  · intro h; exact absurd (Finset.mem_range.mpr hd) h

omit T C in
/-- The zero indicator of the contour indices `J :: Js` is one if `J` has components `m = 0` and
    `m' = 0` and zero otherwise, times the zero indicator of `Js`. -/
theorem cZero_cons (Dd : ℕ × ℕ) (ds : List (ℕ × ℕ)) (J : ℕ) (Js : List ℕ) :
    (cZero (L := L) (Dd :: ds) (J :: Js)) =
      (if mOf Dd.1 Dd.2 J = 0 ∧ nOf Dd.1 Dd.2 J = 0 then 1 else 0) * cZero ds Js := rfl

omit T C in
/-- The link from `m` to `m'` of the contour indices `J :: Js` is the indicator that the
    `m`-component of `J` is `m`, times the link from the `m'`-component of `J` to `m'` of `Js`. -/
theorem cLink_cons (m m' : ℕ) (Dd : ℕ × ℕ) (ds : List (ℕ × ℕ)) (J : ℕ) (Js : List ℕ) :
    (cLink (L := L) m m' (Dd :: ds) (J :: Js)) =
      (if mOf Dd.1 Dd.2 J = m then 1 else 0) * cLink (nOf Dd.1 Dd.2 J) m' ds Js := rfl

omit T C in
/-- The first components of the contour indices `J :: Js` are the `j`-component of `J` followed by
    the first components of `Js`. -/
theorem cZip_cons (Dd : ℕ × ℕ) (ds : List (ℕ × ℕ)) (J : ℕ) (Js : List ℕ) :
    cZip (Dd :: ds) (J :: Js) = jOf Dd.1 J :: cZip ds Js := rfl

omit C in
/-- Extracting the edges of a list of edge outputs recovers the list. -/
theorem filterMap_edges {T' : TreeAlphabet L S} : ∀ es : List (Fin T'.edges),
    (es.map Sum.inr : List (Fin S.types ⊕ Fin T'.edges)).filterMap Sum.getRight? = es
  | [] => rfl
  | _ :: es => by simp [filterMap_edges es]

mutual
/-- **The pinned tree carries the plain values with every contour index `0`.** -/
theorem pvalue_pinTree (τ : ℕ → Fin C.types) (hdim : 0 < C.dim) : ∀ (p : ℕ) (t : PTree (Fin T.nodes)),
    PWT T t → AllFront T t → ∀ (i m m' : ℕ) (xs : List ℕ), i < T.edgeDim (pvalue T t).1 → m < C.dim →
    (pvalue (alphabet T C) (contourTree T C false τ p t)).2.2 (cJ (T.edgeDim (pvalue T t).1) C.dim i m m')
      xs = if m = 0 ∧ m' = 0 then (pvalue T t).2.2 i xs else 0
  | p, .node k cs, ⟨h1, h2, h3⟩, ⟨hk, hcs⟩, i, m, m', xs, hi, hm => by
    simp only [pvalue] at hi
    simp only [contourTree, pvalue, nodeK_nodeAt]
    rcases hk with ⟨es, hes⟩ | ⟨a, es, hes⟩
    · rw [hes] at h2 ⊢
      rw [filterMap_edges] at h2
      rw [nodeCoordinates_edges, nodeCoordinates_edges]
      conv_lhs => enter [4, Js]; rw [alphabet_coeff_nodeAt]
      simp only [nodeCoeff, Bool.false_eq_true, ite_false, jOf_cJ hi, mOf_cJ hi hm, nOf_cJ hi hm,
        pCoeff_edges T C hes, List.nil_append]
      rw [edgeContract_mul]
      rw [pvalue_pinTreeL τ hdim p es cs h2 h3 hcs (fun Js => T.coeff k i Js) xs]
      split_ifs <;> simp
    · rw [hes] at h2 ⊢
      simp only [List.filterMap_cons, Sum.getRight?_inl] at h2
      rw [filterMap_edges] at h2
      simp only [nodeCoordinates, List.nil_append]
      rw [nodeCoordinates_edges, nodeCoordinates_edges]
      conv_lhs => enter [4, Js]; rw [alphabet_coeff_nodeAt]
      simp only [List.singleton_append, nodeCoeff, Bool.false_eq_true, ite_false, jOf_cJ hi, mOf_cJ hi hm,
        nOf_cJ hi hm, pCoeff_front T C hes]
      rw [edgeContract_mul]
      simp only [childOffsets]
      refine (congrArg (fun z => (if m = 0 ∧ m' = 0 then (1 : L.K) else 0) * z)
        (pvalue_pinTreeL τ hdim (p + 1) es cs h2 h3 hcs (fun Js => T.coeff k i (xs.headD 0 :: Js)) xs.tail)).trans ?_
      split_ifs <;> simp
/-- The pinned trees of the children at child edge outputs carry the plain values. -/
theorem pvalue_pinTreeL (τ : ℕ → Fin C.types) (hdim : 0 < C.dim) : ∀ (q : ℕ) (es : List (Fin T.edges))
    (cs : List (PTree (Fin T.nodes))), (pvalueL T cs).map Prod.fst = es → PWTL T cs → AllFrontL T cs →
    ∀ (G : List ℕ → L.K) (xs : List ℕ),
    edgeContract (alphabet T C) es
        (pvalueL (alphabet T C) (contourTreeL T C false τ (childOffsets T q (es.map Sum.inr) cs) cs))
        (fun Js => cZero (cDims T C (es.map Sum.inr)) Js * G (cZip (cDims T C (es.map Sum.inr)) Js)) xs =
      edgeContract T es (pvalueL T cs) G xs
  | _, [], [], _, _, _, G, xs => by simp [edgeContract, cDims, cZero, cZip]
  | _, _ :: _, [], h, _, _, _, _ => by simp [pvalueL] at h
  | _, [], _ :: _, h, _, _, _, _ => by simp [pvalueL] at h
  | q, e :: es, .node kc csc :: cs, h, ⟨hc, hcs⟩, ⟨hfc, hfcs⟩, G, xs => by
    simp only [pvalueL, List.map_cons, List.cons.injEq, pvalue] at h
    obtain ⟨he, hes⟩ := h
    subst he
    simp only [List.map_cons, childOffsets, contourTreeL, pvalueL, List.headD_cons, List.tail_cons, cDims,
      edgeContract]
    rw [word_contourTree T C false τ q _]
    rw [sum_range_cJ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < T.edgeDim (T.input kc) := Finset.mem_range.mp hj
    have hv : ∀ md mu, md < C.dim → (pvalue (alphabet T C) (contourTree T C false τ q (.node kc csc))).2.2
        (cJ (T.edgeDim (T.input kc)) C.dim j md mu) (xs.take (pvalue T (.node kc csc)).2.1.length) =
        if md = 0 ∧ mu = 0 then (pvalue T (.node kc csc)).2.2 j (xs.take (pvalue T (.node kc csc)).2.1.length)
        else 0 := fun md mu hmd =>
      pvalue_pinTree τ hdim q (.node kc csc) hc hfc j md mu _ hj' hmd
    rw [sum_sum_zero hdim hdim]
    · rw [hv 0 0 hdim]
      simp only [and_self, ite_true, cZero_cons, cZip_cons, jOf_cJ hj', mOf_cJ hj' hdim, nOf_cJ hj' hdim, one_mul]
      rw [pvalue_pinTreeL τ hdim (q + leafCount T (.node kc csc)) es cs hes hcs hfcs (fun Js => G (j :: Js))]
    · intro md hmd mu _ hne
      rw [hv md mu (Finset.mem_range.mp hmd), ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
end

/-- **Splitting the contour map at a child**: summing over the leaf indices of a joined word, the contour map along it
times the contraction of a first child with the rest is the sum over the child index and the contour index between the
two parts of the products of the sums over the two parts. -/
theorem sumCodes_chain_split (C : ContourData L S) (τ : ℕ → Fin C.types) (wc wr : List (Fin S.types)) (q : ℕ)
    (xs : List ℕ) (m m' : ℕ) (hm : m < C.dim) (Dj : ℕ) (cv E : ℕ → List ℕ → L.K) :
    sumCodes ((wc ++ wr).map S.spin) (fun ys => chainVal C τ q (wc ++ wr) xs ys m m' *
        ∑ j ∈ Finset.range Dj, cv j (ys.take wc.length) * E j (ys.drop wc.length)) =
      ∑ j ∈ Finset.range Dj, ∑ mu ∈ Finset.range C.dim,
        (sumCodes (wc.map S.spin) fun ys => chainVal C τ q wc (xs.take wc.length) ys m mu * cv j ys) *
          (sumCodes (wr.map S.spin) fun ys =>
            chainVal C τ (q + wc.length) wr (xs.drop wc.length) ys mu m' * E j ys) := by
  rw [List.map_append, sumCodes_append]
  have key : ∀ ys₁ : List ℕ, ys₁.length = (wc.map S.spin).length → ∀ ys₂ : List ℕ,
      chainVal C τ q (wc ++ wr) xs (ys₁ ++ ys₂) m m' *
          ∑ j ∈ Finset.range Dj, cv j ((ys₁ ++ ys₂).take wc.length) * E j ((ys₁ ++ ys₂).drop wc.length) =
        ∑ j ∈ Finset.range Dj, ∑ mu ∈ Finset.range C.dim,
          (chainVal C τ q wc (xs.take wc.length) ys₁ m mu * cv j ys₁) *
            (chainVal C τ (q + wc.length) wr (xs.drop wc.length) ys₂ mu m' * E j ys₂) := by
    intro ys₁ hl ys₂
    have hl' : ys₁.length = wc.length := by simpa using hl
    rw [chainVal_append C τ wr wc q xs (ys₁ ++ ys₂) m m' hm, List.take_left' hl', List.drop_left' hl',
      Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun mu _ => ?_
    ring
  rw [sumCodes_congr _ _ _ fun ys₁ hl _ => sumCodes_congr _ _ _ fun ys₂ _ _ => key ys₁ hl ys₂]
  simp only [sumCodes_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun mu _ => ?_
  rw [← sumCodes_mul_right]
  refine sumCodes_congr _ _ _ fun ys₁ _ _ => ?_
  rw [sumCodes_mul]

/-! ### The values of the queries -/

mutual
/-- **The query carries the contour map along its leaves applied to the plain values**: at the code of the plain index
`i` with the contour indices `m` and `m'` at the two ends, the value at the leaf indices `xs` is the sum over the plain
leaf indices `ys` of the contour map from `ys` to `xs`, from `m` to `m'`, times the plain value at `ys`. -/
theorem pvalue_queryTree (τ : ℕ → Fin C.types) (hdim : 0 < C.dim) : ∀ (p : ℕ) (t : PTree (Fin T.nodes)),
    PWT T t → AllFront T t → ∀ (i m m' : ℕ) (xs : List ℕ), i < T.edgeDim (pvalue T t).1 → m < C.dim →
    (pvalue (alphabet T C) (contourTree T C true τ p t)).2.2 (cJ (T.edgeDim (pvalue T t).1) C.dim i m m')
      xs = sumCodes ((pvalue T t).2.1.map S.spin) fun ys =>
        chainVal C τ p (pvalue T t).2.1 xs ys m m' * (pvalue T t).2.2 i ys
  | p, .node k cs, ⟨h1, h2, h3⟩, ⟨hk, hcs⟩, i, m, m', xs, hi, hm => by
    simp only [pvalue] at hi
    simp only [contourTree, pvalue, nodeK_nodeAt]
    rcases hk with ⟨es, hes⟩ | ⟨a, es, hes⟩
    · rw [hes] at h2 ⊢
      rw [filterMap_edges] at h2
      rw [nodeCoordinates_edges]
      conv_lhs => enter [4, Js]; rw [alphabet_coeff_nodeAt]
      simp only [nodeCoeff, ite_true, jOf_cJ hi, mOf_cJ hi hm, nOf_cJ hi hm, qCoeff_edges T C hes,
        List.nil_append]
      rw [pvalue_queryTreeL τ hdim p es cs h2 h3 hcs (fun Js => T.coeff k i Js) xs m m' hm]
      refine sumCodes_congr _ _ _ fun ys _ _ => ?_
      rw [nodeCoordinates_edges]
      simp only [List.nil_append]
    · rw [hes] at h2 ⊢
      simp only [List.filterMap_cons, Sum.getRight?_inl] at h2
      rw [filterMap_edges] at h2
      simp only [nodeCoordinates, List.nil_append]
      rw [nodeCoordinates_edges]
      conv_lhs => enter [4, Js]; rw [alphabet_coeff_nodeAt]
      simp only [List.singleton_append, nodeCoeff, ite_true, jOf_cJ hi, mOf_cJ hi hm, nOf_cJ hi hm,
        qCoeff_front T C hes, frontTypes_front T C hes]
      simp only [childOffsets]
      simp only [edgeContract_sum, edgeContract_mul]
      simp only [nodeWord, List.map_cons, sumCodes, chainVal_cons, List.headD_cons, List.tail_cons,
        nodeCoordinates_edges, List.singleton_append]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_congr rfl fun m₁ hm₁ => by
        rw [pvalue_queryTreeL τ hdim (p + 1) es cs h2 h3 hcs (fun Js => T.coeff k i (y :: Js)) xs.tail m₁ m'
          (Finset.mem_range.mp hm₁)]]
      simp only [Finset.sum_mul, mul_assoc]
      rw [sumCodes_sum]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [sumCodes_mul]
/-- The queries of the children at child edge outputs. -/
theorem pvalue_queryTreeL (τ : ℕ → Fin C.types) (hdim : 0 < C.dim) : ∀ (q : ℕ) (es : List (Fin T.edges))
    (cs : List (PTree (Fin T.nodes))), (pvalueL T cs).map Prod.fst = es → PWTL T cs → AllFrontL T cs →
    ∀ (G : List ℕ → L.K) (xs : List ℕ) (m m' : ℕ), m < C.dim →
    edgeContract (alphabet T C) es
        (pvalueL (alphabet T C) (contourTreeL T C true τ (childOffsets T q (es.map Sum.inr) cs) cs))
        (fun Js => cLink m m' (cDims T C (es.map Sum.inr)) Js * G (cZip (cDims T C (es.map Sum.inr)) Js)) xs =
      sumCodes ((nodeWord T (es.map Sum.inr) (pvalueL T cs)).map S.spin) fun ys =>
        chainVal C τ q (nodeWord T (es.map Sum.inr) (pvalueL T cs)) xs ys m m' * edgeContract T es (pvalueL T cs) G ys
  | _, [], [], _, _, _, G, xs, m, m', _ => by
    simp [edgeContract, cDims, cLink, cZip, nodeWord, sumCodes, chainVal]
  | _, _ :: _, [], h, _, _, _, _, _, _, _ => by simp [pvalueL] at h
  | _, [], _ :: _, h, _, _, _, _, _, _, _ => by simp [pvalueL] at h
  | q, e :: es, .node kc csc :: cs, h, ⟨hc, hcs⟩, ⟨hfc, hfcs⟩, G, xs, m, m', hm => by
    simp only [pvalueL, List.map_cons, List.cons.injEq, pvalue] at h
    obtain ⟨he, hes⟩ := h
    subst he
    simp only [List.map_cons, childOffsets, contourTreeL, pvalueL, List.headD_cons, List.tail_cons, cDims,
      edgeContract, nodeWord]
    rw [word_contourTree T C true τ q _]
    rw [sum_range_cJ]
    have hn : leafCount T (.node kc csc) = (pvalue T (.node kc csc)).2.1.length := rfl
    rw [hn]
    have hv : ∀ j md mu, j < T.edgeDim (T.input kc) → md < C.dim →
        (pvalue (alphabet T C) (contourTree T C true τ q (.node kc csc))).2.2
          (cJ (T.edgeDim (T.input kc)) C.dim j md mu) (xs.take (pvalue T (.node kc csc)).2.1.length) =
        sumCodes ((pvalue T (.node kc csc)).2.1.map S.spin) fun ys =>
          chainVal C τ q (pvalue T (.node kc csc)).2.1 (xs.take (pvalue T (.node kc csc)).2.1.length) ys md mu *
            (pvalue T (.node kc csc)).2.2 j ys :=
      fun j md mu hj hmd => pvalue_queryTree τ hdim q (.node kc csc) hc hfc j md mu _ hj hmd
    have hL : ∀ j ∈ Finset.range (T.edgeDim (T.input kc)),
        (∑ md ∈ Finset.range C.dim, ∑ mu ∈ Finset.range C.dim,
          (pvalue (alphabet T C) (contourTree T C true τ q (.node kc csc))).2.2
              (cJ (T.edgeDim (T.input kc)) C.dim j md mu) (xs.take (pvalue T (.node kc csc)).2.1.length) *
            edgeContract (alphabet T C) es
              (pvalueL (alphabet T C) (contourTreeL T C true τ
                (childOffsets T (q + (pvalue T (.node kc csc)).2.1.length) (es.map Sum.inr) cs) cs))
              (fun Js => cLink m m' ((T.edgeDim (T.input kc), C.dim) :: cDims T C (es.map Sum.inr))
                  (cJ (T.edgeDim (T.input kc)) C.dim j md mu :: Js) *
                G (cZip ((T.edgeDim (T.input kc), C.dim) :: cDims T C (es.map Sum.inr))
                  (cJ (T.edgeDim (T.input kc)) C.dim j md mu :: Js)))
              (xs.drop (pvalue T (.node kc csc)).2.1.length)) =
        ∑ mu ∈ Finset.range C.dim,
          (sumCodes ((pvalue T (.node kc csc)).2.1.map S.spin) fun ys =>
            chainVal C τ q (pvalue T (.node kc csc)).2.1 (xs.take (pvalue T (.node kc csc)).2.1.length) ys m mu *
              (pvalue T (.node kc csc)).2.2 j ys) *
          (sumCodes ((nodeWord T (es.map Sum.inr) (pvalueL T cs)).map S.spin) fun ys =>
            chainVal C τ (q + (pvalue T (.node kc csc)).2.1.length) (nodeWord T (es.map Sum.inr) (pvalueL T cs))
              (xs.drop (pvalue T (.node kc csc)).2.1.length) ys mu m' *
              edgeContract T es (pvalueL T cs) (fun Js => G (j :: Js)) ys) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [Finset.sum_eq_single m]
      · refine Finset.sum_congr rfl fun mu hmu => ?_
        rw [hv j m mu hj' hm]
        simp only [cLink_cons, cZip_cons, jOf_cJ hj', mOf_cJ hj' hm, nOf_cJ hj' hm, ite_true, one_mul]
        rw [pvalue_queryTreeL τ hdim (q + (pvalue T (.node kc csc)).2.1.length) es cs hes hcs hfcs
          (fun Js => G (j :: Js)) _ mu m' (Finset.mem_range.mp hmu)]
      · intro md hmd hne
        refine Finset.sum_eq_zero fun mu _ => ?_
        simp only [cLink_cons, cZip_cons, jOf_cJ hj', mOf_cJ hj' (Finset.mem_range.mp hmd),
          nOf_cJ hj' (Finset.mem_range.mp hmd), hne, ite_false, zero_mul, edgeContract_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr hm) h
    rw [Finset.sum_congr rfl hL]
    exact (sumCodes_chain_split C τ (pvalue T (.node kc csc)).2.1 (nodeWord T (es.map Sum.inr) (pvalueL T cs)) q xs
      m m' hm (T.edgeDim (T.input kc)) (pvalue T (.node kc csc)).2.2
      (fun j ys => edgeContract T es (pvalueL T cs) (fun Js => G (j :: Js)) ys)).symm
end

/-! ### The contour trees in preorder -/

/-- The number of the letters in front of the outputs of a node type: `1` at a front letter, `0` otherwise. -/
def frontCount (k : Fin T.nodes) : ℕ :=
  match T.outputs k with
  | .inl _ :: _ => 1
  | _ => 0

/-- **The node types of a contour tree in preorder** from those of the tree, the positions counted by the front
letters from `p`. -/
def relabel (b : Bool) (τ : ℕ → Fin C.types) : ℕ → List (Fin T.nodes) → List (Fin (alphabet T C).nodes)
  | _, [] => []
  | p, k :: ks => nodeAt T C b τ p k :: relabel b τ (p + frontCount T k) ks

/-- Relabelling a concatenation of node lists. -/
theorem relabel_append (b : Bool) (τ : ℕ → Fin C.types) : ∀ (p : ℕ) (l₁ l₂ : List (Fin T.nodes)),
    relabel T C b τ p (l₁ ++ l₂) = relabel T C b τ p l₁ ++ relabel T C b τ (p + (l₁.map (frontCount T)).sum) l₂
  | p, [], l₂ => by simp [relabel]
  | p, k :: l₁, l₂ => by
    simp only [List.cons_append, relabel, List.map_cons, List.sum_cons]
    rw [relabel_append b τ (p + frontCount T k) l₁ l₂, Nat.add_assoc]

omit C in
/-- A node with only edge outputs has no front leaf. -/
theorem frontCount_edges {k : Fin T.nodes} {es : List (Fin T.edges)} (hes : T.outputs k = es.map Sum.inr) :
    frontCount T k = 0 := by
  unfold frontCount
  rw [hes]
  cases es <;> rfl

omit C in
/-- A node with one front leaf and then edges has one front leaf. -/
theorem frontCount_front {k : Fin T.nodes} {a : Fin S.types} {es : List (Fin T.edges)}
    (hes : T.outputs k = .inl a :: es.map Sum.inr) : frontCount T k = 1 := by
  unfold frontCount
  rw [hes]

omit C in
mutual
/-- **The front letters of a well-typed tree in preorder are its leaves.** -/
theorem sum_frontCount_preorder : ∀ t : PTree (Fin T.nodes), PWT T t → AllFront T t →
    ((PTree.preorder t).map (frontCount T)).sum = leafCount T t
  | .node k cs, ⟨_, h2, h3⟩, ⟨hk, hcs⟩ => by
    simp only [PTree.preorder, List.map_cons, List.sum_cons, leafCount, pvalue]
    rcases hk with ⟨es, hes⟩ | ⟨a, es, hes⟩
    · rw [hes, filterMap_edges] at h2
      rw [frontCount_edges T hes, hes, sum_frontCount_preorderL es cs h2 h3 hcs, Nat.zero_add]
    · rw [hes] at h2
      simp only [List.filterMap_cons, Sum.getRight?_inl] at h2
      rw [filterMap_edges] at h2
      rw [frontCount_front T hes, hes, sum_frontCount_preorderL es cs h2 h3 hcs]
      simp only [nodeWord, List.length_cons]
      omega
/-- The front letters of well-typed trees at child edge outputs in preorder are their leaves. -/
theorem sum_frontCount_preorderL : ∀ (es : List (Fin T.edges)) (cs : List (PTree (Fin T.nodes))),
    (pvalueL T cs).map Prod.fst = es → PWTL T cs → AllFrontL T cs →
    ((PTree.preorderL cs).map (frontCount T)).sum = (nodeWord T (es.map Sum.inr) (pvalueL T cs)).length
  | [], [], _, _, _ => rfl
  | _ :: _, [], h, _, _ => by simp [pvalueL] at h
  | [], _ :: _, h, _, _ => by simp [pvalueL] at h
  | e :: es, c :: cs, h, ⟨hc, hcs⟩, ⟨hfc, hfcs⟩ => by
    simp only [pvalueL, List.map_cons, List.cons.injEq] at h
    simp only [PTree.preorderL, List.map_append, List.sum_append, pvalueL, List.map_cons, nodeWord,
      List.length_append]
    rw [sum_frontCount_preorder c hc hfc, sum_frontCount_preorderL es cs h.2 hcs hfcs]
    rfl
end

mutual
/-- **The preorder of a contour tree** is the relabelled preorder of the tree. -/
theorem preorder_contourTree (b : Bool) (τ : ℕ → Fin C.types) : ∀ (p : ℕ) (t : PTree (Fin T.nodes)), PWT T t →
    AllFront T t → PTree.preorder (contourTree T C b τ p t) = relabel T C b τ p (PTree.preorder t)
  | p, .node k cs, ⟨_, h2, h3⟩, ⟨hk, hcs⟩ => by
    simp only [contourTree, PTree.preorder, relabel]
    congr 1
    rcases hk with ⟨es, hes⟩ | ⟨a, es, hes⟩
    · rw [hes, filterMap_edges] at h2
      rw [frontCount_edges T hes, Nat.add_zero, hes]
      exact preorderL_contourTreeL b τ p es cs h2 h3 hcs
    · rw [hes] at h2
      simp only [List.filterMap_cons, Sum.getRight?_inl] at h2
      rw [filterMap_edges] at h2
      rw [frontCount_front T hes, hes]
      simp only [childOffsets]
      exact preorderL_contourTreeL b τ (p + 1) es cs h2 h3 hcs
/-- The preorder of the contour trees of the children at child edge outputs. -/
theorem preorderL_contourTreeL (b : Bool) (τ : ℕ → Fin C.types) : ∀ (q : ℕ) (es : List (Fin T.edges))
    (cs : List (PTree (Fin T.nodes))), (pvalueL T cs).map Prod.fst = es → PWTL T cs → AllFrontL T cs →
    PTree.preorderL (contourTreeL T C b τ (childOffsets T q (es.map Sum.inr) cs) cs) =
      relabel T C b τ q (PTree.preorderL cs)
  | _, [], [], _, _, _ => rfl
  | _, _ :: _, [], h, _, _ => by simp [pvalueL] at h
  | _, [], _ :: _, h, _, _ => by simp [pvalueL] at h
  | q, e :: es, c :: cs, h, ⟨hc, hcs⟩, ⟨hfc, hfcs⟩ => by
    simp only [pvalueL, List.map_cons, List.cons.injEq] at h
    simp only [List.map_cons, childOffsets, contourTreeL, PTree.preorderL, List.headD_cons, List.tail_cons]
    rw [relabel_append, preorder_contourTree b τ q c hc hfc, sum_frontCount_preorder T c hc hfc,
      preorderL_contourTreeL b τ (q + leafCount T c) es cs h.2 hcs hfcs]
end

/-! ### The relabelling by chunks -/

/-- The node type of the contour alphabet of a node with the contour types of a chunk, the default types at an empty
chunk. -/
def chunkNode (b : Bool) (k : Fin T.nodes) (ch : List (Fin C.types × Fin C.types)) : Fin (alphabet T C).nodes :=
  nodeCode T C b k (ch.headD (C.start, C.start)).1 (ch.headD (C.start, C.start)).2

/-- **The relabelling by chunks**: the node types with the contour types around their front letters, cut from a list
of pairs by the front counts. -/
def relabelChunks (b : Bool) (ks : List (Fin T.nodes)) (prs : List (Fin C.types × Fin C.types)) :
    List (Fin (alphabet T C).nodes) :=
  (ks.zip ((ks.map (frontCount T)).splitLengths prs)).map fun kc => chunkNode T C b kc.1 kc.2

omit T in
/-- The pairs of the contour types around the positions `p, …, p + n - 1`. -/
def typePairs (τ : ℕ → Fin C.types) (p n : ℕ) : List (Fin C.types × Fin C.types) :=
  (List.range n).map fun i => (τ (p + i), τ (p + i + 1))

omit T in
/-- Dropping `f` type pairs starts the list `f` positions later. -/
theorem typePairs_drop (τ : ℕ → Fin C.types) (p n f : ℕ) :
    (typePairs C τ p n).drop f = typePairs C τ (p + f) (n - f) := by
  refine List.ext_getElem (by simp [typePairs]) fun i h1 h2 => ?_
  simp only [typePairs, List.getElem_drop, List.getElem_map, List.getElem_range, Nat.add_assoc]

/-- The chunk node built from the first type pairs is the node placed at `p`. -/
theorem chunkNode_take (b : Bool) (τ : ℕ → Fin C.types) (k : Fin T.nodes) (p n : ℕ) (hn : frontCount T k ≤ n) :
    chunkNode T C b k ((typePairs C τ p n).take (frontCount T k)) = nodeAt T C b τ p k := by
  unfold chunkNode nodeAt frontTypes
  unfold frontCount at hn ⊢
  rcases h : T.outputs k with _ | ⟨_ | _, outs⟩ <;> simp only [h] at hn ⊢
  · rfl
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [typePairs, List.range_succ_eq_map]
  · rfl

/-- Relabelling `k :: ks` by the type pairs `prs` gives the chunk node of `k` built from the first
    `frontCount T k` pairs, followed by the relabelling of `ks` by the remaining pairs. -/
theorem relabelChunks_cons (b : Bool) (k : Fin T.nodes) (ks : List (Fin T.nodes))
    (prs : List (Fin C.types × Fin C.types)) :
    relabelChunks T C b (k :: ks) prs =
      chunkNode T C b k (prs.take (frontCount T k)) :: relabelChunks T C b ks (prs.drop (frontCount T k)) := by
  simp [relabelChunks]

/-- **The relabelling by chunks of the pairs of the contour types** is the relabelling. -/
theorem relabelChunks_typePairs (b : Bool) (τ : ℕ → Fin C.types) : ∀ (ks : List (Fin T.nodes)) (p n : ℕ),
    (ks.map (frontCount T)).sum ≤ n → relabelChunks T C b ks (typePairs C τ p n) = relabel T C b τ p ks
  | [], _, _, _ => rfl
  | k :: ks, p, n, h => by
    simp only [List.map_cons, List.sum_cons] at h
    rw [relabelChunks_cons, relabel, chunkNode_take T C b τ k p n (by omega), typePairs_drop C τ p n _,
      relabelChunks_typePairs b τ ks (p + frontCount T k) (n - frontCount T k) (by omega)]

omit T in
/-- The pairs of consecutive entries of a list of contour types are the pairs of the types it gives. -/
theorem zip_dropLast_tail (ts : List (Fin C.types)) :
    ts.dropLast.zip ts.tail = typePairs C (fun p => ts.getD p C.start) 0 (ts.length - 1) := by
  refine List.ext_getElem (by simp [typePairs]) fun i h1 h2 => ?_
  have hi : i + 1 < ts.length := by simp [typePairs] at h2; omega
  simp only [List.getElem_zip, List.getElem_dropLast, List.getElem_tail, typePairs, List.getElem_map,
    List.getElem_range, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi), Option.getD_some]

end ContourData

end SymPlGH.Evaluation.Odd.Phase
