module

public import SymPlGH.Decision.Even.Open.PhysMoves

/-!
# Root trees with named legs

Theorem 42.1 (with Section 14: at every core vertex
sits a coordinate COPY tree of its strand, the root tree). In the open state every physical component is read
through named variables:

* the **old legs** (the ports of the old wires) are named by natural numbers; an assignment `ℓ : ℕ → ℕ` gives every
  leg an index of its letter;
* the **colours** of the corner leaves (the incidences of a root tree with its hosts) and of the marks are named by
  natural numbers; an assignment `κ : ℕ → ℕ` gives every such name a colour.

A root tree (`CTree`) is a tree of one strand built from COPY vertices, strips through old words (with the names of
the legs on the two sides of the strand), decoders (with the names of their input legs) and leaves (corner leaves
and marks, each reading the colour of its name). Its tensor `CTree.val` reads the assignments directly, so a leaf
can be replaced by a subtree (`CTree.substAt`) without moving any leg (`CTree.val_substAt`): the colour of the leaf
becomes a summed colour.

* `sumVars`: the sum over the assignments of a list of names, each with its range.
* `CTree.legs`, `CTree.leaves`, `CTree.items`: the names of the legs, of the leaves, and both in contour order;
  `CTree.word`: the contour word.
* `CTree.rerootIn`, `CTree.val_rerootIn`, `CTree.items_rerootIn`: the tree seen from one of its leaves keeps its
  tensor, and its contour is the old contour rotated to that leaf (Lemma 14.7: inverses move a strip in the other
  direction, and a strip on the path is read from its other side).
* `CTree.mapLegs`: the legs renamed, the tensor read through the renaming.
* `CTree.toStrand`, `CTree.val_toStrand`: a tree whose leaves all read one colour is a strand tree of the end
  terms (`StrandTree`), read on its legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Sums over named variables -/

/-- **The sum over the assignments of a list of names**, the name `n` ranging over `range n` values, starting from
the assignment `base` (`Function.update` at each name). -/
def sumVars (range : ℕ → ℕ) : List ℕ → ((ℕ → ℕ) → ℂ) → (ℕ → ℕ) → ℂ
  | [], F, base => F base
  | n :: ns, F, base => ∑ a : Fin (range n), sumVars range ns F (Function.update base n a.val)

/-- The sum over variable values is additive in the summand. -/
theorem sumVars_add (range : ℕ → ℕ) :
    ∀ (ns : List ℕ) (F G : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      sumVars range ns (fun ℓ => F ℓ + G ℓ) base = sumVars range ns F base + sumVars range ns G base
  | [], F, G, base => rfl
  | n :: ns, F, G, base => by
      simp only [sumVars, sumVars_add range ns, Finset.sum_add_distrib]

/-- A constant factor moves out of the sum over variable values. -/
theorem sumVars_mul_left (range : ℕ → ℕ) (c : ℂ) :
    ∀ (ns : List ℕ) (F : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      sumVars range ns (fun ℓ => c * F ℓ) base = c * sumVars range ns F base
  | [], F, base => rfl
  | n :: ns, F, base => by
      simp only [sumVars, sumVars_mul_left range c ns, Finset.mul_sum]

/-- The sum over variable values agrees for pointwise equal summands. -/
theorem sumVars_congr (range : ℕ → ℕ) :
    ∀ (ns : List ℕ) (F G : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      (∀ ℓ, F ℓ = G ℓ) → sumVars range ns F base = sumVars range ns G base
  | [], F, G, base, h => h base
  | n :: ns, F, G, base, h => by
      simp only [sumVars]
      exact Finset.sum_congr rfl fun a _ => sumVars_congr range ns F G _ h

/-- The sum over the values of `ns ++ ms` is the iterated sum over `ns` and then `ms`. -/
theorem sumVars_append (range : ℕ → ℕ) :
    ∀ (ns ms : List ℕ) (F : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      sumVars range (ns ++ ms) F base = sumVars range ns (fun ℓ => sumVars range ms F ℓ) base
  | [], ms, F, base => rfl
  | n :: ns, ms, F, base => by
      simp only [List.cons_append, sumVars]
      exact Finset.sum_congr rfl fun a _ => sumVars_append range ns ms F _

/-! ### Root trees -/

mutual
/-- **A root tree of one strand with named legs and leaves**: a COPY vertex with its children in cyclic order after
the root leg, a strip through an old word on the root leg (with the names of the legs on its two sides: `a` on the
side met first in the contour, `b` on the other), a decoder (with the names of its input legs), or a leaf (a corner
leaf or a mark) reading the colour of its name. -/
inductive CTree
  | copy (cs : CForest)
  | strip (W : Word) (a b : List ℕ) (c : CTree)
  | decoder (d : ℕ) (a : List ℕ)
  | leaf (k : ℕ)

/-- The children of a COPY vertex, in cyclic order after its root leg. -/
inductive CForest
  | nil
  | cons (t : CTree) (rest : CForest)
end

variable (K : StrandKit)

mutual
/-- The contour word of a tree: the letters of its legs in contour order from the root leg. -/
def CTree.word : CTree → Word
  | .copy cs => cs.word
  | .strip W _ _ c => WordNode.dualWord W ++ (c.word ++ W)
  | .decoder d _ => K.decWord d
  | .leaf _ => []

/-- The contour word of a forest. -/
def CForest.word : CForest → Word
  | .nil => []
  | .cons t rest => t.word ++ rest.word
end

mutual
/-- The names of the legs of a tree in contour order. -/
def CTree.legs : CTree → List ℕ
  | .copy cs => cs.legs
  | .strip _ a b c => a ++ (c.legs ++ b)
  | .decoder _ a => a
  | .leaf _ => []

/-- The names of the legs of a forest in contour order. -/
def CForest.legs : CForest → List ℕ
  | .nil => []
  | .cons t rest => t.legs ++ rest.legs
end

mutual
/-- The names of the leaves of a tree in contour order. -/
def CTree.leaves : CTree → List ℕ
  | .copy cs => cs.leaves
  | .strip _ _ _ c => c.leaves
  | .decoder _ _ => []
  | .leaf k => [k]

/-- The names of the leaves of a forest in contour order. -/
def CForest.leaves : CForest → List ℕ
  | .nil => []
  | .cons t rest => t.leaves ++ rest.leaves
end

mutual
/-- **The tensor of a root tree** at the colour `p` of its root leg, the colours `κ` of the names of its leaves and the
indices `ℓ` of the names of its legs. A strip reads the legs `a` of its first side reversed (the dual word) and the
legs `b` of its second side, as the strip of `StrandTree.val`. -/
def CTree.val : CTree → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  | .copy cs, p, κ, ℓ => cs.val p κ ℓ
  | .strip W a b c, p, κ, ℓ =>
      ∑ i : Fin K.q, wordBlock K.q K.pass W p i.val (a.map ℓ).reverse (b.map ℓ) * c.val i.val κ ℓ
  | .decoder d a, p, _, ℓ => K.decEntry d p (a.map ℓ)
  | .leaf k, p, κ, _ => if p = κ k then 1 else 0

/-- The product of the tensors of the children at one colour. -/
def CForest.val : CForest → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  | .nil, _, _, _ => 1
  | .cons t rest, p, κ, ℓ => t.val p κ ℓ * rest.val p κ ℓ
end

/-! ### Substitution at a leaf -/

mutual
/-- **Replace the leaf `k` by the tree `s`** (`t.substAt k s`). -/
def CTree.substAt : CTree → ℕ → CTree → CTree
  | .copy cs, k, s => .copy (cs.substAt k s)
  | .strip W a b c, k, s => .strip W a b (c.substAt k s)
  | .decoder d a, _, _ => .decoder d a
  | .leaf j, k, s => if j = k then s else .leaf j

/-- Replace the leaf `k` by the tree `s` in a forest. -/
def CForest.substAt : CForest → ℕ → CTree → CForest
  | .nil, _, _ => .nil
  | .cons t rest, k, s => .cons (t.substAt k s) (rest.substAt k s)
end

variable {K}

mutual
/-- A tree does not read the colour of the name `k` when `k` is not a leaf of it. -/
theorem CTree.val_update_of_not_mem (k c : ℕ) : ∀ (t : CTree), k ∉ t.leaves → ∀ (p : ℕ) (κ ℓ : ℕ → ℕ),
    t.val K p (Function.update κ k c) ℓ = t.val K p κ ℓ
  | .copy cs, hk, p, κ, ℓ => by
      have hk' : k ∉ cs.leaves := by simpa only [CTree.leaves] using hk
      simp only [CTree.val]
      exact CForest.val_update_of_not_mem k c cs hk' p κ ℓ
  | .strip W a b t, hk, p, κ, ℓ => by
      have hk' : k ∉ t.leaves := by simpa only [CTree.leaves] using hk
      simp only [CTree.val]
      exact Finset.sum_congr rfl fun i _ => by rw [CTree.val_update_of_not_mem k c t hk' i.val κ ℓ]
  | .decoder d a, _, p, κ, ℓ => by simp only [CTree.val]
  | .leaf j, hk, p, κ, ℓ => by
      have hj : j ≠ k := fun e => hk (by simp [CTree.leaves, e])
      simp only [CTree.val, Function.update_of_ne hj]

/-- A forest does not read the colour of the name `k` when `k` is not a leaf of it. -/
theorem CForest.val_update_of_not_mem (k c : ℕ) : ∀ (cs : CForest), k ∉ cs.leaves → ∀ (p : ℕ) (κ ℓ : ℕ → ℕ),
    cs.val K p (Function.update κ k c) ℓ = cs.val K p κ ℓ
  | .nil, _, p, κ, ℓ => by simp only [CForest.val]
  | .cons t rest, hk, p, κ, ℓ => by
      have hk' : k ∉ t.leaves ∧ k ∉ rest.leaves := by
        simpa only [CForest.leaves, List.mem_append, not_or] using hk
      simp only [CForest.val]
      rw [CTree.val_update_of_not_mem k c t hk'.1 p κ ℓ, CForest.val_update_of_not_mem k c rest hk'.2 p κ ℓ]
end

mutual
/-- Substituting at a name that is not a leaf changes nothing. -/
theorem CTree.substAt_of_not_mem (k : ℕ) (s : CTree) : ∀ (t : CTree), k ∉ t.leaves → t.substAt k s = t
  | .copy cs, hk => by
      have hk' : k ∉ cs.leaves := by simpa only [CTree.leaves] using hk
      simp only [CTree.substAt, CForest.substAt_of_not_mem k s cs hk']
  | .strip W a b t, hk => by
      have hk' : k ∉ t.leaves := by simpa only [CTree.leaves] using hk
      simp only [CTree.substAt, CTree.substAt_of_not_mem k s t hk']
  | .decoder d a, _ => by simp only [CTree.substAt]
  | .leaf j, hk => by
      have hj : j ≠ k := fun e => hk (by simp [CTree.leaves, e])
      simp only [CTree.substAt, hj, ↓reduceIte]

/-- Substituting at a name that is not a leaf of a forest changes nothing. -/
theorem CForest.substAt_of_not_mem (k : ℕ) (s : CTree) : ∀ (cs : CForest), k ∉ cs.leaves → cs.substAt k s = cs
  | .nil, _ => by simp only [CForest.substAt]
  | .cons t rest, hk => by
      have hk' : k ∉ t.leaves ∧ k ∉ rest.leaves := by
        simpa only [CForest.leaves, List.mem_append, not_or] using hk
      simp only [CForest.substAt, CTree.substAt_of_not_mem k s t hk'.1, CForest.substAt_of_not_mem k s rest hk'.2]
end

mutual
/-- **Substitution at a leaf** (the colour of the leaf becomes a summed colour): when the leaf `k` occurs once and
`s` does not read `k`, the tree with `s` in place of the leaf `k` has the tensor `Σ_c t(κ[k ↦ c]) s(c)`. -/
theorem CTree.val_substAt (k : ℕ) (s : CTree) (hs : k ∉ s.leaves) : ∀ (t : CTree), k ∈ t.leaves →
    t.leaves.Nodup → ∀ (p : ℕ), p < K.q → ∀ (κ ℓ : ℕ → ℕ),
      (t.substAt k s).val K p κ ℓ = ∑ c : Fin K.q, t.val K p (Function.update κ k c.val) ℓ * s.val K c.val κ ℓ
  | .copy cs, hk, hn, p, hp, κ, ℓ => by
      have hk' : k ∈ cs.leaves := by simpa only [CTree.leaves] using hk
      have hn' : cs.leaves.Nodup := by simpa only [CTree.leaves] using hn
      simp only [CTree.substAt, CTree.val]
      exact CForest.val_substAt k s hs cs hk' hn' p hp κ ℓ
  | .strip W a b t, hk, hn, p, hp, κ, ℓ => by
      have hk' : k ∈ t.leaves := by simpa only [CTree.leaves] using hk
      have hn' : t.leaves.Nodup := by simpa only [CTree.leaves] using hn
      simp only [CTree.substAt, CTree.val]
      simp only [CTree.val_substAt k s hs t hk' hn' _ (Fin.isLt _), Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
  | .decoder d a, hk, _, p, _, κ, ℓ => by simp [CTree.leaves] at hk
  | .leaf j, hk, _, p, hp, κ, ℓ => by
      have hj : j = k := by simp only [CTree.leaves, List.mem_singleton] at hk; exact hk.symm
      subst hj
      simp only [CTree.substAt, ↓reduceIte, CTree.val, Function.update_self]
      rw [Finset.sum_eq_single ⟨p, hp⟩ (fun c _ hc => by
        have : ¬ p = c.val := fun e => hc (Fin.ext e.symm)
        simp [this]) (by simp)]
      simp

/-- **Substitution at a leaf of a forest.** -/
theorem CForest.val_substAt (k : ℕ) (s : CTree) (hs : k ∉ s.leaves) : ∀ (cs : CForest), k ∈ cs.leaves →
    cs.leaves.Nodup → ∀ (p : ℕ), p < K.q → ∀ (κ ℓ : ℕ → ℕ),
      (cs.substAt k s).val K p κ ℓ = ∑ c : Fin K.q, cs.val K p (Function.update κ k c.val) ℓ * s.val K c.val κ ℓ
  | .nil, hk, _, _, _, _, _ => by simp [CForest.leaves] at hk
  | .cons t rest, hk, hn, p, hp, κ, ℓ => by
      have hn' : t.leaves.Nodup ∧ rest.leaves.Nodup ∧ ∀ x ∈ t.leaves, x ∉ rest.leaves := by
        simp only [CForest.leaves, List.nodup_append] at hn
        exact ⟨hn.1, hn.2.1, fun x hx hr => hn.2.2 x hx x hr rfl⟩
      simp only [CForest.leaves, List.mem_append] at hk
      simp only [CForest.substAt, CForest.val]
      rcases hk with ht | hr
      · have hnr : k ∉ rest.leaves := hn'.2.2 k ht
        rw [CForest.substAt_of_not_mem k s rest hnr, CTree.val_substAt k s hs t ht hn'.1 p hp κ ℓ, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by
          rw [CForest.val_update_of_not_mem k c.val rest hnr]; ring
      · have hnt : k ∉ t.leaves := fun ht => hn'.2.2 k ht hr
        rw [CTree.substAt_of_not_mem k s t hnt, CForest.val_substAt k s hs rest hr hn'.2.1 p hp κ ℓ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by
          rw [CTree.val_update_of_not_mem k c.val t hnt]; ring
end

/-! ### Well-formed trees -/

variable (K) in
mutual
/-- **A well-formed tree**: the legs of every strip and decoder are as many as the letters of its word, and every
strip word is a word of the listed letters (so that its passage has the mates). -/
def CTree.WF (letters : List ℕ) : CTree → Prop
  | .copy cs => cs.WF letters
  | .strip W a b c => a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧ c.WF letters
  | .decoder d a => a.length = (K.decWord d).length
  | .leaf _ => True

/-- A well-formed forest. -/
def CForest.WF (letters : List ℕ) : CForest → Prop
  | .nil => True
  | .cons t rest => t.WF letters ∧ rest.WF letters
end

/-! ### Re-rooting at a leaf -/

/-- The trees of a forest, in order. -/
def CForest.toList : CForest → List CTree
  | .nil => []
  | .cons t rest => t :: rest.toList

/-- The forest of a list of trees. -/
def CForest.ofList : List CTree → CForest
  | [] => .nil
  | t :: ts => .cons t (CForest.ofList ts)

mutual
/-- **Re-root at the leaf `k`, attaching `H` at the old root leg** (`t.rerootIn k H`): the tree seen from the leaf `k`.
At a COPY vertex the children after the child holding `k` come first, then the old root side, then the children
before it; a strip on the path is read from its other side (the dual word, with its two sides exchanged). -/
def CTree.rerootIn : CTree → ℕ → CTree → CTree
  | .copy cs, k, H => cs.rerootIn k H []
  | .strip W a b c, k, H => c.rerootIn k (.strip (WordNode.dualWord W) b a H)
  | .decoder _ _, _, H => H
  | .leaf _, _, H => H

/-- Re-rooting at a COPY vertex with the children `cs`, the children `pre` before them already passed. -/
def CForest.rerootIn : CForest → ℕ → CTree → List CTree → CTree
  | .nil, _, H, _ => H
  | .cons t rest, k, H, pre =>
      if k ∈ t.leaves then t.rerootIn k (.copy (CForest.ofList (rest.toList ++ H :: pre.reverse)))
      else rest.rerootIn k H (t :: pre)
end

/-- The value of the forest of a list of trees is the product of their values. -/
theorem CForest.val_ofList (p : ℕ) (κ ℓ : ℕ → ℕ) :
    ∀ ts : List CTree, (CForest.ofList ts).val K p κ ℓ = (ts.map fun t => t.val K p κ ℓ).prod
  | [] => rfl
  | t :: ts => by simp only [CForest.ofList, CForest.val, CForest.val_ofList p κ ℓ ts, List.map_cons, List.prod_cons]

/-- The value of a forest is the product of the values of its trees. -/
theorem CForest.val_eq_prod (p : ℕ) (κ ℓ : ℕ → ℕ) :
    ∀ cs : CForest, cs.val K p κ ℓ = (cs.toList.map fun t => t.val K p κ ℓ).prod
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.val, CForest.toList, List.map_cons, List.prod_cons, CForest.val_eq_prod p κ ℓ rest]

/-- The leaves of a forest are the leaves of its trees. -/
theorem CForest.leaves_eq_flatMap : ∀ cs : CForest, cs.leaves = cs.toList.flatMap CTree.leaves
  | .nil => rfl
  | .cons t rest => by simp only [CForest.leaves, CForest.toList, List.flatMap_cons, CForest.leaves_eq_flatMap rest]

/-- The leaves of the forest of a list of trees are the concatenation of their leaves. -/
theorem CForest.leaves_ofList : ∀ ts : List CTree, (CForest.ofList ts).leaves = ts.flatMap CTree.leaves
  | [] => rfl
  | t :: ts => by simp only [CForest.ofList, CForest.leaves, List.flatMap_cons, CForest.leaves_ofList ts]

/-- Reversing a list does not change the product of its images. -/
theorem prod_reverse_map {α : Type} (f : α → ℂ) (l : List α) : (l.reverse.map f).prod = (l.map f).prod := by
  rw [List.map_reverse, List.prod_reverse]

variable {letters : List ℕ}
  (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, K.pass (x.1, !x.2) j i a b = K.pass x i j b a)

include mate in
mutual
/-- **Re-rooting keeps the tensor**: the tree seen from the leaf `k` at the colour `c` of `k` is the old tree with the
colour `c` at `k`, contracted at its old root colour with the attached tree `H`. -/
theorem CTree.val_rerootIn (k : ℕ) (H : CTree) (hH : k ∉ H.leaves) : ∀ (t : CTree), t.WF K letters →
    k ∈ t.leaves → t.leaves.Nodup → ∀ (c : ℕ), c < K.q → ∀ (κ ℓ : ℕ → ℕ),
      (t.rerootIn k H).val K c κ ℓ =
        ∑ p : Fin K.q, t.val K p.val (Function.update κ k c) ℓ * H.val K p.val κ ℓ
  | .copy cs, hw, hk, hn, c, hc, κ, ℓ => by
      have hw' : cs.WF K letters := by simpa only [CTree.WF] using hw
      have hk' : k ∈ cs.leaves := by simpa only [CTree.leaves] using hk
      have hn' : cs.leaves.Nodup := by simpa only [CTree.leaves] using hn
      simp only [CTree.rerootIn, CTree.val]
      rw [CForest.val_rerootIn k H hH cs [] hw' hk' (by simpa using hn') (by simp) c hc κ ℓ]
      exact Finset.sum_congr rfl fun p _ => by simp
  | .strip W a b t, hw, hk, hn, c, hc, κ, ℓ => by
      obtain ⟨ha, hb, hW, hw'⟩ : a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧
          t.WF K letters := by simpa only [CTree.WF] using hw
      have hk' : k ∈ t.leaves := by simpa only [CTree.leaves] using hk
      have hn' : t.leaves.Nodup := by simpa only [CTree.leaves] using hn
      have hH' : k ∉ (CTree.strip (WordNode.dualWord W) b a H).leaves := by simpa only [CTree.leaves] using hH
      simp only [CTree.rerootIn]
      rw [CTree.val_rerootIn k _ hH' t hw' hk' hn' c hc κ ℓ]
      simp only [CTree.val]
      have dual : ∀ p i : Fin K.q, wordBlock K.q K.pass (WordNode.dualWord W) p.val i.val (b.map ℓ).reverse (a.map ℓ) =
          wordBlock K.q K.pass W i.val p.val (a.map ℓ).reverse (b.map ℓ) := by
        intro p i
        have e := wordBlock_dualWord K.q K.pass W (fun x hx => mate x (hW x hx)) p.val i.val (b.map ℓ)
          (a.map ℓ).reverse p.isLt i.isLt (by simp [hb]) (by simp [ha])
        rwa [List.reverse_reverse] at e
      simp only [dual, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
  | .decoder d a, _, hk, _, c, _, κ, ℓ => by simp [CTree.leaves] at hk
  | .leaf j, _, hk, _, c, hc, κ, ℓ => by
      have hj : j = k := by simp only [CTree.leaves, List.mem_singleton] at hk; exact hk.symm
      subst hj
      simp only [CTree.rerootIn, CTree.val, Function.update_self]
      rw [Finset.sum_eq_single ⟨c, hc⟩ (fun p _ hp => by
        have : ¬ p.val = c := fun e => hp (Fin.ext e)
        simp [this]) (by simp)]
      simp

/-- **Re-rooting at a COPY vertex keeps the tensor**, the children `pre` before the forest already passed. -/
theorem CForest.val_rerootIn (k : ℕ) (H : CTree) (hH : k ∉ H.leaves) : ∀ (cs : CForest) (pre : List CTree),
    cs.WF K letters → k ∈ cs.leaves → (cs.leaves ++ pre.flatMap CTree.leaves).Nodup →
    (∀ u ∈ pre, k ∉ u.leaves) → ∀ (c : ℕ), c < K.q → ∀ (κ ℓ : ℕ → ℕ),
      (cs.rerootIn k H pre).val K c κ ℓ =
        ∑ p : Fin K.q, (cs.val K p.val (Function.update κ k c) ℓ * (pre.map fun u => u.val K p.val κ ℓ).prod) *
          H.val K p.val κ ℓ
  | .nil, _, _, hk, _, _, _, _, _, _ => by simp [CForest.leaves] at hk
  | .cons t rest, pre, hw, hk, hn, hpre, c, hc, κ, ℓ => by
      obtain ⟨hwt, hwr⟩ : t.WF K letters ∧ rest.WF K letters := by simpa only [CForest.WF] using hw
      have hn₁ : t.leaves.Nodup := by
        simp only [CForest.leaves, List.append_assoc] at hn
        exact (List.nodup_append.mp hn).1
      have hdis : ∀ x ∈ t.leaves, x ∉ rest.leaves ++ pre.flatMap CTree.leaves := by
        simp only [CForest.leaves, List.append_assoc] at hn
        intro x hx hr
        exact (List.nodup_append.mp hn).2.2 x hx x hr rfl
      simp only [CForest.rerootIn]
      by_cases ht : k ∈ t.leaves
      · simp only [ht, ↓reduceIte]
        have hkr : k ∉ rest.leaves := fun hr => hdis k ht (List.mem_append_left _ hr)
        have hH'' : k ∉ (CTree.copy (CForest.ofList (rest.toList ++ H :: pre.reverse))).leaves := by
          simp only [CTree.leaves, CForest.leaves_ofList, List.mem_flatMap, not_exists, not_and]
          intro u hu hku
          simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
          rcases hu with hu | rfl | hu
          · exact hkr (by rw [CForest.leaves_eq_flatMap]; exact List.mem_flatMap.mpr ⟨u, hu, hku⟩)
          · exact hH hku
          · exact hpre u hu hku
        rw [CTree.val_rerootIn k _ hH'' t hwt ht hn₁ c hc κ ℓ]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [CTree.val, CForest.val_ofList, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
          prod_reverse_map, CForest.val]
        rw [CForest.val_update_of_not_mem k c rest hkr, CForest.val_eq_prod]
        ring
      · simp only [ht, ↓reduceIte]
        have hk' : k ∈ rest.leaves := by
          simp only [CForest.leaves, List.mem_append] at hk
          exact hk.resolve_left ht
        have hn' : (rest.leaves ++ (t :: pre).flatMap CTree.leaves).Nodup := by
          simp only [CForest.leaves] at hn
          simp only [List.flatMap_cons]
          have hp : (t.leaves ++ rest.leaves ++ pre.flatMap CTree.leaves).Perm
              (rest.leaves ++ (t.leaves ++ pre.flatMap CTree.leaves)) := by
            rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
          exact hp.nodup_iff.mp hn
        have hpre' : ∀ u ∈ t :: pre, k ∉ u.leaves := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ht
          · exact hpre u hu
        rw [CForest.val_rerootIn k H hH rest (t :: pre) hwr hk' hn' hpre' c hc κ ℓ]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [CForest.val, List.map_cons, List.prod_cons, CTree.val_update_of_not_mem k c t ht]
        ring
end

/-! ### The contour of a tree: legs and leaves in order -/

/-- An item of a contour: a leg (`Sum.inl`, its name) or a leaf (`Sum.inr`, its name). -/
abbrev Item := ℕ ⊕ ℕ

mutual
/-- **The contour of a tree**: its legs and leaves in contour order from the root leg. -/
def CTree.items : CTree → List Item
  | .copy cs => cs.items
  | .strip _ a b c => a.map Sum.inl ++ (c.items ++ b.map Sum.inl)
  | .decoder _ a => a.map Sum.inl
  | .leaf k => [Sum.inr k]

/-- The contour of a forest. -/
def CForest.items : CForest → List Item
  | .nil => []
  | .cons t rest => t.items ++ rest.items
end

/-- The legs of a list of legs are the list. -/
theorem filterMap_getLeft_map_inl (a : List ℕ) : (a.map (Sum.inl : ℕ → Item)).filterMap Sum.getLeft? = a := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [ih]

/-- A list of legs has no leaves. -/
theorem filterMap_getRight_map_inl (a : List ℕ) : (a.map (Sum.inl : ℕ → Item)).filterMap Sum.getRight? = [] := by
  simp

mutual
/-- The legs of a tree are the legs of its contour. -/
theorem CTree.legs_eq_items : ∀ t : CTree, t.legs = t.items.filterMap Sum.getLeft?
  | .copy cs => by simp only [CTree.legs, CTree.items, CForest.legs_eq_items cs]
  | .strip _ a b c => by
      simp only [CTree.legs, CTree.items, List.filterMap_append, filterMap_getLeft_map_inl, CTree.legs_eq_items c]
  | .decoder _ a => by simp only [CTree.legs, CTree.items, filterMap_getLeft_map_inl]
  | .leaf k => by simp [CTree.legs, CTree.items]

/-- The legs of a forest are the leg items. -/
theorem CForest.legs_eq_items : ∀ cs : CForest, cs.legs = cs.items.filterMap Sum.getLeft?
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.legs, CForest.items, List.filterMap_append, CTree.legs_eq_items t,
        CForest.legs_eq_items rest]
end

mutual
/-- The leaves of a tree are the leaves of its contour. -/
theorem CTree.leaves_eq_items : ∀ t : CTree, t.leaves = t.items.filterMap Sum.getRight?
  | .copy cs => by simp only [CTree.leaves, CTree.items, CForest.leaves_eq_items cs]
  | .strip _ a b c => by
      simp only [CTree.leaves, CTree.items, List.filterMap_append, filterMap_getRight_map_inl,
        CTree.leaves_eq_items c, List.nil_append, List.append_nil]
  | .decoder _ a => by simp only [CTree.leaves, CTree.items, filterMap_getRight_map_inl]
  | .leaf k => by simp [CTree.leaves, CTree.items]

/-- The leaves of a forest are the leaf items. -/
theorem CForest.leaves_eq_items : ∀ cs : CForest, cs.leaves = cs.items.filterMap Sum.getRight?
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.leaves, CForest.items, List.filterMap_append, CTree.leaves_eq_items t,
        CForest.leaves_eq_items rest]
end

/-- The items of the forest of a list of trees are the concatenation of their items. -/
theorem CForest.items_ofList : ∀ ts : List CTree, (CForest.ofList ts).items = ts.flatMap CTree.items
  | [] => rfl
  | t :: ts => by simp only [CForest.ofList, CForest.items, List.flatMap_cons, CForest.items_ofList ts]

/-- The items of a forest are the concatenation of the items of its trees. -/
theorem CForest.items_eq_flatMap : ∀ cs : CForest, cs.items = cs.toList.flatMap CTree.items
  | .nil => rfl
  | .cons t rest => by simp only [CForest.items, CForest.toList, List.flatMap_cons, CForest.items_eq_flatMap rest]

/-- The `flatMap` over the reverse of `t :: pre` is that over the reverse of `pre` followed by `f
    t`. -/
theorem flatMap_reverse_cons {α β : Type} (f : α → List β) (t : α) (pre : List α) :
    (t :: pre).reverse.flatMap f = pre.reverse.flatMap f ++ f t := by
  simp [List.flatMap_append]

mutual
/-- **The contour of a re-rooted tree is the rotated contour**: if the leaf `k` splits the contour of `t` into `P`
and `Q`, the tree seen from `k` reads `Q`, then the attached tree `H`, then `P`. -/
theorem CTree.items_rerootIn (k : ℕ) (H : CTree) : ∀ t : CTree, k ∈ t.leaves →
    ∃ P Q, t.items = P ++ Sum.inr k :: Q ∧ (t.rerootIn k H).items = Q ++ H.items ++ P
  | .copy cs, hk => by
      have hk' : k ∈ cs.leaves := by simpa only [CTree.leaves] using hk
      obtain ⟨P, Q, e₁, e₂⟩ := CForest.items_rerootIn k H cs [] hk'
      refine ⟨P, Q, ?_, ?_⟩
      · simpa only [CTree.items, List.reverse_nil, List.flatMap_nil, List.nil_append] using e₁
      · simpa only [CTree.rerootIn, List.reverse_nil, List.flatMap_nil, List.append_nil] using e₂
  | .strip W a b c, hk => by
      have hk' : k ∈ c.leaves := by simpa only [CTree.leaves] using hk
      obtain ⟨P, Q, e₁, e₂⟩ := CTree.items_rerootIn k (.strip (WordNode.dualWord W) b a H) c hk'
      refine ⟨a.map Sum.inl ++ P, Q ++ b.map Sum.inl, ?_, ?_⟩
      · simp only [CTree.items, e₁, List.append_assoc, List.cons_append]
      · simp only [CTree.rerootIn, e₂, CTree.items, List.append_assoc]
  | .decoder _ _, hk => by simp [CTree.leaves] at hk
  | .leaf j, hk => by
      have hj : j = k := by simp only [CTree.leaves, List.mem_singleton] at hk; exact hk.symm
      subst hj
      exact ⟨[], [], by simp [CTree.items], by simp [CTree.rerootIn]⟩

/-- The contour of a forest re-rooted at the leaf `k`, the children `pre` before it already passed. -/
theorem CForest.items_rerootIn (k : ℕ) (H : CTree) : ∀ (cs : CForest) (pre : List CTree), k ∈ cs.leaves →
    ∃ P Q, pre.reverse.flatMap CTree.items ++ cs.items = P ++ Sum.inr k :: Q ∧
      (cs.rerootIn k H pre).items = Q ++ H.items ++ P
  | .nil, _, hk => by simp [CForest.leaves] at hk
  | .cons t rest, pre, hk => by
      simp only [CForest.rerootIn]
      by_cases ht : k ∈ t.leaves
      · simp only [ht, ↓reduceIte]
        obtain ⟨P, Q, e₁, e₂⟩ := CTree.items_rerootIn k
          (.copy (CForest.ofList (rest.toList ++ H :: pre.reverse))) t ht
        refine ⟨pre.reverse.flatMap CTree.items ++ P, Q ++ rest.items, ?_, ?_⟩
        · simp only [CForest.items, e₁, List.append_assoc, List.cons_append]
        · simp only [e₂, CTree.items, CForest.items_ofList, List.flatMap_append, List.flatMap_cons,
            ← CForest.items_eq_flatMap, List.append_assoc]
      · simp only [ht, ↓reduceIte]
        have hk' : k ∈ rest.leaves := by
          simp only [CForest.leaves, List.mem_append] at hk
          exact hk.resolve_left ht
        obtain ⟨P, Q, e₁, e₂⟩ := CForest.items_rerootIn k H rest (t :: pre) hk'
        refine ⟨P, Q, ?_, e₂⟩
        rw [← e₁, flatMap_reverse_cons]
        simp only [CForest.items, List.append_assoc]
end

/-! ### Renaming the legs -/

mutual
/-- **Rename the legs** of a tree by `f`. -/
def CTree.mapLegs (f : ℕ → ℕ) : CTree → CTree
  | .copy cs => .copy (cs.mapLegs f)
  | .strip W a b c => .strip W (a.map f) (b.map f) (c.mapLegs f)
  | .decoder d a => .decoder d (a.map f)
  | .leaf k => .leaf k

/-- Rename the legs of a forest by `f`. -/
def CForest.mapLegs (f : ℕ → ℕ) : CForest → CForest
  | .nil => .nil
  | .cons t rest => .cons (t.mapLegs f) (rest.mapLegs f)
end

mutual
/-- A renamed tree reads the indices through the renaming. -/
theorem CTree.val_mapLegs (f : ℕ → ℕ) : ∀ (t : CTree) (p : ℕ) (κ ℓ : ℕ → ℕ),
    (t.mapLegs f).val K p κ ℓ = t.val K p κ (ℓ ∘ f)
  | .copy cs, p, κ, ℓ => by simp only [CTree.mapLegs, CTree.val, CForest.val_mapLegs f cs p κ ℓ]
  | .strip W a b c, p, κ, ℓ => by
      simp only [CTree.mapLegs, CTree.val, List.map_map, CTree.val_mapLegs f c]
  | .decoder d a, p, κ, ℓ => by simp only [CTree.mapLegs, CTree.val, List.map_map]
  | .leaf k, p, κ, ℓ => by simp only [CTree.mapLegs, CTree.val]

/-- Renaming the legs of a forest by `f` is precomposing the leg colouring with `f`. -/
theorem CForest.val_mapLegs (f : ℕ → ℕ) : ∀ (cs : CForest) (p : ℕ) (κ ℓ : ℕ → ℕ),
    (cs.mapLegs f).val K p κ ℓ = cs.val K p κ (ℓ ∘ f)
  | .nil, p, κ, ℓ => rfl
  | .cons t rest, p, κ, ℓ => by
      simp only [CForest.mapLegs, CForest.val, CTree.val_mapLegs f t, CForest.val_mapLegs f rest]
end

mutual
/-- Renaming the legs of a tree renames the legs among its items. -/
theorem CTree.items_mapLegs (f : ℕ → ℕ) : ∀ t : CTree, (t.mapLegs f).items = t.items.map (Sum.map f id)
  | .copy cs => by simp only [CTree.mapLegs, CTree.items, CForest.items_mapLegs f cs]
  | .strip W a b c => by
      simp only [CTree.mapLegs, CTree.items, List.map_append, List.map_map, CTree.items_mapLegs f c]
      rfl
  | .decoder d a => by simp only [CTree.mapLegs, CTree.items, List.map_map]; rfl
  | .leaf k => by simp [CTree.mapLegs, CTree.items]

/-- Renaming the legs of a forest renames the legs among its items. -/
theorem CForest.items_mapLegs (f : ℕ → ℕ) : ∀ cs : CForest, (cs.mapLegs f).items = cs.items.map (Sum.map f id)
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.mapLegs, CForest.items, List.map_append, CTree.items_mapLegs f t,
        CForest.items_mapLegs f rest]
end

mutual
/-- Renaming legs keeps the leaves of a tree. -/
theorem CTree.leaves_mapLegs (f : ℕ → ℕ) : ∀ t : CTree, (t.mapLegs f).leaves = t.leaves
  | .copy cs => by simp only [CTree.mapLegs, CTree.leaves, CForest.leaves_mapLegs f cs]
  | .strip W a b c => by simp only [CTree.mapLegs, CTree.leaves, CTree.leaves_mapLegs f c]
  | .decoder d a => rfl
  | .leaf k => rfl

/-- Renaming legs keeps the leaves of a forest. -/
theorem CForest.leaves_mapLegs (f : ℕ → ℕ) : ∀ cs : CForest, (cs.mapLegs f).leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.mapLegs, CForest.leaves, CTree.leaves_mapLegs f t, CForest.leaves_mapLegs f rest]
end

mutual
/-- Renaming legs keeps the word of a tree. -/
theorem CTree.word_mapLegs (f : ℕ → ℕ) : ∀ t : CTree, (t.mapLegs f).word K = t.word K
  | .copy cs => by simp only [CTree.mapLegs, CTree.word, CForest.word_mapLegs f cs]
  | .strip W a b c => by simp only [CTree.mapLegs, CTree.word, CTree.word_mapLegs f c]
  | .decoder d a => rfl
  | .leaf k => rfl

/-- Renaming legs keeps the word of a forest. -/
theorem CForest.word_mapLegs (f : ℕ → ℕ) : ∀ cs : CForest, (cs.mapLegs f).word K = cs.word K
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.mapLegs, CForest.word, CTree.word_mapLegs f t, CForest.word_mapLegs f rest]
end

mutual
/-- Renaming legs keeps the well-formedness of a tree. -/
theorem CTree.WF_mapLegs (letters : List ℕ) (f : ℕ → ℕ) : ∀ t : CTree, (t.mapLegs f).WF K letters ↔ t.WF K letters
  | .copy cs => by simp only [CTree.mapLegs, CTree.WF, CForest.WF_mapLegs letters f cs]
  | .strip W a b c => by simp only [CTree.mapLegs, CTree.WF, List.length_map, CTree.WF_mapLegs letters f c]
  | .decoder d a => by simp only [CTree.mapLegs, CTree.WF, List.length_map]
  | .leaf k => by simp only [CTree.mapLegs, CTree.WF]

/-- Renaming legs keeps the well-formedness of a forest. -/
theorem CForest.WF_mapLegs (letters : List ℕ) (f : ℕ → ℕ) :
    ∀ cs : CForest, (cs.mapLegs f).WF K letters ↔ cs.WF K letters
  | .nil => by simp only [CForest.mapLegs, CForest.WF]
  | .cons t rest => by
      simp only [CForest.mapLegs, CForest.WF, CTree.WF_mapLegs letters f t, CForest.WF_mapLegs letters f rest]
end

/-! ### Trees of the end -/

mutual
/-- **The strand tree of a root tree**: every leaf becomes a mark (for the trees of the end, whose leaves are marks). -/
def CTree.toStrand : CTree → StrandTree
  | .copy cs => .copy cs.toStrand
  | .strip W _ _ c => .strip W c.toStrand
  | .decoder d _ => .decoder d
  | .leaf _ => .mark

/-- The strand forest of a forest. -/
def CForest.toStrand : CForest → StrandForest
  | .nil => .nil
  | .cons t rest => .cons t.toStrand rest.toStrand
end

mutual
/-- The strand of a tree has the word of the tree. -/
theorem CTree.word_toStrand : ∀ t : CTree, t.toStrand.word K = t.word K
  | .copy cs => by simp only [CTree.toStrand, StrandTree.word, CTree.word, CForest.word_toStrand cs]
  | .strip W a b c => by simp only [CTree.toStrand, StrandTree.word, CTree.word, CTree.word_toStrand c]
  | .decoder d a => by simp only [CTree.toStrand, StrandTree.word, CTree.word]
  | .leaf k => by simp only [CTree.toStrand, StrandTree.word, CTree.word]

/-- The strand of a forest has the word of the forest. -/
theorem CForest.word_toStrand : ∀ cs : CForest, cs.toStrand.word K = cs.word K
  | .nil => by simp only [CForest.toStrand, StrandForest.word, CForest.word]
  | .cons t rest => by
      simp only [CForest.toStrand, StrandForest.word, CForest.word, CTree.word_toStrand t, CForest.word_toStrand rest]
end

mutual
/-- A well-formed tree has one leg per letter of its word. -/
theorem CTree.legs_length (letters : List ℕ) : ∀ t : CTree, t.WF K letters → t.legs.length = (t.word K).length
  | .copy cs, hw => by
      simp only [CTree.legs, CTree.word]
      exact CForest.legs_length letters cs (by simpa only [CTree.WF] using hw)
  | .strip W a b c, hw => by
      obtain ⟨ha, hb, -, hc⟩ : a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧
          c.WF K letters := by simpa only [CTree.WF] using hw
      simp only [CTree.legs, CTree.word, List.length_append, ha, hb, CTree.legs_length letters c hc]
      simp [WordNode.dualWord]
  | .decoder d a, hw => by simpa only [CTree.legs, CTree.word, CTree.WF] using hw
  | .leaf k, _ => by simp only [CTree.legs, CTree.word, List.length_nil]

/-- A well-formed forest has one leg per letter of its word. -/
theorem CForest.legs_length (letters : List ℕ) : ∀ cs : CForest, cs.WF K letters → cs.legs.length = (cs.word K).length
  | .nil, _ => by simp only [CForest.legs, CForest.word, List.length_nil]
  | .cons t rest, hw => by
      obtain ⟨ht, hr⟩ : t.WF K letters ∧ rest.WF K letters := by simpa only [CForest.WF] using hw
      simp only [CForest.legs, CForest.word, List.length_append, CTree.legs_length letters t ht,
        CForest.legs_length letters rest hr]
end

mutual
/-- **A root tree whose leaves all read the colour `m` is the strand tree of the end terms with marks of colour
`m`**, read on the indices of its legs in contour order. -/
theorem CTree.val_toStrand (letters : List ℕ) (m : ℕ) : ∀ t : CTree, t.WF K letters →
    ∀ (κ : ℕ → ℕ), (∀ k ∈ t.leaves, κ k = m) → ∀ (p : ℕ) (ℓ : ℕ → ℕ),
      t.val K p κ ℓ = t.toStrand.val K p m (t.legs.map ℓ)
  | .copy cs, hw, κ, hκ, p, ℓ => by
      simp only [CTree.val, CTree.toStrand, StrandTree.val, CTree.legs]
      exact CForest.val_toStrand letters m cs (by simpa only [CTree.WF] using hw) κ
        (by simpa only [CTree.leaves] using hκ) p ℓ
  | .strip W a b c, hw, κ, hκ, p, ℓ => by
      obtain ⟨ha, hb, -, hc⟩ : a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧
          c.WF K letters := by simpa only [CTree.WF] using hw
      have hκ' : ∀ k ∈ c.leaves, κ k = m := by simpa only [CTree.leaves] using hκ
      have lc := CTree.legs_length letters c hc
      simp only [CTree.val, CTree.toStrand, StrandTree.val, CTree.legs, CTree.word_toStrand]
      have e₁ : ((a ++ (c.legs ++ b)).map ℓ).take W.length = a.map ℓ := by
        rw [List.map_append, ← ha]; exact List.take_left' (by simp)
      have e₂ : ((a ++ (c.legs ++ b)).map ℓ).drop (W.length + (c.word K).length) = b.map ℓ := by
        rw [← lc, ← ha, List.map_append, List.map_append, ← List.drop_drop, List.drop_left' (by simp),
          List.drop_left' (by simp)]
      have e₃ : (((a ++ (c.legs ++ b)).map ℓ).drop W.length).take (c.word K).length = c.legs.map ℓ := by
        rw [← lc, ← ha, List.map_append, List.drop_left' (by simp), List.map_append, List.take_left' (by simp)]
      rw [e₁, e₂, e₃]
      exact Finset.sum_congr rfl fun i _ => by rw [CTree.val_toStrand letters m c hc κ hκ' i.val ℓ]
  | .decoder d a, _, κ, _, p, ℓ => by simp only [CTree.val, CTree.toStrand, StrandTree.val, CTree.legs]
  | .leaf k, _, κ, hκ, p, ℓ => by
      have hk : κ k = m := hκ k (by simp [CTree.leaves])
      simp only [CTree.val, CTree.toStrand, StrandTree.val, hk]

/-- For a well-formed forest with all leaves coloured `m`, its value is the value of its strand. -/
theorem CForest.val_toStrand (letters : List ℕ) (m : ℕ) : ∀ cs : CForest, cs.WF K letters →
    ∀ (κ : ℕ → ℕ), (∀ k ∈ cs.leaves, κ k = m) → ∀ (p : ℕ) (ℓ : ℕ → ℕ),
      cs.val K p κ ℓ = cs.toStrand.val K p m (cs.legs.map ℓ)
  | .nil, _, κ, _, p, ℓ => by simp only [CForest.val, CForest.toStrand, StrandForest.val]
  | .cons t rest, hw, κ, hκ, p, ℓ => by
      obtain ⟨ht, hr⟩ : t.WF K letters ∧ rest.WF K letters := by simpa only [CForest.WF] using hw
      have hκ' : (∀ k ∈ t.leaves, κ k = m) ∧ ∀ k ∈ rest.leaves, κ k = m := by
        simp only [CForest.leaves, List.mem_append] at hκ
        exact ⟨fun k hk => hκ k (.inl hk), fun k hk => hκ k (.inr hk)⟩
      have lt := CTree.legs_length letters t ht
      simp only [CForest.val, CForest.toStrand, StrandForest.val, CForest.legs, CTree.word_toStrand]
      have e₁ : ((t.legs ++ rest.legs).map ℓ).take (t.word K).length = t.legs.map ℓ := by
        rw [← lt, List.map_append]; exact List.take_left' (by simp)
      have e₂ : ((t.legs ++ rest.legs).map ℓ).drop (t.word K).length = rest.legs.map ℓ := by
        rw [← lt, List.map_append]; exact List.drop_left' (by simp)
      rw [e₁, e₂, CTree.val_toStrand letters m t ht κ hκ'.1 p ℓ, CForest.val_toStrand letters m rest hr κ hκ'.2 p ℓ]
end

end SymPlGH.Decision.Even.Open
