module

public import SymPlGH.Decision.Even.Open.HostVisit
public import SymPlGH.Decision.Even.Open.Surgery

/-!
# The visits of a word in the root trees

Theorem 14.10 (at a corner the visit is a stem strip and at a fringe it is the visit of a decoder; the
transferred host visit is expanded down to its leaves by Lemma 14.7): the values of the root
trees that carry the visits of a word, in the form the host visit reads them (`cornerBlocks`).

* `val_stackOn_leaf`: a chain of strips above a leaf is one block of the word of the stack.
* `visitStrip`, `val_visitStrip`: the strip of a visit on the stem of a corner leaf, its name kept.
* `CTree.substMany`, `CTree.leaves_substMany`, `CTree.val_substMany`: trees in place of several leaves, each reading only
  its own leaf, summed over the colours of the replaced leaves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **A chain of strips above a leaf is one strip** (Theorem 14.1): the stack `ps` above the leaf
`k`, at the colour `p` of
its top, is the block of the word of the stack from `p` to the colour of the leaf. -/
theorem val_stackOn_leaf {K : StrandKit} (ps : StripStack)
    (hl : ∀ x ∈ ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length) (k p : ℕ) (hp : p < K.q)
    (κ ℓ : ℕ → ℕ) (hk : κ k < K.q) :
    (stackOn ps (.leaf k)).val K p κ ℓ =
      wordBlock K.q K.pass (stackWord ps) p (κ k) ((stackFirst ps).map ℓ).reverse ((stackSecond ps).map ℓ) := by
  rw [val_stackOn, stackVal_bundle _ ps hl p hp ℓ, Finset.sum_eq_single (⟨κ k, hk⟩ : Fin K.q)
    (fun j _ hj => by
      have : ¬ j.val = κ k := fun e => hj (Fin.ext e)
      simp [CTree.val, this]) (by simp)]
  simp [CTree.val]

/-- **The strip of a visit at a corner leaf** (Theorem 14.10): the visit of the word `W`, entering
at the names `x` (read
reversed) and leaving at the names `y`, on the stem of the corner leaf `k`; the corner keeps its name. The leaving
side comes first in the contour. -/
def visitStrip (W : Word) (x y : List ℕ) (k : ℕ) : CTree := .strip (WordNode.dualWord W) y x (.leaf k)

/-- The visit strip, at the colour `c` above it, is the block of `W` from `c` to the colour of its corner. -/
theorem val_visitStrip {K : StrandKit} (W : Word)
    (mate : ∀ z ∈ W, ∀ j i a b, K.pass (z.1, !z.2) j i a b = K.pass z i j b a) (x y : List ℕ) (k : ℕ)
    (hx : x.length = W.length) (hy : y.length = W.length) (c : ℕ) (hc : c < K.q) (κ ℓ : ℕ → ℕ)
    (hk : κ k < K.q) :
    (visitStrip W x y k).val K c κ ℓ = wordBlock K.q K.pass W (κ k) c (x.reverse.map ℓ) (y.map ℓ) := by
  simp only [visitStrip, CTree.val]
  rw [Finset.sum_eq_single (⟨κ k, hk⟩ : Fin K.q) (fun j _ hj => by
      have : ¬ j.val = κ k := fun e => hj (Fin.ext e)
      simp [this]) (by simp)]
  simp only [↓reduceIte, mul_one]
  have h := wordBlock_dualWord K.q K.pass W mate c (κ k) (y.map ℓ) (x.map ℓ).reverse hc hk
    (by rw [List.length_map, hy]) (by rw [List.length_reverse, List.length_map, hx])
  rw [List.reverse_reverse] at h
  rw [h, List.map_reverse]

/-- **Trees in place of several leaves**, in order. -/
def CTree.substMany : CTree → List (ℕ × CTree) → CTree
  | t, [] => t
  | t, ks :: rest => CTree.substMany (t.substAt ks.1 ks.2) rest

/-- A tree whose only leaf is `k`, in place of the leaf `k`, keeps the leaves. -/
theorem CTree.leaves_substAt_self (k : ℕ) (s : CTree) (hs : s.leaves = [k]) (t : CTree) :
    (t.substAt k s).leaves = t.leaves := by
  rw [CTree.leaves_substAt, hs]
  have e : (fun j => if j = k then [k] else [j]) = fun j : ℕ => [j] := funext fun j => by
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  rw [e]
  simp

/-- Substituting at leaves trees whose only leaf is that leaf keeps the leaves. -/
theorem CTree.leaves_substMany : ∀ (subs : List (ℕ × CTree)) (t : CTree), (∀ ks ∈ subs, ks.2.leaves = [ks.1]) →
    (t.substMany subs).leaves = t.leaves
  | [], _, _ => rfl
  | ks :: rest, t, hl => by
      simp only [CTree.substMany]
      rw [CTree.leaves_substMany rest _ fun ks' h' => hl ks' (List.mem_cons_of_mem _ h'),
        CTree.leaves_substAt_self ks.1 ks.2 (hl ks List.mem_cons_self) t]

/-- **The value of trees in place of several leaves** (for Theorem 14.10, the visits expanded down to the leaves): each
new tree reads only its own leaf; the value is the sum over the old colours of the replaced leaves of the old tree
times
the new trees, each at the old colour of its leaf. -/
theorem CTree.val_substMany {K : StrandKit} :
    ∀ (subs : List (ℕ × CTree)) (t : CTree), (subs.map Prod.fst).Nodup → (∀ ks ∈ subs, ks.1 ∈ t.leaves) →
      t.leaves.Nodup → (∀ ks ∈ subs, ks.2.leaves = [ks.1]) → ∀ (p : ℕ), p < K.q → ∀ (κ ℓ : ℕ → ℕ),
        (t.substMany subs).val K p κ ℓ = sumVars (fun _ => K.q) (subs.map Prod.fst)
          (fun κ₁ => t.val K p κ₁ ℓ * (subs.map fun ks => ks.2.val K (κ₁ ks.1) κ ℓ).prod) κ
  | [], t, _, _, _, _, p, _, κ, ℓ => by
      simp [CTree.substMany, sumVars]
  | ks :: rest, t, hnd, hin, htn, hl, p, hp, κ, ℓ => by
      obtain ⟨k, s⟩ := ks
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hs : s.leaves = [k] := hl (k, s) List.mem_cons_self
      have hleaves : (t.substAt k s).leaves = t.leaves := CTree.leaves_substAt_self k s hs t
      have hkt : k ∈ t.leaves := hin (k, s) List.mem_cons_self
      have ih := CTree.val_substMany (K := K) rest (t.substAt k s) hnd.2
        (fun ks' h' => by rw [hleaves]; exact hin ks' (List.mem_cons_of_mem _ h')) (by rw [hleaves]; exact htn)
        (fun ks' h' => hl ks' (List.mem_cons_of_mem _ h')) p hp κ ℓ
      have hne : ∀ ks' ∈ rest, ks'.1 ≠ k := fun ks' h' e => hnd.1 (e ▸ List.mem_map_of_mem h')
      simp only [CTree.substMany, List.map_cons, List.prod_cons, sumVars]
      rw [ih]
      rw [Finset.sum_congr rfl fun c _ => sumVars_update_comm (fun _ => K.q) k c.val (rest.map Prod.fst) hnd.1 _ κ,
        ← sumVars_fin_sum]
      refine sumVars_congr_on _ _ _ _ κ fun κ₁ hκ₁ => ?_
      have hk₁ : κ₁ k = κ k := hκ₁.2 k hnd.1
      rw [CTree.val_substAt' k s t hkt htn p hp κ₁ ℓ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hsv : s.val K c.val κ₁ ℓ = s.val K c.val κ ℓ :=
        CTree.val_congr_colours s c.val ℓ fun j hj => by
          rw [hs, List.mem_singleton] at hj
          rw [hj, hk₁]
      have hrest : (rest.map fun ks' => ks'.2.val K (Function.update κ₁ k c.val ks'.1) κ ℓ) =
          rest.map fun ks' => ks'.2.val K (κ₁ ks'.1) κ ℓ :=
        List.map_congr_left fun ks' h' => by rw [Function.update_of_ne (hne ks' h')]
      rw [hsv, Function.update_self, hrest]
      ring

end SymPlGH.Decision.Even.Open
