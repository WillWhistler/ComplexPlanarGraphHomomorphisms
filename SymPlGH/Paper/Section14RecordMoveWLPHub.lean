module

public import SymPlGH.Paper.Section14RecordMoveWLPTrees

/-!
# The tree of the hub with the leg of a corner removed (Lemma 14.11)

At an unshaded doubled leaf the leg of the corner `P_z` is removed from the tree of the hub, an equality tensor whose
first leg is that leg, crossed by the string `U`. Two trees of this form that agree, at the colours of the system
(`CTree.Agrees`), have further legs that agree (`copy_cons_cancel`): the first legs agree, and their value is not `0`
at some colour of the corner and some indices of the crossing, because every row of the passage of a word is a
resolution of the identity (`strip_leaf_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

mutual
/-- A tree reads the colours of its leaves only. -/
theorem CTree.val_congr_leaves {K : StrandKit} : ∀ (t : CTree) (p : ℕ) {κ₁ κ₂ : ℕ → ℕ} (ℓ : ℕ → ℕ),
    (∀ k ∈ t.leaves, κ₁ k = κ₂ k) → t.val K p κ₁ ℓ = t.val K p κ₂ ℓ
  | .copy cs, p, _, _, ℓ, h => by
    simp only [CTree.val]
    exact CForest.val_congr_leaves cs p ℓ (by simpa only [CTree.leaves] using h)
  | .strip W a b c, p, _, _, ℓ, h => by
    simp only [CTree.val]
    exact Finset.sum_congr rfl fun i _ => by
      rw [CTree.val_congr_leaves c i.val ℓ (by simpa only [CTree.leaves] using h)]
  | .decoder d a, _, _, _, _, _ => by simp only [CTree.val]
  | .leaf k, p, _, _, ℓ, h => by simp only [CTree.val, h k (by simp [CTree.leaves])]

/-- A forest reads the colours of its leaves only. -/
theorem CForest.val_congr_leaves {K : StrandKit} : ∀ (cs : CForest) (p : ℕ) {κ₁ κ₂ : ℕ → ℕ} (ℓ : ℕ → ℕ),
    (∀ k ∈ cs.leaves, κ₁ k = κ₂ k) → cs.val K p κ₁ ℓ = cs.val K p κ₂ ℓ
  | .nil, _, _, _, _, _ => rfl
  | .cons t rest, p, _, _, ℓ, h => by
    simp only [CForest.val]
    rw [CTree.val_congr_leaves t p ℓ (fun k hk => h k (by simp [CForest.leaves, hk])),
      CForest.val_congr_leaves rest p ℓ (fun k hk => h k (by simp [CForest.leaves, hk]))]
end

/-- **The further legs of two agreeing equality tensors agree** when their first legs have the same contour and
words, and agree with a value other than `0` at some colours and indices that the further legs do not read. -/
theorem copy_cons_cancel {Kt : OpenKit} {s : Bool} {A A' : CTree} {G G' : CForest}
    (h : CTree.Agrees Kt s (.copy (.cons A G)) (.copy (.cons A' G')))
    (hi : A.items = A'.items) (hw : A.word (Kt.strand s) = A'.word (Kt.strand s))
    (hnz : ∀ p : ℕ, p < Kt.q → ∀ κ ℓ : ℕ → ℕ, ∃ κ' ℓ' : ℕ → ℕ,
      (∀ k ∈ G.leaves, κ' k = κ k) ∧ (∀ k ∈ G'.leaves, κ' k = κ k) ∧
      (∀ n ∈ G.legs, ℓ' n = ℓ n) ∧ (∀ n ∈ G'.legs, ℓ' n = ℓ n) ∧
      CTree.val (Kt.strand s) A p κ' ℓ' = CTree.val (Kt.strand s) A' p κ' ℓ' ∧
      CTree.val (Kt.strand s) A p κ' ℓ' ≠ 0) :
    CTree.Agrees Kt s (.copy G) (.copy G') := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨?_, ?_, fun p hp κ ℓ => ?_⟩
  · simp only [CTree.items, CForest.items] at h₁ ⊢
    rw [hi] at h₁
    exact List.append_cancel_left h₁
  · simp only [CTree.word, CForest.word] at h₂ ⊢
    rw [hw] at h₂
    exact List.append_cancel_left h₂
  · obtain ⟨κ', ℓ', hk, hk', hl, hl', hA, hne⟩ := hnz p hp κ ℓ
    have e := h₃ p hp κ' ℓ'
    simp only [CTree.val, CForest.val] at e ⊢
    rw [hA] at e hne
    have e' := mul_left_cancel₀ hne e
    rw [← CForest.val_congr_leaves G p ℓ hk, ← CForest.val_congr_leaves G' p ℓ hk',
      ← CForest.val_congr_legs G p κ' hl, ← CForest.val_congr_legs G' p κ' hl']
    exact e'

/-- The value of a strip over a leaf, at the colour `i` of the leaf. -/
theorem val_strip_leaf {K : StrandKit} (W : Word) (a b : List ℕ) (k p : ℕ) (κ ℓ : ℕ → ℕ) (hk : κ k < K.q) :
    CTree.val K (.strip W a b (.leaf k)) p κ ℓ =
      wordBlock K.q K.pass W p (κ k) (a.map ℓ).reverse (b.map ℓ) := by
  simp only [CTree.val]
  rw [Finset.sum_eq_single (⟨κ k, hk⟩ : Fin K.q) (fun j _ hj => by
    have : ¬ j.val = κ k := fun e => hj (Fin.ext e)
    simp [this]) (by simp)]
  simp

/-- **A strip over a leaf does not vanish** at some colour of the leaf and some indices of its two sides, when the
letters of its word have positive dimensions: a row of the passage of a word is a resolution of the identity. -/
theorem strip_leaf_ne_zero {K : StrandKit} {letters : List ℕ} (M : MagicBlocks K.dim letters K.q K.pass)
    (W : Word) (hW : MagicBlocks.OnWord letters W) (hdim : ∀ x ∈ W, 0 < K.dim x.1) (a b : List ℕ)
    (ha : a.length = W.length) (hb : b.length = W.length) (k p : ℕ) (hp : p < K.q) (κ ℓ : ℕ → ℕ) :
    ∃ i : ℕ, i < K.q ∧ wordBlock K.q K.pass W p i
      (a.map fun n => if n ∈ a ∨ n ∈ b then 0 else ℓ n).reverse
      (b.map fun n => if n ∈ a ∨ n ∈ b then 0 else ℓ n) ≠ 0 := by
  have ea : (a.map fun n => if n ∈ a ∨ n ∈ b then 0 else ℓ n) = List.replicate W.length 0 := by
    rw [← ha, List.eq_replicate_iff]
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    simp [hn]
  have eb : (b.map fun n => if n ∈ a ∨ n ∈ b then 0 else ℓ n) = List.replicate W.length 0 := by
    rw [← hb, List.eq_replicate_iff]
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    simp [hn]
  have hv : Valid K.dim W (List.replicate W.length 0) := by
    unfold Valid
    clear ea eb ha hb
    induction W with
    | nil => exact List.Forall₂.nil
    | cons x W ih =>
      exact List.Forall₂.cons (hdim x List.mem_cons_self)
        (ih (fun y hy => hW y (List.mem_cons_of_mem _ hy)) (fun y hy => hdim y (List.mem_cons_of_mem _ hy)))
  have hs := M.wordBlock_row W hW p hp _ _ hv hv
  rw [ea, eb, List.reverse_replicate]
  by_contra hc
  push_neg at hc
  rw [if_pos rfl, Finset.sum_eq_zero fun i _ => hc i.val i.isLt] at hs
  exact zero_ne_one hs

end SymPlGH.Paper.Section14Record
