module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChain
public import SymPlGH.Paper.Section14RecordMoveM2InvChain

/-!
# The expansion of a chain of cups placed on a content (Lemma 14.8, Lemma 14.39(d))

A chain of cups written at `n` on the node `a` (`cupChain`), with the target items of its nodes those of `a` cut at
the letter `i` with the first pieces and their duals inserted, expands to the expansion of `a` with the placed cups
one after the other (`plusFrom_cupChain`): the `k`-th cup is placed between the items before the cut with the first
`k` pieces and the duals of the first `k` pieces with the items after the cut (`cupData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The `k`-th placed cup of a chain on items cut into `s`**: the ports of the items before the cut with the first
`k` pieces, the port of the piece `k`, the ports of the duals of the first `k` pieces and of the items after the
cut. -/
def cupData (s : List Item × List Item) (ps : List ℕ) (k : ℕ) : CupData :=
  (Cat.ports ws (s.1 ++ fwdItems (ps.take k)), (Cat.flatAddr ws (ps.getD k 0), false),
    Cat.ports ws (dualRevItems (ps.take k) ++ s.2))

/-- The first `k` placed cups of a chain. -/
def cupDatas (s : List Item × List Item) (ps : List ℕ) (k : ℕ) : List CupData :=
  (List.range k).map (Cat.cupData ws s ps)

theorem cupDatas_succ (s : List Item × List Item) (ps : List ℕ) (k : ℕ) :
    Cat.cupDatas ws s ps (k + 1) = Cat.cupDatas ws s ps k ++ [Cat.cupData ws s ps k] := by
  simp [cupDatas, List.range_succ]

end PlusCatalogue

theorem take_succ_getD {α : Type} (l : List α) (k : ℕ) (d : α) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k d] := by
  rw [List.take_succ, List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]; rfl

theorem fwdItems_take_succ (ps : List ℕ) (k : ℕ) (hk : k < ps.length) :
    fwdItems (ps.take (k + 1)) = fwdItems (ps.take k) ++ [Item.node (ps.getD k 0) false] := by
  rw [take_succ_getD ps k 0 hk]; simp [fwdItems]

theorem dualRevItems_take_succ (ps : List ℕ) (k : ℕ) (hk : k < ps.length) :
    dualRevItems (ps.take (k + 1)) = Item.node (ps.getD k 0) true :: dualRevItems (ps.take k) := by
  rw [take_succ_getD ps k 0 hk]; simp [dualRevItems]

theorem itemsWord_fwdItems_length (ws : WordProgram) (ps : List ℕ) :
    (itemsWord ws (fwdItems ps)).length = nodesLetters ws ps := itemsWord_fwdItems ws ps

theorem itemsWord_append_cc (ws : WordProgram) (l₁ l₂ : List Item) :
    itemsWord ws (l₁ ++ l₂) = itemsWord ws l₁ ++ itemsWord ws l₂ := by simp [itemsWord]

variable {P : PlusData} {Cat : PlusCatalogue P}

/-- **The expansion of a chain of cups**: the `k`-th node of a chain of cups on `a` expands to the expansion of `a`
with the first `k + 1` placed cups. -/
theorem plusFrom_cupChain (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) (es : List ENode) (ps : List ℕ) (a i n : ℕ)
    (hchain : ∀ k (hk : k < ps.length), ∃ h : n + k < es.length,
      es[n + k] = .placeCup (ps[k]) (if k = 0 then a else n + k - 1) (i + nodesLetters ws (ps.take k)))
    (ha : a < n) {x : CExpr P.R.signature} (hx : (Cat.plusFrom ws leg K legs 0 [] es).getD a none = some x)
    {tgt : List Item} (hl : legs a = some ([], tgt)) {s : List Item × List Item}
    (hs : splitItems ws i tgt = some s)
    (hlk : ∀ k (hk : k < ps.length), legs (n + k) =
      some ([], s.1 ++ fwdItems (ps.take (k + 1)) ++ dualRevItems (ps.take (k + 1)) ++ s.2))
    (hne : ∀ it ∈ s.1 ++ fwdItems ps, it.word ws ≠ []) :
    ∀ k (hk : k < ps.length),
      (Cat.plusFrom ws leg K legs 0 [] es).getD (n + k) none = some (Cat.chainE ws x (Cat.cupDatas ws s ps (k + 1))) := by
  obtain ⟨hcut, hlen⟩ := splitItems_spec ws i tgt s hs
  intro k hk
  induction k with
  | zero =>
    obtain ⟨hlt, he⟩ := hchain 0 hk
    simp only [↓reduceIte, List.take_zero, nodesLetters, List.map_nil, List.sum_nil, Nat.add_zero] at he
    rw [PlusCatalogue.plusFrom_placeCup (Cat := Cat) (ws := ws) leg K legs es hlt he (by omega), hx, hl]
    simp only [Option.bind_some, hs, Option.map_some]
    simp [PlusCatalogue.chainE, PlusCatalogue.cupDatas, PlusCatalogue.cupData, fwdItems, dualRevItems,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  | succ k ih =>
    obtain ⟨hlt, he⟩ := hchain (k + 1) hk
    simp only [Nat.add_one_ne_zero, ↓reduceIte, show n + (k + 1) - 1 = n + k by omega] at he
    have hk' : k < ps.length := by omega
    have hsplit : splitItems ws (i + nodesLetters ws (ps.take (k + 1)))
        (s.1 ++ fwdItems (ps.take (k + 1)) ++ dualRevItems (ps.take (k + 1)) ++ s.2) =
        some (s.1 ++ fwdItems (ps.take (k + 1)), dualRevItems (ps.take (k + 1)) ++ s.2) := by
      have e1 : (itemsWord ws (s.1 ++ fwdItems (ps.take (k + 1)))).length =
          i + nodesLetters ws (ps.take (k + 1)) := by
        rw [itemsWord_append_cc, List.length_append, hlen, itemsWord_fwdItems_length]
      rw [← e1, List.append_assoc (s.1 ++ fwdItems (ps.take (k + 1)))]
      refine splitItems_of_append ws _ _ fun it hit => hne it ?_
      rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (by
          simp only [fwdItems, List.mem_map] at h ⊢
          obtain ⟨p, hp, rfl⟩ := h
          exact ⟨p, List.mem_of_mem_take hp, rfl⟩)
    rw [PlusCatalogue.plusFrom_placeCup (Cat := Cat) (ws := ws) leg K legs es hlt he (by omega), ih hk', hlk k hk']
    simp only [Option.bind_some, hsplit, Option.map_some]
    rw [PlusCatalogue.cupDatas_succ Cat ws s ps (k + 1), PlusCatalogue.chainE_snoc]
    simp only [PlusCatalogue.cupData, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

end SymPlGH.Paper.Section14Record
