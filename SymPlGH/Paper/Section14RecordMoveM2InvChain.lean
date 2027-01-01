module

public import SymPlGH.Paper.Section14RecordMoveM2InvCup
public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The nested cups of the contraction: references and items (Lemma 14.8 on records)

The contraction writes the cups of the pieces of the moved interval as a chain of placed cups (`cupChain`): the first
on a given node, each further one on the node before it. The chain refers to its first node and to its own nodes but
its last (`refs_cupChain`), each node to an earlier one (`cupChain_backward`); its items are those of the node it
starts on, with the pieces and then their duals in reverse order inserted at the cut (`cupChain_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem length_cupChain (ws : WordProgram) : ∀ (ps : List ℕ) (a i n : ℕ), (cupChain ws ps a i n).length = ps.length
  | [], _, _, _ => rfl
  | p :: ps, a, i, n => by simp [cupChain, length_cupChain ws ps]

/-- The letters of the strings of a list of nodes. -/
def nodesLetters (ws : WordProgram) (ps : List ℕ) : ℕ := (ps.map fun p => (ws.word p).length).sum

/-- **The `k`-th node of a chain of cups.** -/
theorem getElem_cupChain (ws : WordProgram) : ∀ (ps : List ℕ) (a i n k : ℕ) (hk : k < (cupChain ws ps a i n).length),
    (cupChain ws ps a i n)[k] = .placeCup (ps[k]'(by rw [length_cupChain] at hk; exact hk))
      (if k = 0 then a else n + k - 1) (i + nodesLetters ws (ps.take k))
  | [], _, _, _, k, hk => by simp [cupChain] at hk
  | p :: ps, a, i, n, 0, _ => by simp [cupChain, nodesLetters]
  | p :: ps, a, i, n, k + 1, hk => by
    simp only [cupChain, List.getElem_cons_succ]
    rw [getElem_cupChain ws ps n (i + (ws.word p).length) (n + 1) k]
    simp only [List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte, List.take_succ_cons, nodesLetters,
      List.map_cons, List.sum_cons]
    congr 1
    · split <;> omega
    · omega

/-- **The references of a chain of cups**: its first node, then its own nodes but the last. -/
theorem refs_cupChain (ws : WordProgram) : ∀ (ps : List ℕ) (a i n : ℕ),
    (cupChain ws ps a i n).flatMap ENode.refs = if ps = [] then [] else a :: (List.range (ps.length - 1)).map (n + ·)
  | [], _, _, _ => rfl
  | [p], a, i, n => by simp [cupChain, ENode.refs]
  | p :: q :: ps, a, i, n => by
    rw [cupChain, List.flatMap_cons, refs_cupChain ws (q :: ps) n _ (n + 1)]
    simp only [ENode.refs, reduceCtorEq, ↓reduceIte, List.length_cons, Nat.add_sub_cancel, List.singleton_append,
      List.cons.injEq, true_and]
    rw [List.range_succ_eq_map]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem mem_refs_cupChain (ws : WordProgram) (ps : List ℕ) (a i n j : ℕ)
    (h : j ∈ (cupChain ws ps a i n).flatMap ENode.refs) : j = a ∨ n ≤ j ∧ j + 1 < n + ps.length := by
  rw [refs_cupChain] at h
  split at h
  · simp at h
  · simp only [List.mem_cons, List.mem_map, List.mem_range] at h
    rcases h with h | ⟨k, hk, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩

theorem nodup_refs_cupChain (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) (ha : a < n) :
    ((cupChain ws ps a i n).flatMap ENode.refs).Nodup := by
  rw [refs_cupChain]
  split
  · simp
  · refine List.nodup_cons.mpr ⟨?_, (List.nodup_range).map fun x y h => by omega⟩
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro k _ h; omega

/-! ## The items of a chain of cups -/

/-- **A cut after the letters of a first part of nonempty items** is the cut at that part. -/
theorem splitItems_of_append (ws : WordProgram) : ∀ (l₁ l₂ : List Item), (∀ it ∈ l₁, it.word ws ≠ []) →
    splitItems ws (itemsWord ws l₁).length (l₁ ++ l₂) = some (l₁, l₂)
  | [], [], _ => by simp [splitItems, itemsWord]
  | [], it :: l, _ => by simp [splitItems, itemsWord]
  | it :: l₁, l₂, h => by
    have hit : (it.word ws).length ≠ 0 := by
      have := h it List.mem_cons_self
      intro h0; exact this (List.eq_nil_of_length_eq_zero h0)
    have e : (itemsWord ws (it :: l₁)).length = (it.word ws).length + (itemsWord ws l₁).length := by
      simp [itemsWord]
    rw [e, List.cons_append, splitItems]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
      splitItems_of_append ws l₁ l₂ fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

/-- The items of the strings of a list of nodes, forwards. -/
def fwdItems (ps : List ℕ) : List Item := ps.map (Item.node · false)

/-- The items of the duals of a list of nodes, in reverse order. -/
def dualRevItems (ps : List ℕ) : List Item := ps.reverse.map (Item.node · true)

theorem itemsWord_fwdItems (ws : WordProgram) (ps : List ℕ) :
    (itemsWord ws (fwdItems ps)).length = nodesLetters ws ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [fwdItems, List.map_cons, itemsWord, List.flatMap_cons, List.length_append, nodesLetters,
      List.sum_cons] at ih ⊢
    rw [ih]; rfl

variable {K : RecordKit}

/-- **The items of a chain of cups**: written at `n` on the node `a` with the items `(src, tgt)`, cut after `i`
letters into `(t₁, t₂)`, the `k`-th node of the chain has the items `src` and `t₁`, the first `k + 1` pieces, their
duals in reverse order, `t₂`; their words are the source and the target of its value, and they lie on the
program. -/
theorem cupChain_typed (r : Record) (ps : List ℕ) (a i n : ℕ)
    (hchain : ∀ k (hk : k < ps.length), ∃ h : n + k < r.exprs.length,
      r.exprs[n + k] = .placeCup (ps[k]) (if k = 0 then a else n + k - 1) (i + nodesLetters r.program (ps.take k)))
    (ha : a < n) (hps : ∀ p ∈ ps, p < r.program.length) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    {src tgt : List Item} (hl : r.exprLegs K a = some (src, tgt))
    (hsrc : itemsWord r.program src = (nodeValue K r a).src) (htgt : itemsWord r.program tgt = (nodeValue K r a).tgt)
    (hon : ∀ it ∈ src ++ tgt, it.InProgram r.program) {s : List Item × List Item}
    (hs : splitItems r.program i tgt = some s) :
    ∀ k (hk : k < ps.length), r.exprLegs K (n + k) = some (src,
        s.1 ++ fwdItems (ps.take (k + 1)) ++ dualRevItems (ps.take (k + 1)) ++ s.2) ∧
      itemsWord r.program src = (nodeValue K r (n + k)).src ∧
      itemsWord r.program (s.1 ++ fwdItems (ps.take (k + 1)) ++ dualRevItems (ps.take (k + 1)) ++ s.2) =
        (nodeValue K r (n + k)).tgt ∧
      ∀ it ∈ src ++ (s.1 ++ fwdItems (ps.take (k + 1)) ++ dualRevItems (ps.take (k + 1)) ++ s.2),
        it.InProgram r.program := by
  obtain ⟨hcut, hlen⟩ := splitItems_spec' r.program i tgt s hs
  have hnonempty : ∀ it : Item, it.InProgram r.program → it.word r.program ≠ [] := by
    intro it hit
    cases it with
    | node j b =>
      have := hne j hit
      cases b <;> simp [Item.word, WordNode.dualWord, this]
    | wire x => simp [Item.word]
  intro k hk
  induction k with
  | zero =>
    obtain ⟨hlt, he⟩ := hchain 0 hk
    simp only [↓reduceIte, List.take_zero, nodesLetters, List.map_nil, List.sum_nil, Nat.add_zero] at he
    obtain ⟨src', tgt', hl', hs', ht', hon'⟩ :=
      wellTyped_placeCup_at (K := K) hlt he (by omega) (hps _ (List.getElem_mem hk)) hl hsrc htgt hon hs
    have hl'' := hl'
    rw [exprLegs_placeCup_at hlt he (by omega), hl] at hl''
    simp only [Option.bind_some, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl''
    obtain ⟨rfl, rfl⟩ := hl''
    have e : s.1 ++ [Item.node ps[0] false, Item.node ps[0] true] ++ s.2 =
        s.1 ++ fwdItems (ps.take 1) ++ dualRevItems (ps.take 1) ++ s.2 := by
      rcases ps with _ | ⟨p, ps⟩
      · simp at hk
      · simp [fwdItems, dualRevItems]
    rw [← e]
    exact ⟨hl', hs', ht', hon'⟩
  | succ k ih =>
    obtain ⟨hl₀, hs₀, ht₀, hon₀⟩ := ih (by omega)
    obtain ⟨hlt, he⟩ := hchain (k + 1) hk
    simp only [Nat.add_one_ne_zero, ↓reduceIte, show n + (k + 1) - 1 = n + k by omega] at he
    have hcut' : splitItems r.program (i + nodesLetters r.program (ps.take (k + 1)))
        (s.1 ++ fwdItems (ps.take (k + 1)) ++ dualRevItems (ps.take (k + 1)) ++ s.2) =
        some (s.1 ++ fwdItems (ps.take (k + 1)), dualRevItems (ps.take (k + 1)) ++ s.2) := by
      have e1 : (itemsWord r.program (s.1 ++ fwdItems (ps.take (k + 1)))).length =
          i + nodesLetters r.program (ps.take (k + 1)) := by
        rw [← itemsWord_fwdItems, ← hlen]; simp [itemsWord]
      rw [← e1, List.append_assoc (s.1 ++ _)]
      refine splitItems_of_append _ _ _ fun it hit => hnonempty it (hon₀ it (List.mem_append_right _ ?_))
      simp only [List.mem_append] at hit ⊢
      tauto
    obtain ⟨src', tgt', hl', hs', ht', hon'⟩ :=
      wellTyped_placeCup_at (K := K) hlt he (by omega) (hps _ (List.getElem_mem hk)) hl₀ hs₀ ht₀ hon₀ hcut'
    have hl'' := hl'
    rw [exprLegs_placeCup_at hlt he (by omega), hl₀] at hl''
    simp only [Option.bind_some, hcut', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl''
    obtain ⟨rfl, rfl⟩ := hl''
    have e : s.1 ++ fwdItems (ps.take (k + 1)) ++ [Item.node ps[k + 1] false, Item.node ps[k + 1] true] ++
        (dualRevItems (ps.take (k + 1)) ++ s.2) =
        s.1 ++ fwdItems (ps.take (k + 1 + 1)) ++ dualRevItems (ps.take (k + 1 + 1)) ++ s.2 := by
      rw [List.take_succ_eq_append_getElem hk]
      simp only [fwdItems, dualRevItems, List.map_append, List.reverse_append, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append,
        List.singleton_append]
    rw [← e]
    exact ⟨hl', hs', ht', hon'⟩

end SymPlGH.Paper.Section14Record
