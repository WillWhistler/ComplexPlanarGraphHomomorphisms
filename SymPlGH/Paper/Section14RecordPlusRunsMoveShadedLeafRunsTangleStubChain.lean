module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleStubCups
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSegs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePorts

/-!
# The cups of the removed crossings placed on the box as a state (Lemma 14.40, Lemma 14.22)

Cups placed one after the other on an expression with its target items, each by a node at a letter of the string of
the items (`CupChainE`), take a state whose places are paired as a word by a pairing to a state paired as the word
built by the script of the cups (`sspec_cupChain`): a cut after `k` letters of the string of the items cuts the places
after those of the first `k` letters, and the cup by a node whose string is the near side of a crossing puts that
side and the far side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **Cups placed on an expression with its target items**, each by the node `q` after the first `k` letters of the
string of the items (the expansion of `placeCup`). -/
inductive CupChainE : List (ℕ × ℕ) → CExpr P.R.signature × List Item → CExpr P.R.signature × List Item → Prop
  | nil (a : CExpr P.R.signature × List Item) : CupChainE [] a a
  | cons {x : CExpr P.R.signature} {t c₁ c₂ : List Item} {k q : ℕ} {l : List (ℕ × ℕ)}
      {b : CExpr P.R.signature × List Item} (h : splitItems ws k t = some (c₁, c₂))
      (hr : CupChainE l (.comp x (Cat.cupStepM ws (Cat.ports ws c₁) (Cat.flatAddr ws q, false) (Cat.ports ws c₂)),
        c₁ ++ [Item.node q false, Item.node q true] ++ c₂) b) :
      CupChainE ((k, q) :: l) (x, t) b

variable {Cat ws}

theorem length_itemsWord_split : ∀ (n : ℕ) (t a b : List Item), splitItems ws n t = some (a, b) →
    (itemsWord ws a).length = n
  | n, [], a, b, h => by
    simp only [splitItems] at h
    split at h
    · next hn => cases h; simp [itemsWord, hn]
    · cases h
  | n, it :: l, a, b, h => by
    simp only [splitItems] at h
    split at h
    · next hn => cases h; simp [itemsWord, hn]
    · split at h
      · next h1 h2 =>
        obtain ⟨⟨a', b'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
        cases he
        have := length_itemsWord_split _ l a' b' h'
        simp only [itemsWord, List.flatMap_cons, List.length_append] at this ⊢
        rw [this]; omega
      · cases h

/-- The letters of the datum of the ports of items in the program are those of their string. -/
theorem portsLenT_items (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    portsLenT (Cat.plusProgram ws) (Cat.ports ws l) = lamW Cat (itemsWord ws l) := by
  simp only [portsLenT, length_portWordAt]
  exact portsLen_items (Cat := Cat) (ws := ws) l hl

/-- **Cups placed on a state along a script**: a state whose places are paired as the string of its items by `p`
becomes, by cups placed at the letters of a script by nodes whose strings are the near sides of its crossings, a
state paired as the word built by the script. -/
theorem sspec_cupChain {w w' : Word} {p p' : ℕ → Option ℕ} {s : List (ℕ × ℕ × Bool)}
    (hB : CupBuild Cat ws w p s w' p') :
    ∀ {l : List (ℕ × ℕ)} {x y : CExpr P.R.signature} {t t' : List Item} (o : ℕ),
      CupChainE Cat ws l (x, t) (y, t') →
      List.Forall₂ (fun (a : ℕ × ℕ) (b : ℕ × ℕ × Bool) =>
        a.1 = b.1 ∧ a.2 < ws.length ∧ ws.word a.2 = WordNode.dualWord (crossWord ws b.2.1 b.2.2)) l s →
      itemsWord ws t = w → (∀ it ∈ t, it.InProgram ws) →
      SSpec (Cat.plusProgram ws) x o (lamW Cat w) p →
      SSpec (Cat.plusProgram ws) y o (lamW Cat w') p' ∧ itemsWord ws t' = w' ∧ ∀ it ∈ t', it.InProgram ws := by
  induction hB with
  | @nil w p p' h =>
    intro l x y t t' o hc hf hw hin hx
    cases hf
    cases hc
    exact ⟨hx.congr rfl h, hw, hin⟩
  | @cons w w' p p' k q inv s hk _ ih =>
    intro l x y t t' o hc hf hw hin hx
    cases hf with
    | @cons a b l' s' hab hf' =>
      obtain ⟨k', q'⟩ := a
      obtain ⟨h1, hq, hwq⟩ := hab
      simp only at h1 hq hwq
      subst h1
      cases hc with
      | @cons _ _ c₁ c₂ _ _ _ _ hsplit hr =>
        have ht := splitItems_append (ws := ws) k' t c₁ c₂ hsplit
        have hl1 := length_itemsWord_split (ws := ws) k' t c₁ c₂ hsplit
        have hw12 : itemsWord ws c₁ ++ itemsWord ws c₂ = w := by
          rw [← hw, ht]; simp [itemsWord, List.flatMap_append]
        have htake : w.take k' = itemsWord ws c₁ := by rw [← hw12, ← hl1, List.take_left]
        have hdrop : w.drop k' = itemsWord ws c₂ := by rw [← hw12, ← hl1, List.drop_left]
        have hin1 : ∀ it ∈ c₁, it.InProgram ws := fun it h => hin it (by rw [ht]; exact List.mem_append_left _ h)
        have hin2 : ∀ it ∈ c₂, it.InProgram ws := fun it h => hin it (by rw [ht]; exact List.mem_append_right _ h)
        have hin' : ∀ it ∈ c₁ ++ [Item.node q' false, Item.node q' true] ++ c₂, it.InProgram ws := by
          intro it h
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with (h | rfl | rfl) | h
          · exact hin1 it h
          · exact hq
          · exact hq
          · exact hin2 it h
        have hlam : lamW Cat (WordNode.dualWord (crossWord ws q inv)) =
            (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws q', false)).length := by
          show _ = Cat.bLam ws q'
          rw [bLam_eq_flat Cat hq, hwq]; rfl
        have hx' : SSpec (Cat.plusProgram ws) x o (portsLenT (Cat.plusProgram ws) (Cat.ports ws c₁) +
            portsLenT (Cat.plusProgram ws) (Cat.ports ws c₂)) p :=
          hx.congr (by rw [portsLenT_items c₁ hin1, portsLenT_items c₂ hin2, ← lamW_append, hw12])
            (fun _ _ => rfl)
        have hs := sspec_placeCup (Cat := Cat) (ws := ws) x (Cat.ports ws c₁) (Cat.ports ws c₂)
          (Cat.flatAddr ws q', false) o p hx'
        refine ih o hr hf' ?_ hin' (hs.congr ?_ fun i _ => ?_)
        · simp only [itemsWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Item.word, hwq, slCupWord, dualWord_dualWord] at htake hdrop ⊢
          rw [htake, hdrop]
        · rw [portsLenT_items c₁ hin1, portsLenT_items c₂ hin2, ← hlam, lamW_cupped, ← hw12, lamW_append]
          omega
        · rw [portsLenT_items c₁ hin1, ← hlam, htake]

end SymPlGH.Paper.Section14Record
