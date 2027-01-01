module

public import SymPlGH.Paper.Section14RecordPlusRunsChainFlowCut

/-!
# Facts for the starts of the cut runs (Section 14.10, Lemma 14.47; Lemma 14.23)

* `weightOK_sub`: the difference of two weights that change their sign at the dual letter is one.
* `endSum_pos`: a vanishing sum of values in `C` with a nonzero value in `C` has a positive value in `C`.
* `interior_nbrs`: in a graph in which no vertex has three distinct neighbours, the image of an inner vertex of a path
  without repeated images has its two path neighbours and no other neighbour.
* `first_on_path`: a walk from outside a path to a vertex of it meets the path first at one of its two ends.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner
open Classical

section Weights

variable {P : PlusData} {Cat : PlusCatalogue P}

theorem weightOK_sub {w₁ w₂ : Fin P.R.letters → ℤ} (h₁ : WeightOK Cat w₁) (h₂ : WeightOK Cat w₂) :
    WeightOK Cat (fun ℓ => w₁ ℓ - w₂ ℓ) where
  dual a ha := by simp only [h₁.dual a ha, h₂.dual a ha]; ring
  same a ha b hb h2 hc := by simp only [h₁.same a ha b hb h2 hc, h₂.same a ha b hb h2 hc]

end Weights

section Ints

variable {C : ℕ × ℕ → Prop}

theorem endSum_nonpos : ∀ {L : List ((ℕ × ℕ) × ℤ)}, (∀ e ∈ L, C e.1 → e.2 ≤ 0) → endSum C L ≤ 0
  | [], _ => by simp
  | e :: L, h => by
      rw [endSum_cons]
      have := endSum_nonpos (L := L) fun e' he' => h e' (List.mem_cons_of_mem _ he')
      split_ifs with hc
      · have := h e (List.mem_cons_self ..) hc; omega
      · omega

theorem endSum_neg : ∀ {L : List ((ℕ × ℕ) × ℤ)}, (∀ e ∈ L, C e.1 → e.2 ≤ 0) → (∃ e ∈ L, C e.1 ∧ e.2 < 0) →
    endSum C L < 0
  | [], _, ⟨e, he, _⟩ => by simp at he
  | e :: L, h, ⟨e', he', hc', hv'⟩ => by
      rw [endSum_cons]
      have h0 : ∀ e ∈ L, C e.1 → e.2 ≤ 0 := fun e'' he'' => h e'' (List.mem_cons_of_mem _ he'')
      rcases List.mem_cons.mp he' with rfl | he''
      · rw [if_pos hc']; have := endSum_nonpos h0; omega
      · have := endSum_neg h0 ⟨e', he'', hc', hv'⟩
        split_ifs with hc
        · have := h e (List.mem_cons_self ..) hc; omega
        · omega

/-- **A vanishing sum with a nonzero value has a positive value.** -/
theorem endSum_pos {L : List ((ℕ × ℕ) × ℤ)} (h0 : endSum C L = 0) (hne : ∃ e ∈ L, C e.1 ∧ e.2 ≠ 0) :
    ∃ e ∈ L, C e.1 ∧ 0 < e.2 := by
  by_contra hno
  push_neg at hno
  obtain ⟨e, he, hc, hv⟩ := hne
  have := endSum_neg hno ⟨e, he, hc, lt_of_le_of_ne (hno e he hc) hv⟩
  omega

end Ints

section Paths

variable {α β : Type} (f : α → β) (J : β → β → Prop)

/-- **An inner vertex of a path has no neighbour off its two path neighbours.** -/
theorem interior_nbrs (hdeg : ∀ x y₁ y₂ y₃, J x y₁ → J x y₂ → J x y₃ → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃)
    {l : List α} (hnd : (l.map f).Nodup) (hch : l.IsChain fun a b => J (f a) (f b) ∧ J (f b) (f a)) :
    ∀ (i : ℕ) (hi : i + 2 < l.length) (y : β), J (f l[i + 1]) y → y = f l[i] ∨ y = f l[i + 2] := by
  intro i hi y hy
  have c1 := List.isChain_iff_getElem.mp hch i (by omega)
  have c2 := List.isChain_iff_getElem.mp hch (i + 1) (by omega)
  have hne : f l[i] ≠ f l[i + 2] := by
    intro h
    have := (List.nodup_iff_injective_get.mp hnd)
    have e := @this ⟨i, by simp; omega⟩ ⟨i + 2, by simp; omega⟩ (by simpa using h)
    simp at e
  rcases hdeg _ _ _ _ c1.2 c2.1 hy with h | h | h
  · exact absurd h hne
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- **A walk meets a path first at one of its ends**: the first vertex of the image of the path on a walk that does
not start on it is the image of its first or of its last vertex. -/
theorem first_on_path (hsymm : ∀ x y, J x y → J y x)
    (hdeg : ∀ x y₁ y₂ y₃, J x y₁ → J x y₂ → J x y₃ → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃)
    {l : List α} (hnd : (l.map f).Nodup) (hch : l.IsChain fun a b => J (f a) (f b) ∧ J (f b) (f a))
    {w v : β} (hwv : J w v) (hw : w ∉ l.map f) (hv : v ∈ l.map f) :
    ∃ (h : l ≠ []), v = f (l.head h) ∨ v = f (l.getLast h) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  have hl : l ≠ [] := List.ne_nil_of_mem ha
  refine ⟨hl, ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · left; rw [List.head_eq_getElem]
  rcases Nat.lt_or_ge (k + 1) l.length with hk1 | hk1
  · exfalso
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rcases interior_nbrs f J hdeg hnd hch i (by omega) w (hsymm _ _ hwv) with h | h
    · exact hw (h ▸ List.mem_map_of_mem (List.getElem_mem _))
    · exact hw (h ▸ List.mem_map_of_mem (List.getElem_mem _))
  · right; rw [List.getLast_eq_getElem]; congr 2; omega

end Paths

end SymPlGH.Paper.Section14Record
