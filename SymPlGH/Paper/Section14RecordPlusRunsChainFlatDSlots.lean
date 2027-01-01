module

public import SymPlGH.Paper.Section14RecordPlusRunsChainFlatD
public import SymPlGH.Paper.Section14RecordPlusRunsChainEndsSpec
public import SymPlGH.Paper.Section14RecordPlusEntryValuesDefs

/-!
# The parents of the flattened nodes of the datum catalogue (Lemma 14.47)

With the flattened program `flatD wl`: a flattened node with a parent that is no decoration has no other parent
(`Record.flatSlots_of_plain`), and a letter of a spelling lies only under its decoration
(`Record.flatSlots_letter_deco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {wl : ℕ → Word}

theorem eq_singleton_of_all {α : Type} {l : List α} {a : α} (hn : l.Nodup) (ha : a ∈ l) (h : ∀ b ∈ l, b = a) :
    l = [a] := by
  cases l with
  | nil => simp at ha
  | cons x rest =>
      have hx := h x (List.mem_cons_self ..)
      subst hx
      cases rest with
      | nil => rfl
      | cons y rest' =>
          have := h y (by simp)
          subst this
          exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hn).1

theorem tws_getD_flatD (hf : ∀ ws, Cat.flat ws = flatD wl ws) {i : ℕ} (hi : i < Cat.n0 r.program) :
    (Record.tws Cat K r).getD i .empty = (flatD wl r.program).getD i .empty := by
  rw [tws_getD_flat Cat K r hi, hf]

theorem childAt_flatD_of_mem (hf : ∀ ws, Cat.flat ws = flatD wl ws) {X : ℕ} {ic : ℕ × ℕ}
    (hic : ic ∈ Record.flatSlots Cat K r X) :
    X < ic.1 ∧ ic.1 < (flatD wl r.program).length ∧ childAt (flatD wl r.program) ic.1 ic.2 = some X := by
  obtain ⟨h1, h2, h3⟩ := mem_flatSlots Cat K r hic
  have := childAt_of_slotOf (K := K) h2 h3
  rw [hf] at this
  refine ⟨h1, ?_, this⟩
  have : Cat.n0 r.program = (flatD wl r.program).length := by
    unfold PlusCatalogue.n0; rw [hf]
  omega

/-- **A flattened node with a parent that is no decoration has no other parent.** -/
theorem Record.flatSlots_of_plain (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws) :
    ∀ X i c, (i, c) ∈ Record.flatSlots Cat K r X → Record.isDecoNode Cat K r i = false →
      Record.flatSlots Cat K r X = [(i, c)] := by
  intro X i c hic hd
  obtain ⟨hXi, hi, hch⟩ := childAt_flatD_of_mem hf hic
  have hi0 : i < Cat.n0 r.program := by unfold PlusCatalogue.n0; rw [hf]; exact hi
  obtain ⟨i₀, hi₀, k', hk', hj, ⟨-, he⟩ | ⟨k, hk, hX, -⟩⟩ := flatD_ref wl r.program hi hch hXi
  · exfalso
    unfold Record.isDecoNode at hd
    rw [tws_getD_flatD hf hi0, he] at hd
    simp at hd
  have htop : ∀ l, flatAddrD wl r.program l ≠ X := by
    intro l hl
    rcases Nat.lt_or_ge l r.program.length with hl' | hl'
    · refine flatAddrD_ne_inner wl r.program hi₀ (x := X) (by omega) ?_ hl' hl
      rw [flatAddrD_eq wl r.program hi₀]; omega
    · rw [flatAddrD_of_ge wl r.program hl'] at hl
      have : 1 ≤ flatBlockStart wl r.program i₀ := by unfold flatBlockStart; omega
      omega
  refine eq_singleton_of_all (flatSlots_nodup X) hic fun jc hjc => ?_
  obtain ⟨hXj, hj', hch'⟩ := childAt_flatD_of_mem hf hjc
  obtain ⟨e1, e2⟩ := flatD_ref_unique wl r.program htop hj' hi hch' hch hXj hXi
  exact Prod.ext e1 e2

/-- **A letter of a spelling lies only under its decoration.** -/
theorem Record.flatSlots_letter_deco (hf : ∀ ws, Cat.flat ws = flatD wl ws) :
    ∀ a i c, Record.isLetterNode Cat K r a = true → (i, c) ∈ Record.flatSlots Cat K r a →
      Record.isDecoNode Cat K r i = true := by
  intro a i c hl hic
  obtain ⟨hai, hi, hch⟩ := childAt_flatD_of_mem hf hic
  have hi0 : i < Cat.n0 r.program := by unfold PlusCatalogue.n0; rw [hf]; exact hi
  have ha0 : a < Cat.n0 r.program := by omega
  have hlet : ∃ c₁ b₁, (flatD wl r.program).getD a .empty = .letter c₁ b₁ := by
    unfold Record.isLetterNode at hl
    rw [tws_getD_flatD hf ha0] at hl
    split at hl
    · rename_i c₁ b₁ h; exact ⟨c₁, b₁, h⟩
    · cases hl
  have he := flatD_ref_letter wl r.program hi hch hai hlet
  unfold Record.isDecoNode
  rw [tws_getD_flatD hf hi0, he]
  simp

end SymPlGH.Paper.Section14Record
