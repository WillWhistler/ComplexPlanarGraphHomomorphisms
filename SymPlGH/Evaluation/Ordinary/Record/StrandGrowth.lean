module

public import SymPlGH.Evaluation.Ordinary.Record.StrandStep

/-!
# Growth of the list states

Lemma 17.27: one list step (`CState.stepL`), on every input, adds at most two slots,
one arc and one curve, gives every slot either an identifier already stored, the number of arcs,
or `0`, and adds at most two letters to the stored words (`stepL_growth`). Hence after `k` steps
these quantities are bounded linearly in `k` (`Growth`, `growth_foldl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Strand

variable {m : ℕ}

/-- The number of letters of a list of words. -/
def letters (L : List (List (Letter m) × ZMod 2)) : ℕ := (L.map fun x => x.1.length).sum

/-- The letter count of a concatenation is the sum. -/
theorem letters_append (L L' : List (List (Letter m) × ZMod 2)) :
    letters (L ++ L') = letters L + letters L' := by
  simp [letters]

/-- The letter count after setting an arc. -/
theorem letters_set : ∀ (L : List (List (Letter m) × ZMod 2)) (I : ℕ) (x : List (Letter m) × ZMod 2),
    letters (L.set I x) + (L.getD I ([], 0)).1.length ≤ letters L + x.1.length
  | [], _, _ => by simp [letters]
  | y :: L, 0, x => by simp [letters]; omega
  | y :: L, I + 1, x => by
    have := letters_set L I x
    simp only [List.set_cons_succ, List.getD_cons_succ, letters, List.map_cons, List.sum_cons] at this ⊢
    omega

/-- The entries after setting an entry, in general. -/
theorem getD_set_gen {α : Type} (w : List α) (I b : ℕ) (x z : α) :
    (w.set I x).getD b z = if b = I ∧ I < w.length then x else w.getD b z := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : I = b
  · subst h
    by_cases hl : I < w.length
    · simp [hl]
    · simp [hl]
  · simp [h, Ne.symm h]

/-- Flipping a word preserves its length. -/
theorem length_flipWord (w : List (Letter m)) : (flipWord w).length = w.length := by
  simp [flipWord]

/-- An entry read with a default is a member or the default. -/
theorem mem_getD {α : Type} (w : List α) (j : ℕ) (z : α) : w.getD j z ∈ w ∨ w.getD j z = z := by
  rw [List.getD_eq_getElem?_getD]
  cases h : w[j]? with
  | none => right; rfl
  | some v => left; exact List.mem_of_getElem? h

/-- The members after swapping are members of the list. -/
theorem mem_swapList {α : Type} {w : List α} {i : ℕ} {e : α} (h : e ∈ swapList w i) : e ∈ w := by
  unfold swapList at h
  split at h
  · rename_i x y hx hy
    rcases List.mem_or_eq_of_mem_set h with h1 | h1
    · rcases List.mem_or_eq_of_mem_set h1 with h2 | h2
      · exact h2
      · subst h2; exact List.mem_of_getElem? hy
    · subst h1; exact List.mem_of_getElem? hx
  · exact h

/-- The members after erasing are members of the list. -/
theorem mem_eraseTwo {α : Type} {w : List α} {i : ℕ} {e : α} (h : e ∈ eraseTwo w i) : e ∈ w := by
  rcases List.mem_append.mp h with h1 | h1
  · exact List.mem_of_mem_take h1
  · exact List.mem_of_mem_drop h1

/-- The letter count after a matrix move. -/
theorem mat_letters (A C : List (List (Letter m) × ZMod 2)) (X : ℕ) (w : List (Letter m)) (s : ZMod 2)
    (h : w.length ≤ (A.getD X ([], 0)).1.length + 1) :
    letters (A.set X (w, s)) + letters C ≤ letters A + letters C + 2 := by
  have := letters_set A X (w, s)
  simp only at this
  omega

/-- The letter count after flipping an arc. -/
theorem flip_letters (A C : List (List (Letter m) × ZMod 2)) (X : ℕ) (s : ZMod 2) :
    letters (A.set X (flipWord (A.getD X ([], 0)).1, s)) + letters C ≤ letters A + letters C + 2 :=
  mat_letters A C X _ s (by rw [length_flipWord]; omega)

/-- The letter count after closing an arc. -/
theorem close_letters (A C : List (List (Letter m) × ZMod 2)) (X : ℕ) (W : List (Letter m))
    (b : ZMod 2) (h : W.length ≤ (A.getD X ([], 0)).1.length + 2) :
    letters (A.set X ([], 0)) + letters (C ++ [(W, b)]) ≤ letters A + letters C + 2 := by
  have := letters_set A X ([], 0)
  have hs : letters [(W, b)] = W.length := by simp [letters]
  simp only [List.length_nil, add_zero] at this
  rw [letters_append, hs]
  omega

/-- The letter count after merging two arcs. -/
theorem merge_letters (A C : List (List (Letter m) × ZMod 2)) (I Q : ℕ) (x : List (Letter m) × ZMod 2)
    (h : x.1.length ≤ (A.getD I ([], 0)).1.length + (A.getD Q ([], 0)).1.length + 1)
    (h' : (A.getD I ([], 0)).1.length + (A.getD Q ([], 0)).1.length + 1 ≤ x.1.length) :
    letters ((A.set I x).set Q ([], 0)) + letters C ≤ letters A + letters C + 2 := by
  have hl1 := letters_set A I x
  have hl2 := letters_set (A.set I x) Q ([], 0)
  have hQd : (A.getD Q ([], 0)).1.length ≤ ((A.set I x).getD Q ([], 0)).1.length := by
    rw [getD_set_gen]
    split_ifs with hc
    · rw [hc.1]; omega
    · exact le_refl _
  simp only [List.length_nil, add_zero] at hl2
  omega

/-- The identifier of a slot is stored already, is the number of arcs, or is `0`. -/
def IdOk (c : CState m) (x : ℕ) : Prop := x = 0 ∨ x = c.2.1.length ∨ ∃ e ∈ c.1, x = e.1

/-- The arc identifiers read from the slots are valid. -/
theorem idOk_getD (c : CState m) (j : ℕ) : IdOk c (c.1.getD j (0, 0)).1 := by
  rcases mem_getD c.1 j (0, 0) with h | h
  · exact Or.inr (Or.inr ⟨_, h, rfl⟩)
  · rw [h]; exact Or.inl rfl

/-- **One list step grows the state by bounded amounts.** -/
theorem stepL_growth {d : ℕ} [NeZero d] (c : CState m) (μ : SMove m × ZMod 2) :
    (c.stepL (d := d) μ).1.length ≤ c.1.length + 2 ∧
    (∀ e ∈ (c.stepL (d := d) μ).1, IdOk c e.1) ∧
    (c.stepL (d := d) μ).2.1.length ≤ c.2.1.length + 1 ∧
    letters (c.stepL (d := d) μ).2.1 + letters (c.stepL (d := d) μ).2.2.1 ≤
      letters c.2.1 + letters c.2.2.1 + 2 ∧
    (c.stepL (d := d) μ).2.2.1.length ≤ c.2.2.1.length + 1 := by
  obtain ⟨S, A, C, κ⟩ := c
  obtain ⟨mv, sA⟩ := μ
  cases mv with
  | cross i =>
    by_cases hq : partnerOf S i = i + 1
    · have hq' : (CState.view (S, A, C, κ)).partner i = i + 1 := hq
      simp only [CState.stepL, hq', ↓reduceIte]
      refine ⟨by simp [length_swapList], fun e he => ?_, by simp, flip_letters A C _ _, Nat.le_succ _⟩
      · rcases List.mem_or_eq_of_mem_set he with h1 | h1
        · exact Or.inr (Or.inr ⟨e, mem_swapList h1, rfl⟩)
        · subst h1; exact idOk_getD (S, A, C, κ) (i + 1)
    · have hq' : ¬ (CState.view (S, A, C, κ)).partner i = i + 1 := hq
      simp only [CState.stepL, hq', ↓reduceIte]
      refine ⟨by simp [length_swapList], fun e he => Or.inr (Or.inr ⟨e, mem_swapList he, rfl⟩),
        by simp, by omega, Nat.le_succ _⟩
  | mat i a =>
    simp only [CState.stepL]
    refine ⟨by simp, fun e he => ?_, by simp, ?_, Nat.le_succ _⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp he
      by_cases h0 : k = i
      · simp only [h0, ↓reduceIte]; exact Or.inr (Or.inr ⟨_, List.getElem_mem _, rfl⟩)
      · simp only [h0, ↓reduceIte]; exact Or.inr (Or.inr ⟨_, List.getElem_mem _, rfl⟩)
    · refine mat_letters A C _ _ _ ?_
      by_cases h : i < partnerOf S i <;> simp [CState.view, h]
  | cup i a =>
    simp only [CState.stepL]
    refine ⟨by simp; omega, fun e he => ?_, by simp, by simp [letters]; omega,
      Nat.le_succ _⟩
    rcases List.mem_append.mp he with h1 | h1
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h1
      exact Or.inr (Or.inr ⟨e', List.mem_of_mem_take he', rfl⟩)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · subst h2; exact Or.inr (Or.inl rfl)
      · rcases List.mem_cons.mp h2 with h3 | h3
        · subst h3; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨e, List.mem_of_mem_drop h3, rfl⟩)
  | cap i a =>
    by_cases hq : partnerOf S i = i + 1
    · have hq' : (CState.view (S, A, C, κ)).partner i = i + 1 := hq
      simp only [CState.stepL, hq', ↓reduceIte]
      refine ⟨by simp [eraseTwo]; omega, fun e he => ?_, by simp, ?_, by simp⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp he
        exact Or.inr (Or.inr ⟨_, mem_eraseTwo (List.getElem_mem hk), rfl⟩)
      · refine close_letters A C _ _ _ ?_
        unfold SymState.closeWord
        split_ifs <;> simp [CState.view]
    · have hq' : ¬ (CState.view (S, A, C, κ)).partner i = i + 1 := hq
      simp only [CState.stepL, hq', ↓reduceIte]
      set I := (S.getD i (0, 0)).1 with hI
      set Q := (S.getD (i + 1) (0, 0)).1 with hQ
      set v := CState.view (S, A, C, κ) with hv
      set Cw := v.wordQ i ++ some (a, false) :: v.wordP i with hCw
      set x : List (Letter m) × ZMod 2 :=
        (if v.partner i < v.partner (i + 1) then Cw else flipWord Cw, v.shift I + sA + v.shift Q) with hx
      have hxl : x.1.length = (A.getD I ([], 0)).1.length + (A.getD Q ([], 0)).1.length + 1 := by
        have h1 : (v.wordP i).length = (A.getD I ([], 0)).1.length := by
          simp only [hv, SymState.wordP, CState.view]; split_ifs <;> simp [length_flipWord, hI]
        have h2 : (v.wordQ i).length = (A.getD Q ([], 0)).1.length := by
          simp only [hv, SymState.wordQ, CState.view]; split_ifs <;> simp [length_flipWord, hQ]
        simp only [hx]
        split_ifs <;> simp [hCw, length_flipWord, h1, h2] <;> omega
      refine ⟨by simp [eraseTwo]; omega, fun e he => ?_, by simp,
        merge_letters A C I Q x hxl.le hxl.ge, Nat.le_succ _⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp he
      rcases Classical.em (k = del2 i (v.partner (i + 1))) with hkb | hkb
      · simp only [hkb, ↓reduceIte]
        exact idOk_getD (S, A, C, κ) i
      · simp only [hkb, ↓reduceIte]
        exact Or.inr (Or.inr ⟨_, mem_eraseTwo (List.getElem_mem hk), rfl⟩)

/-- The bounds after `k` list steps from `c₀`. -/
structure Growth (c₀ : CState m) (k : ℕ) (c : CState m) : Prop where
  slots : c.1.length ≤ c₀.1.length + 2 * k
  ids : ∀ e ∈ c.1, e.1 ≤ (c₀.1.map Prod.fst).sum + c₀.2.1.length + k
  arcs : c.2.1.length ≤ c₀.2.1.length + k
  letters : letters c.2.1 + letters c.2.2.1 ≤ letters c₀.2.1 + letters c₀.2.2.1 + 2 * k
  curves : c.2.2.1.length ≤ c₀.2.2.1.length + k

/-- Every element of a list of naturals is at most its sum. -/
theorem le_sum_of_mem {L : List ℕ} {x : ℕ} (h : x ∈ L) : x ≤ L.sum :=
  List.le_sum_of_mem h

/-- Every state grows from itself in zero steps. -/
theorem growth_zero (c₀ : CState m) : Growth c₀ 0 c₀ :=
  ⟨by omega, fun e he => by
    have := le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩ : e.1 ∈ c₀.1.map Prod.fst); omega,
    by omega, by omega, by omega⟩

/-- One list step grows the state boundedly. -/
theorem growth_step {d : ℕ} [NeZero d] {c₀ c : CState m} {k : ℕ} (h : Growth c₀ k c)
    (μ : SMove m × ZMod 2) : Growth c₀ (k + 1) (c.stepL (d := d) μ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := stepL_growth (d := d) c μ
  refine ⟨by have := h.slots; omega, fun e he => ?_, by have := h.arcs; omega,
    by have := h.letters; omega, by have := h.curves; omega⟩
  rcases h2 e he with h6 | h6 | ⟨e', he', h6⟩
  · omega
  · have := h.arcs; omega
  · have := h.ids e' he'; omega

/-- **The bounds after a run of list steps.** -/
theorem growth_foldl {d : ℕ} [NeZero d] (c₀ : CState m) :
    ∀ (ms : List (SMove m × ZMod 2)) (c : CState m) (k : ℕ), Growth c₀ k c →
      Growth c₀ (k + ms.length) (ms.foldl (fun c μ => c.stepL (d := d) μ) c)
  | [], _, _, h => h
  | μ :: ms, c, k, h => by
    have := growth_foldl (d := d) c₀ ms _ _ (growth_step (d := d) h μ)
    simp only [List.foldl_cons, List.length_cons]
    rwa [show k + (ms.length + 1) = k + 1 + ms.length by omega]

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
