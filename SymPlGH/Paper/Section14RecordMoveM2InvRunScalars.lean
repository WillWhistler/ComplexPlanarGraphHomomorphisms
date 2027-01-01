module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunFaces

/-!
# The fixed scalars after the contraction lie below the contents (Lemma 14.8 on records, proof of Lemma 14.23)

The nodes below a node of the old expressions are still below it after nodes are appended (`below_extend`), more
fuel reaches more nodes (`below_fuel_mono`), and the last cup of the chain on the content of the face of `ra` lies
above that content (`below_cupChain`), and the last cup of the chain on the map of the form above that map
(`below_cupChain₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **The nodes below an old node stay below it** when nodes are appended to the expressions. -/
theorem below_extend {new : List ENode} (hn : r'.exprs = r.exprs ++ new) :
    ∀ (fuel j : ℕ), ∀ x ∈ r.below fuel j, x ∈ r'.below fuel j
  | 0, _, x, hx => by simp [Record.below] at hx
  | fuel + 1, j, x, hx => by
    simp only [Record.below, List.mem_cons, List.mem_flatMap] at hx ⊢
    rcases hx with rfl | ⟨c, hc, hx⟩
    · exact Or.inl rfl
    · right
      by_cases hj : j < r.exprs.length
      · refine ⟨c, ?_, below_extend hn fuel c x hx⟩
        rw [hn, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hj]
        rwa [List.getD_eq_getElem _ _ hj] at hc
      · rw [List.getD_eq_default _ _ (by omega)] at hc
        simp [ENode.refs] at hc

/-- **More fuel reaches more nodes.** -/
theorem below_fuel_mono (r : Record) : ∀ (fuel k j : ℕ), ∀ x ∈ r.below fuel j, x ∈ r.below (fuel + k) j
  | 0, _, _, x, hx => by simp [Record.below] at hx
  | fuel + 1, k, j, x, hx => by
    rw [show fuel + 1 + k = fuel + k + 1 by omega]
    simp only [Record.below, List.mem_cons, List.mem_flatMap] at hx ⊢
    rcases hx with rfl | ⟨c, hc, hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, hc, below_fuel_mono r fuel k c x hx⟩

/-- **The `k`-th cup of the chain on the content lies above the content.** -/
theorem below_cupChain (h : m2Core r d = some r') (F : ℕ) :
    ∀ k, k < (r.m2Pn d).length → ∀ x ∈ r'.below F (r.m2CupFace d).2.2, x ∈ r'.below (F + k + 1) (r.exprs.length + k)
  | 0, hk, x, hx => by
    obtain ⟨hi, he⟩ := m2Core_getElem_first h 0 hk
    simp only [Nat.add_zero] at hi he
    show x ∈ r'.below (F + 1) r.exprs.length
    rw [Record.below.eq_2 r' r.exprs.length F]
    simp only [List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨(r.m2CupFace d).2.2, ?_, hx⟩
    rw [List.getD_eq_getElem _ _ hi, he]
    simp [ENode.refs]
  | k + 1, hk, x, hx => by
    have ih := below_cupChain h F k (by omega) x hx
    obtain ⟨hi, he⟩ := m2Core_getElem_first h (k + 1) hk
    rw [show F + (k + 1) + 1 = F + k + 1 + 1 by omega, Record.below.eq_2 r' (r.exprs.length + (k + 1)) (F + k + 1)]
    simp only [List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨r.exprs.length + k, ?_, ih⟩
    rw [List.getD_eq_getElem _ _ hi, he]
    simp only [ENode.refs, List.mem_singleton]
    simp

/-- **The `k`-th cup of the chain on the map of the form lies above the map.** -/
theorem below_cupChain₂ (h : m2Core r d = some r') (F : ℕ) :
    ∀ k, k < (r.m2Pn d).length → ∀ x ∈ r'.below F (r.m2Form d).map,
      x ∈ r'.below (F + k + 1) (r.exprs.length + (r.m2Pn d).length + k)
  | 0, hk, x, hx => by
    obtain ⟨hi, he⟩ := m2Core_getElem_second h 0 hk
    simp only [Nat.add_zero] at hi he
    show x ∈ r'.below (F + 1) (r.exprs.length + (r.m2Pn d).length)
    rw [Record.below.eq_2 r' (r.exprs.length + (r.m2Pn d).length) F]
    simp only [List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨(r.m2Form d).map, ?_, hx⟩
    rw [List.getD_eq_getElem _ _ hi, he]
    simp [ENode.refs]
  | k + 1, hk, x, hx => by
    have ih := below_cupChain₂ h F k (by omega) x hx
    obtain ⟨hi, he⟩ := m2Core_getElem_second h (k + 1) hk
    rw [show F + (k + 1) + 1 = F + k + 1 + 1 by omega,
      Record.below.eq_2 r' (r.exprs.length + (r.m2Pn d).length + (k + 1)) (F + k + 1)]
    simp only [List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨r.exprs.length + (r.m2Pn d).length + k, ?_, ih⟩
    rw [List.getD_eq_getElem _ _ hi, he]
    simp only [ENode.refs, List.mem_singleton]
    simp

/-- Two members of a list with at most one member of a property, both with it, are equal. -/
theorem eq_of_filter_length_le {F : Type} {l : List F} {P : F → Bool} (h : (l.filter P).length ≤ 1) {a b : F}
    (ha : a ∈ l) (hb : b ∈ l) (hPa : P a = true) (hPb : P b = true) : a = b := by
  have ma : a ∈ l.filter P := List.mem_filter.mpr ⟨ha, hPa⟩
  have mb : b ∈ l.filter P := List.mem_filter.mpr ⟨hb, hPb⟩
  match hl : l.filter P, h with
  | [], _ => rw [hl] at ma; simp at ma
  | [c], _ => rw [hl] at ma mb; simp at ma mb; rw [ma, mb]

end SymPlGH.Paper.Section14Record
