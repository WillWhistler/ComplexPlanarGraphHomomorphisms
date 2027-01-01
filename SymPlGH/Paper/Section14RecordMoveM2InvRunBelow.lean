module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunForms
public import SymPlGH.Paper.Section14RecordMoveM2InvRunScalars

/-!
# The nodes below the contents and the maps after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

With enough fuel the nodes below a node do not depend on the fuel (`below_stable`), and the nodes below an old node
after the move are those before it (`below_extend_eq`). Below the `k`-th cup of a chain lie the cups of the chain
down to the first and the nodes below the node it starts on (`below_chain₁`, `below_chain₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **With enough fuel the nodes below a node do not depend on the fuel.** -/
theorem below_stable (R : Record) (hB : R.ExprsBackward) : ∀ (j f₁ f₂ : ℕ), j < f₁ → j < f₂ →
    R.below f₁ j = R.below f₂ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro f₁ f₂ h₁ h₂
    obtain ⟨g₁, rfl⟩ : ∃ g, f₁ = g + 1 := ⟨f₁ - 1, by omega⟩
    obtain ⟨g₂, rfl⟩ : ∃ g, f₂ = g + 1 := ⟨f₂ - 1, by omega⟩
    rw [Record.below.eq_2, Record.below.eq_2]
    congr 1
    refine List.flatMap_congr fun c hc => ?_
    by_cases hj : j < R.exprs.length
    · rw [List.getD_eq_getElem _ _ hj] at hc
      exact ih c (hB j hj c hc) g₁ g₂ (by have := hB j hj c hc; omega) (by have := hB j hj c hc; omega)
    · rw [List.getD_eq_default _ _ (by omega)] at hc
      simp [ENode.refs] at hc

/-- **The nodes below an old node after appending nodes** are those before. -/
theorem below_extend_eq {new : List ENode} (hn : r'.exprs = r.exprs ++ new) (hB : r.ExprsBackward) :
    ∀ (f j : ℕ), j < r.exprs.length → r'.below f j = r.below f j
  | 0, _, _ => rfl
  | f + 1, j, hj => by
    rw [Record.below.eq_2, Record.below.eq_2]
    have e : r'.exprs.getD j (.cup 0) = r.exprs.getD j (.cup 0) := by
      rw [hn, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hj,
        List.getD_eq_getElem _ _ hj]
    rw [e]
    congr 1
    refine List.flatMap_congr fun c hc => ?_
    rw [List.getD_eq_getElem _ _ hj] at hc
    exact below_extend_eq hn hB f c (lt_trans (hB j hj c hc) hj)

/-- The nodes below an old node are old nodes. -/
theorem below_lt_length (R : Record) (hB : R.ExprsBackward) : ∀ (f j : ℕ), j < R.exprs.length → ∀ x ∈ R.below f j,
    x < R.exprs.length
  | 0, _, _, x, hx => by simp [Record.below] at hx
  | f + 1, j, hj, x, hx => by
    rw [Record.below.eq_2, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨c, hc, hx⟩
    · exact hj
    · rw [List.getD_eq_getElem _ _ hj] at hc
      exact below_lt_length R hB f c (lt_trans (hB j hj c hc) hj) x hx

/-- **Below a cup of the chain on the content**: the cups of the chain down to the first, then the nodes below the
content. -/
theorem below_chain₁ (h : m2Core r d = some r') : ∀ k, k < (r.m2Pn d).length → ∀ G,
    r'.below (G + k + 1) (r.exprs.length + k) =
      ((List.range (k + 1)).reverse.map (r.exprs.length + ·)) ++ r'.below G (r.m2CupFace d).2.2
  | 0, hk, G => by
    obtain ⟨hi, he⟩ := m2Core_getElem_first h 0 hk
    simp only [Nat.add_zero] at hi he
    show r'.below (G + 1) r.exprs.length = _
    rw [Record.below.eq_2, List.getD_eq_getElem _ _ hi, he]
    simp [ENode.refs]
  | k + 1, hk, G => by
    have ih := below_chain₁ h k (by omega) G
    obtain ⟨hi, he⟩ := m2Core_getElem_first h (k + 1) hk
    rw [show G + (k + 1) + 1 = G + k + 1 + 1 by omega, Record.below.eq_2, List.getD_eq_getElem _ _ hi, he]
    simp only [ENode.refs, Nat.add_one_ne_zero, ↓reduceIte, show r.exprs.length + (k + 1) - 1 = r.exprs.length + k by
      omega, List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
    simp [List.range_succ]

/-- **Below a cup of the chain on the map of the form**: the cups of the chain down to the first, then the nodes
below the map. -/
theorem below_chain₂ (h : m2Core r d = some r') : ∀ k, k < (r.m2Pn d).length → ∀ G,
    r'.below (G + k + 1) (r.exprs.length + (r.m2Pn d).length + k) =
      ((List.range (k + 1)).reverse.map (r.exprs.length + (r.m2Pn d).length + ·)) ++ r'.below G (r.m2Form d).map
  | 0, hk, G => by
    obtain ⟨hi, he⟩ := m2Core_getElem_second h 0 hk
    simp only [Nat.add_zero] at hi he
    show r'.below (G + 1) (r.exprs.length + (r.m2Pn d).length) = _
    rw [Record.below.eq_2, List.getD_eq_getElem _ _ hi, he]
    simp [ENode.refs]
  | k + 1, hk, G => by
    have ih := below_chain₂ h k (by omega) G
    obtain ⟨hi, he⟩ := m2Core_getElem_second h (k + 1) hk
    rw [show G + (k + 1) + 1 = G + k + 1 + 1 by omega, Record.below.eq_2, List.getD_eq_getElem _ _ hi, he]
    simp only [ENode.refs, Nat.add_one_ne_zero, ↓reduceIte,
      show r.exprs.length + (r.m2Pn d).length + (k + 1) - 1 = r.exprs.length + (r.m2Pn d).length + k by omega,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
    simp [List.range_succ]

end SymPlGH.Paper.Section14Record
