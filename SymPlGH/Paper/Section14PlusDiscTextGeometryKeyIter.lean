module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyListCost

/-! Bounds along the stack traversal that writes detached geometry keys. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (i : ℕ) (s : Bool) (v : DItem)

/-- A bound on the increase from a popped item to each child gives a uniform
bound on the items present at every step up to the given horizon. -/
theorem dStack_bound (n : ℕ) (f : DItem → ℕ) (c : ℕ)
    (h : ∀ k ≤ n, ∀ u ∈ ((Record.dStep Cat K r i s)^[k] ([v], [])).1,
      ∀ z ∈ (Record.dStepItem Cat K r i s u.1 u.2).2, f z ≤ f u + c) :
    ∀ k ≤ n, ∀ z ∈ ((Record.dStep Cat K r i s)^[k] ([v], [])).1, f z ≤ f v + n * c := by
  have aux : ∀ k ≤ n, ∀ z ∈ ((Record.dStep Cat K r i s)^[k] ([v], [])).1, f z ≤ f v + k * c := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      specialize ih (by omega)
      have hstep := h k (by omega)
      rw [Function.iterate_succ_apply']
      generalize (Record.dStep Cat K r i s)^[k] ([v], []) = st at ih hstep ⊢
      rcases st with ⟨(_ | ⟨u, us⟩), ks⟩
      · simp [Record.dStep]
      intro z hz
      change z ∈ (Record.dStepItem Cat K r i s u.1 u.2).2 ++ us at hz
      rw [Nat.succ_mul, ← Nat.add_assoc]
      rcases List.mem_append.mp hz with hz | hz
      · exact (hstep u List.mem_cons_self z hz).trans (Nat.add_le_add_right (ih u List.mem_cons_self) c)
      · exact (ih z (List.mem_cons_of_mem u hz)).trans (Nat.le_add_right _ _)
  intro k hk z hz
  exact (aux k hk z hz).trans (Nat.add_le_add_left (Nat.mul_le_mul_right c hk) _)

/-- Each pop pushes at most two children. -/
theorem dStack_length (k : ℕ) :
    ((Record.dStep Cat K r i s)^[k] ([v], [])).1.length ≤ k + 1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize (Record.dStep Cat K r i s)^[k] ([v], []) = st at ih ⊢
    rcases st with ⟨(_ | ⟨u, us⟩), ks⟩
    · exact Nat.zero_le _
    have h := dChildren_length Cat K r i s u.1 u.2
    simp only [Record.dStep, List.length_append, List.length_cons] at ih ⊢
    omega

/-- The accumulated output grows at most linearly in the number of steps
and the maximum size of one isolated step. -/
theorem dStack_out (n c : ℕ)
    (h : ∀ k ≤ n, ∀ u ∈ ((Record.dStep Cat K r i s)^[k] ([v], [])).1,
      dstB.size (Record.dStep Cat K r i s ([u], [])) ≤ c) :
    ∀ k ≤ n, geomKeysBits.size ((Record.dStep Cat K r i s)^[k] ([v], [])).2 ≤
      10 + n * (100 * (c + 1)) := by
  have aux : ∀ k ≤ n, geomKeysBits.size ((Record.dStep Cat K r i s)^[k] ([v], [])).2 ≤
      10 + k * (100 * (c + 1)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, geomKeysBits, lsize_nil, Nat.zero_mul, Nat.add_zero]
      decide
    | succ k ih =>
      specialize ih (by omega)
      have hstep := h k (by omega)
      rw [Function.iterate_succ_apply', Nat.succ_mul]
      generalize (Record.dStep Cat K r i s)^[k] ([v], []) = st at ih hstep ⊢
      rcases st with ⟨(_ | ⟨u, us⟩), ks⟩
      · exact ih.trans (by omega)
      have hu := hstep u List.mem_cons_self
      have ho := dStep_keys Cat K r i s u us ks
      apply ho.trans
      change geomKeysBits.size ks ≤ _ at ih
      omega
  intro k hk
  exact (aux k hk).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)


end SymPlGH.Paper.Section14Composite
