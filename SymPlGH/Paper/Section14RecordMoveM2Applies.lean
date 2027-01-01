module

public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# Where the contraction applies (Lemma 14.8)

The contraction applies at a dart `d` of a record (`Applies r .contraction d`) when the vertex of `d` has the two
darts `d` and `L d` and its two neighbours are distinct. For an open state enumerated by the dart code of the record,
the dart `z` of the shaded corner of that vertex (`Record.m2z`) is the dart of a move M2 of the state without
protected vertex, at a black corner (`m2At_of_applies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Decision.Even.Open

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : PermutationSystem Dt} {C : S.CheckerboardColouring}
  {c : DartCode} (e : Dt ≃ Fin c.count)
  (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0)
  (hC : ∀ x, C.faceColour x = c.shaded.getD (e x) false)

omit [Fintype Dt] [DecidableEq Dt] in
/-- The iterates of a map of the dart code that reads a permutation are its powers. -/
theorem iterate_read' {f : ℕ → ℕ} {p : Equiv.Perm Dt} (hf : ∀ z, f (e z).val = (e (p z)).val) :
    ∀ (k : ℕ) (z : Dt), f^[k] (e z).val = (e ((p ^ k) z)).val
  | 0, z => rfl
  | k + 1, z => by
      rw [Function.iterate_succ_apply, hf, iterate_read' hf k (p z), pow_succ, Equiv.Perm.mul_apply]

omit [Fintype Dt] [DecidableEq Dt] in
/-- A dart `k ≤ count` steps on lies on the cycle of the code. -/
theorem sameCycle_iterate' {f : ℕ → ℕ} {p : Equiv.Perm Dt} (hf : ∀ z, f (e z).val = (e (p z)).val) (z : Dt)
    {k : ℕ} (hk : k ≤ c.count) : c.SameCycle f (e z).val (e ((p ^ k) z)).val := by
  refine List.any_eq_true.2 ⟨k, List.mem_range.2 (by omega), ?_⟩
  rw [beq_iff_eq, iterate_read' e hf]

include hL in
/-- Two darts on one cycle of the rotation lie on one cycle of the rotation of the code. -/
theorem sameCycle_code_of_left {a b : Dt} (h : S.left.SameCycle a b) : c.SameCycle c.L (e a) (e b) := by
  have hcard : Fintype.card Dt = c.count := by simpa using Fintype.card_congr e
  have hf : ∀ z, c.L (e z).val = (e (S.left z)).val := fun z => (hL z).symm
  by_cases ha : a ∈ S.left.support
  · obtain ⟨i, hi, hab⟩ := h.exists_pow_eq_of_mem_support ha
    have : (S.left.cycleOf a).supportFinset.card ≤ c.count := hcard ▸ Finset.card_le_univ _
    have h' := sameCycle_iterate' e hf a (k := i) (by omega)
    rwa [hab] at h'
  · have hfix : S.left a = a := Equiv.Perm.notMem_support.mp ha
    obtain ⟨i, hab⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix] at hab
    have h' := sameCycle_iterate' e hf a (k := 0) (Nat.zero_le _)
    simpa [← hab] using h'

include hL hR hC in
/-- **The contraction of a record is a move M2 of the state** at the dart of the shaded corner of the vertex, a black
corner of the state. -/
theorem m2At_of_applies {r : Record} (hc : r.graph = c) {d : ℕ} (hA : Applies r .contraction d) :
    ∃ x₀ : Dt, (e x₀).val = r.m2z d ∧ M2At S (fun _ => False) x₀ ∧ C.faceColour (S.left x₀) = true := by
  subst hc
  obtain ⟨hd, hLL, hLd, hsame⟩ := hA
  set d' := e.symm ⟨d, hd⟩ with hd'
  have hed : (e d').val = d := by simp [d']
  have hLe : (e (S.left d')).val = r.graph.L d := by rw [hL, hed]; rfl
  have hLLe : (e (S.left (S.left d'))).val = d := by
    rw [hL, hLe]; exact hLL
  have hLL' : S.left (S.left d') = d' := e.injective (Fin.ext (by rw [hLLe, hed]))
  have hne : d' ≠ S.left d' := fun h => hLd (by rw [← hLe, ← h, hed])
  have two : TwoDartCycle S.left d' := ⟨hne, rfl, hLL'⟩
  have hRe : ∀ x, (e (S.right x)).val = r.graph.R (e x) := hR
  have nsame : ¬ S.left.SameCycle (S.right d') (S.right (S.left d')) := fun h => hsame (by
    have := sameCycle_code_of_left e hL h
    rwa [hRe, hRe, hed, hLe] at this)
  unfold Record.m2z
  split_ifs with hsh
  · refine ⟨d', hed, ⟨two, not_false, nsame⟩, ?_⟩
    rw [hC, hLe]; exact hsh
  · refine ⟨S.left d', hLe, ⟨two.next, not_false, ?_⟩, ?_⟩
    · rw [hLL']; exact fun h => nsame h.symm
    · rw [C.colour_at_next_vertex, hC, hLe]
      simpa [DartCode.shadedAt] using hsh

end SymPlGH.Paper.Section14Record
