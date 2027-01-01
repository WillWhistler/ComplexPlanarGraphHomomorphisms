module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitDefs
public import SymPlGH.Paper.Section14RecordMoveWBDarts

/-!
# The unshaded bigon on records: the face `F₁` on the dart code (Theorem 14.10, `The diagram`)

The face `F₁` of the record (`WBVisitKeys.host`, the cycle of the face walk `F` from the dart across the edge of the
root corner) is, dart by dart, the host of the visit listed by the state from the same dart (`cycleFrom_eq_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- The entries of a cycle list are the powers of the permutation at its first entry. -/
theorem IsCycleList.getElem_pow {D : Type} {p : Equiv.Perm D} {l : List D} (h : IsCycleList p l) (k : ℕ)
    (hk : k < l.length) : l[k] = (p ^ k) (l[0]'h.length_pos) := by
  rw [h.getElem_add 0 h.length_pos k]
  simp [Nat.mod_eq_of_lt hk]

/-- **The cycle of `F` through the image of the first entry of a cycle list** of a permutation that the enumeration
carries to `F` is the image of the list. -/
theorem cycleFrom_eq_map {D : Type} {m : ℕ} (e : D ≃ Fin m) (p : Equiv.Perm D) (F : ℕ → ℕ)
    (hF : ∀ x, (e (p x)).val = F (e x)) {l : List D} (h : IsCycleList p l) {n : ℕ} (hn : l.length ≤ n) :
    cycleFrom F (e (l[0]'h.length_pos)).val n = l.map fun x => (e x).val := by
  set x₀ := l[0]'h.length_pos with hx₀
  have hpow : ∀ k, F^[k] (e x₀).val = (e ((p ^ k) x₀)).val := fun k => (enum_pow e p F hF k x₀).symm
  have hlen := h.length_pos
  -- the period is the length
  have hper : cyclePeriod F (e x₀).val n = l.length := by
    unfold cyclePeriod
    have hfind : (List.range n).find? (fun k => F^[k + 1] (e x₀).val == (e x₀).val) = some (l.length - 1) := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨?_, l.length - 1, by simp; omega, by simp, fun j hj => ?_⟩
      · simp only [beq_iff_eq, hpow]
        rw [Nat.sub_add_cancel hlen]
        have := h.getElem_add 0 hlen l.length
        simp only [Nat.zero_add, Nat.mod_self] at this
        rw [this]
      · simp only [List.getElem_range, beq_iff_eq, hpow, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
        intro heq
        have hj' : j + 1 < l.length := by omega
        have e₁ := e.injective (Fin.ext heq)
        rw [← IsCycleList.getElem_pow h (j + 1) hj'] at e₁
        have := (List.Nodup.getElem_inj_iff h.nodup).mp e₁
        omega
    rw [hfind]
    simp only [Option.map_some, Option.getD_some]
    omega
  unfold cycleFrom
  rw [hper]
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp only [List.getElem_map, List.getElem_range, hpow]
  rw [IsCycleList.getElem_pow h k (by simpa using h₂)]

end SymPlGH.Paper.Section14Record
