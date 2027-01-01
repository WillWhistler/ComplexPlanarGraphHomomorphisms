module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvKeys

/-!
# The unshaded bigon on records: the darts of the visit (Theorem 14.10, `The diagram`)

On a dart code read from a map the rotation is a permutation of the darts, so `DartCode.Linv` is its inverse on the
darts (`DartCode.FromMap.L_Linv_eq`, `DartCode.FromMap.Linv_L_eq`). The darts before the darts of a face, listed by the
rotated list of its darts, are its darts again, and over all faces they are distinct.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace DartCode.FromMap

variable {c : DartCode} (h : c.FromMap)
include h

/-- **The rotation is onto the darts.** -/
theorem L_onto {y : ℕ} (hy : y < c.count) : ∃ x < c.count, c.L x = y := by
  let f : Fin c.count → Fin c.count := fun x => ⟨c.L x.val, h.L_lt x.val x.isLt⟩
  have hf : Function.Injective f := fun x x' e => Fin.ext (h.L_inj x.val x.isLt x'.val x'.isLt (congrArg Fin.val e))
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hf) ⟨y, hy⟩
  exact ⟨x.val, x.isLt, congrArg Fin.val hx⟩

theorem Linv_spec {y : ℕ} (hy : y < c.count) : c.Linv y < c.count ∧ c.L (c.Linv y) = y := by
  obtain ⟨x, hx, hxy⟩ := h.L_onto hy
  unfold DartCode.Linv
  cases hf : (List.range c.count).find? (fun j => decide (c.L j = y)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hxy) (hf x (List.mem_range.mpr hx))
  | some z =>
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at hp
    exact ⟨List.mem_range.mp hm, hp⟩

theorem Linv_lt_count {y : ℕ} (hy : y < c.count) : c.Linv y < c.count := (h.Linv_spec hy).1

theorem L_Linv_eq {y : ℕ} (hy : y < c.count) : c.L (c.Linv y) = y := (h.Linv_spec hy).2

theorem Linv_L_eq {x : ℕ} (hx : x < c.count) : c.Linv (c.L x) = x :=
  h.L_inj _ (h.Linv_lt_count (h.L_lt x hx)) x hx (h.L_Linv_eq (h.L_lt x hx))

theorem Linv_inj {y y' : ℕ} (hy : y < c.count) (hy' : y' < c.count) (e : c.Linv y = c.Linv y') : y = y' := by
  rw [← h.L_Linv_eq hy, ← h.L_Linv_eq hy', e]

end DartCode.FromMap

/-- The darts before the darts of a list, listed by the rotated list, are the darts of the list. -/
theorem rotate_pred_perm {α : Type} (l : List α) : (l.rotate (l.length - 1)).Perm l := List.rotate_perm _ _

/-- The second components of a zip with a list of the same length. -/
theorem map_snd_zip_eq {α β : Type} : ∀ (l : List α) (m : List β), l.length = m.length → (l.zip m).map Prod.snd = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [List.zip_cons_cons, List.map_cons, map_snd_zip_eq l m (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_fst_zip_eq {α β : Type} : ∀ (l : List α) (m : List β), l.length = m.length → (l.zip m).map Prod.fst = l
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [List.zip_cons_cons, List.map_cons, map_fst_zip_eq l m (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

end SymPlGH.Paper.Section14Record
