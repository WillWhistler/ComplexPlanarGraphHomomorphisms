module

public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The contraction read on the rotated list of darts of a face (Lemma 14.8)

Rotating the list of darts of a face together with its entries (`Record.rotDarts`) keeps the items of every dart and
the keys of the record. When the darts moved to the front are darts that the contraction removes and the face of `ra`
is another face, the contraction gives the same record (`m2Core_rotDarts`): it reads a face only through the
surviving darts in order, the items of each dart and its content.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The list of darts of the face `fi` rotated by `k`**, with its entries. -/
def Record.rotDarts (r : Record) (fi k : ℕ) : Record :=
  { r with faces := r.faces.modify fi fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2) }

theorem rot_idx {n : ℕ} (k m : ℕ) (hm : m < n) : ((m + (n - k % n)) % n + k) % n = m := by
  have hpos : 0 < n := by omega
  rw [Nat.mod_add_mod]
  have ha : k % n < n := Nat.mod_lt _ hpos
  have hk := Nat.mod_add_div k n
  have e : m + (n - k % n) + k = m + n * (k / n + 1) := by
    rw [Nat.mul_succ]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

/-- The items of a dart are those of the rotated face. -/
theorem faceItems_rotate (f : List ℕ × List (List RItem) × ℕ) (hnd : f.1.Nodup)
    (hlen : f.2.1.length = f.1.length) (k i : ℕ) :
    faceItems (f.1.rotate k, f.2.1.rotate k, f.2.2) i = faceItems f i := by
  obtain ⟨l, e, c⟩ := f
  simp only at hnd hlen
  unfold faceItems
  simp only
  by_cases hi : i ∈ l
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hi
    have hpos : 0 < l.length := by omega
    set j := (m + (l.length - k % l.length)) % l.length with hj
    have hjl : j < l.length := Nat.mod_lt _ hpos
    have hjr : j < (l.rotate k).length := by rw [List.length_rotate]; exact hjl
    have hrot : (l.rotate k)[j] = l[m] := by
      rw [List.getElem_rotate]
      congr 1
      exact rot_idx k m hm
    have hnd' : (l.rotate k).Nodup := List.nodup_rotate.mpr hnd
    rw [List.Nodup.idxOf_getElem hnd, ← hrot, List.Nodup.idxOf_getElem hnd']
    have hje : j < (e.rotate k).length := by rw [List.length_rotate, hlen]; exact hjl
    rw [List.getD_eq_getElem _ _ hje, List.getD_eq_getElem _ _ (by omega), List.getElem_rotate]
    congr 1
    rw [hlen]
    exact rot_idx k m hm
  · have hi' : i ∉ l.rotate k := by rwa [List.mem_rotate]
    rw [List.idxOf_eq_length hi, List.idxOf_eq_length hi', List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_rotate, List.length_rotate, hlen]),
      List.getElem?_eq_none (by omega)]

theorem map_modify_of {α β : Type} (l : List α) (i : ℕ) (g : α → α) (φ : α → β) (hi : i < l.length)
    (h : φ (g l[i]) = φ l[i]) : (l.modify i g).map φ = l.map φ := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_map, List.getElem_modify]
  split
  · subst_vars; exact h
  · rfl

theorem find?_modify_of {α : Type} (p : α → Bool) (g : α → α) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), p (g l[i]) = false → p l[i] = false → (l.modify i g).find? p = l.find? p
  | [], _, hi, _, _ => by simp at hi
  | a :: l, 0, _, h₁, h₂ => by
    simp only [List.modify_zero_cons, List.getElem_cons_zero] at h₁ h₂ ⊢
    simp [h₁, h₂]
  | a :: l, i + 1, hi, h₁, h₂ => by
    simp only [List.modify_succ_cons, List.getElem_cons_succ] at h₁ h₂ ⊢
    rw [List.find?_cons, List.find?_cons, find?_modify_of p g l i (by simpa using hi) h₁ h₂]

/-- **Rotating the darts of a face keeps the keys bound of the record.** -/
theorem keyBound_rotDarts (r : Record) (fi k : ℕ) : (r.rotDarts fi k).keyBound = r.keyBound := by
  unfold Record.keyBound Record.usedKeys
  congr 1
  have hp : (r.rtrees.flatMap RTree.keys ++ ((r.rotDarts fi k).faces.flatMap fun f => f.2.1.flatten).map RItem.key).Perm
      (r.rtrees.flatMap RTree.keys ++ (r.faces.flatMap fun f => f.2.1.flatten).map RItem.key) := by
    refine List.Perm.append_left _ (List.Perm.map _ ?_)
    show ((r.faces.modify fi _).flatMap fun f => f.2.1.flatten).Perm _
    by_cases hfi : fi < r.faces.length
    · rw [List.modify_eq_take_cons_drop hfi]
      conv_rhs => rw [← List.take_append_drop fi r.faces, ← List.getElem_cons_drop hfi]
      simp only [List.flatMap_append, List.flatMap_cons]
      exact List.Perm.append_left _ (List.Perm.append_right _ (List.rotate_perm _ _).flatten)
    · rw [List.modify_eq_self (by omega)]
  exact hp.foldr_eq' (f := max) (fun x _ y _ z => max_left_comm y x z) 0

/-- **The contraction reads the rotated list of darts of a face as the list itself**, when the darts moved to the
front are removed by the contraction and the face of `ra` is another face. -/
theorem m2Core_rotDarts (r : Record) (d fi k : ℕ) (hfi : fi < r.faces.length) (hnd : (r.faces[fi]).1.Nodup)
    (hlen : (r.faces[fi]).2.1.length = (r.faces[fi]).1.length) (hk : k ≤ (r.faces[fi]).1.length)
    (hdrop : ∀ i ∈ (r.faces[fi]).1.drop k, r.graph.m2Keep (r.m2z d) i = false)
    (hra : r.m2Ra d ∉ (r.faces[fi]).1) : m2Core (r.rotDarts fi k) d = m2Core r d := by
  have hkb := keyBound_rotDarts r fi k
  have hfilt : ∀ (keep : ℕ → Bool), (∀ i ∈ (r.faces[fi]).1.drop k, keep i = false) →
      ((r.faces[fi]).1.rotate k).filter keep = (r.faces[fi]).1.filter keep := by
    intro keep hkeep
    have h0 : (List.drop k (r.faces[fi]).1).filter keep = [] :=
      List.filter_eq_nil_iff.mpr (fun i hi => by simp [hkeep i hi])
    rw [List.rotate_eq_drop_append_take hk, List.filter_append, h0]
    conv_rhs => rw [← List.take_append_drop k (r.faces[fi]).1, List.filter_append, h0]
    simp
  have e1 : (r.rotDarts fi k).m2z d = r.m2z d := rfl
  have e2 : (r.rotDarts fi k).rerootAt = r.rerootAt := rfl
  have e3 : (r.rotDarts fi k).m2Interval = r.m2Interval := rfl
  have e4 : (r.rotDarts fi k).stretchItems = r.stretchItems := rfl
  have e5 : (r.rotDarts fi k).atVertex = r.atVertex := rfl
  have e6 : (r.rotDarts fi k).stretchOf = r.stretchOf := rfl
  have e7 : (r.rotDarts fi k).faces = r.faces.modify fi fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2) := rfl
  have p1 : (r.rotDarts fi k).graph = r.graph := rfl
  have p2 : (r.rotDarts fi k).program = r.program := rfl
  have p3 : (r.rotDarts fi k).vertexTrees = r.vertexTrees := rfl
  have p4 : (r.rotDarts fi k).exprs = r.exprs := rfl
  have p5 : (r.rotDarts fi k).forms = r.forms := rfl
  have p6 : (r.rotDarts fi k).q = r.q := rfl
  have hra' : r.graph.m2ra (r.m2z d) ∉ (r.faces[fi]).1 := hra
  unfold m2Core
  simp only [hkb, e1, e2, e3, e4, e5, e6, e7, p1, p2, p3, p4, p5, p6]
  rw [find?_modify_of _ _ _ _ hfi (by simpa [List.mem_rotate] using hra') (by simpa using hra')]
  rw [map_modify_of _ _ _ _ hfi ?_]
  simp only [List.mem_rotate, faceItems_rotate _ hnd hlen, hfilt _ hdrop]

end SymPlGH.Paper.Section14Record
