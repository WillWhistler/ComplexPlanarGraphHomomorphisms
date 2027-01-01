module

public import SymPlGH.Paper.Section14RecordMoveWLPFaces

/-!
# The reading of a face by its entries (Lemma 14.23)

The reading of a white face listed by its darts is the list of the entries of its darts, each dart with the dart
before it, against the order of the darts (`Deco.reading_entries`); the reading of the face listed from another dart
is a rotation of it (`flatten_rotate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem zip_cons_dropLast {α β : Type} : ∀ (l : List α) (a : β) (m : List β), l.length ≤ m.length →
    l.zip (a :: m.dropLast) = l.zip (a :: m)
  | [], _, _, _ => rfl
  | _ :: _, _, [], h => by simp at h
  | x :: l, a, b :: m, h => by
    simp only [List.zip_cons_cons, List.cons.injEq, true_and]
    cases m with
    | nil =>
      cases l with
      | nil => rfl
      | cons _ _ => simp at h
    | cons c m =>
      rw [List.dropLast_cons_cons]
      exact zip_cons_dropLast l b (c :: m) (by simp at h ⊢; omega)

theorem rotate_pred_eq {α : Type} {l : List α} {g : α} (hg : l.getLast? = some g) :
    l.rotate (l.length - 1) = g :: l.dropLast := by
  have hne : l ≠ [] := fun h => by simp [h] at hg
  have hl : l.getLast hne = g := by
    rw [List.getLast?_eq_some_getLast hne] at hg; exact Option.some.inj hg
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [hl, List.length_append, List.length_dropLast, List.length_singleton, Nat.add_sub_cancel,
    show l.length - 1 = (l.dropLast).length by simp, List.rotate_append_length_eq]
  simp

theorem Deco.chain_entries {D : Type} (dc : Deco D) :
    ∀ (p : D) (ds : List D), dc.chain p ds = ((ds.zip (p :: ds)).map fun q => dc.entry q.1 q.2).reverse.flatten
  | _, [] => rfl
  | p, w :: ws => by
    simp only [Deco.chain, List.zip_cons_cons, List.map_cons, List.reverse_cons, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [Deco.chain_entries dc w ws]

/-- **The reading of a face is the list of its entries**, against the order of its darts. -/
theorem Deco.reading_entries {D : Type} (dc : Deco D) (ds : List D) :
    dc.reading ds = ((ds.zip (ds.rotate (ds.length - 1))).map fun q => dc.entry q.1 q.2).reverse.flatten := by
  unfold Deco.reading
  cases hg : ds.getLast? with
  | none =>
    have : ds = [] := List.getLast?_eq_none_iff.mp hg
    subst this; rfl
  | some g =>
    show dc.chain g ds = _
    rw [Deco.chain_entries, rotate_pred_eq hg, zip_cons_dropLast ds g ds le_rfl]

/-- **A rotated list of blocks** flattens to the rotation of the flattened list. -/
theorem flatten_rotate {α : Type} (X : List (List α)) (j : ℕ) :
    (X.rotate j).flatten = X.flatten.rotate ((X.take (j % X.length)).flatten.length) := by
  rcases Nat.eq_zero_or_pos X.length with h | h
  · rw [List.length_eq_zero_iff.mp h]; simp
  set k := j % X.length with hk
  rw [← List.rotate_mod X j, ← hk, List.rotate_eq_drop_append_take (Nat.mod_lt _ h).le, List.flatten_append]
  conv_rhs => rw [show X.flatten = (X.take k).flatten ++ (X.drop k).flatten by
    rw [← List.flatten_append, List.take_append_drop]]
  rw [List.rotate_append_length_eq]

theorem zip_rotate_same {α β : Type} (a : List α) (b : List β) (h : a.length = b.length) (j : ℕ) :
    (a.rotate j).zip (b.rotate j) = (a.zip b).rotate j := by
  unfold List.zip
  rw [List.zipWith_rotate_distrib _ _ _ _ h]

/-- **The reading of a face listed from any of its darts** is a rotation of the list of its entries, against the
order of the darts. -/
theorem Deco.reading_rotate_entries {D : Type} (dc : Deco D) (L : List D)
    (X : List (List SymPlGH.Decision.Even.Open.Item))
    (h : (L.zip (L.rotate (L.length - 1))).map (fun q => dc.entry q.1 q.2) = X) (j : ℕ) :
    ∃ t, dc.reading (L.rotate j) = X.reverse.flatten.rotate t := by
  rw [Deco.reading_entries, List.length_rotate, List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate,
    zip_rotate_same _ _ (by simp) j, List.map_rotate, h, List.reverse_rotate, flatten_rotate]
  exact ⟨_, rfl⟩

end SymPlGH.Paper.Section14Record
