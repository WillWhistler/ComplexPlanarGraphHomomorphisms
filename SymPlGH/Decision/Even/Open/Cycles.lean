module

public import SymPlGH.Decision.Even.Open.Names
public import SymPlGH.Decision.Even.PlaneMaps

/-!
# Listed cycles, rotations and the pull-back of lists

The vertices and faces of an open state are listed explicitly by their darts. This file has the generic tools:

* `IsCycleList p l`: the list `l` lists one cycle of the permutation `p` in order;
* rotations: a rotated cycle list is a cycle list (`IsCycleList.rotate`), the trace of a matrix product is invariant
  under rotation (`trace_prod_rotate`), and a plane map stays plane when its word is rotated
  (`planeMaps_rotate_mem`);
* `split_unique`: a list splits at most one way at an element occurring once;
* `pullList`: the darts of a list that survive an embedding, read in the smaller type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Listed cycles -/

/-- **The list `l` lists one cycle of `p` in order**: it is nonempty, without repetition, and `p` moves each entry to
the next one, the last to the first. -/
def IsCycleList {D : Type} (p : Equiv.Perm D) (l : List D) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ ∀ (i : ℕ) (h : i < l.length),
    p (l[i]) = l[(i + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil (by rintro rfl; simp at h)))

namespace IsCycleList

variable {D : Type} {p : Equiv.Perm D} {l : List D}

/-- A cycle list is nonempty. -/
theorem ne_nil (h : IsCycleList p l) : l ≠ [] := h.1

/-- A cycle list has no duplicates. -/
theorem nodup (h : IsCycleList p l) : l.Nodup := h.2.1

/-- A cycle list has positive length. -/
theorem length_pos (h : IsCycleList p l) : 0 < l.length := List.length_pos_of_ne_nil h.1

/-- The image of an entry is an entry. -/
theorem apply_mem (h : IsCycleList p l) {d : D} (hd : d ∈ l) : p d ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [h.2.2 i hi]
  exact List.getElem_mem _

/-- The modular successor of a modular sum. -/
theorem mod_succ_add (i k n : ℕ) : ((i + k) % n + 1) % n = (i + (k + 1)) % n := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- The entry `i + k` is the `k`-th power of `p` at the entry `i`. -/
theorem getElem_add (h : IsCycleList p l) (i : ℕ) (hi : i < l.length) :
    ∀ k : ℕ, (p ^ k) (l[i]) = l[(i + k) % l.length]'(Nat.mod_lt _ h.length_pos)
  | 0 => by simp [Nat.mod_eq_of_lt hi]
  | k + 1 => by
      rw [pow_succ', Equiv.Perm.mul_apply, getElem_add h i hi k, h.2.2 _ (Nat.mod_lt _ h.length_pos)]
      simp only [mod_succ_add]

/-- The inverse of `p` maps the list into itself: `p` permutes the finite set of its entries. -/
theorem inv_apply_mem (h : IsCycleList p l) {d : D} (hd : d ∈ l) : p⁻¹ d ∈ l := by
  classical
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := l.toFinset) (t := l.toFinset) (fun x _ => p x)
    (fun x hx => List.mem_toFinset.mpr (h.apply_mem (List.mem_toFinset.mp hx)))
    (fun a b _ _ hab => p.injective hab) le_rfl
  obtain ⟨x, hx, hpx⟩ := hsurj d (List.mem_toFinset.mpr hd)
  have e : p⁻¹ d = x := by rw [hpx]; simp
  rw [e]
  exact List.mem_toFinset.mp hx

/-- Every point in the cycle of an entry is an entry. -/
theorem mem_of_sameCycle (h : IsCycleList p l) {d e : D} (hd : d ∈ l) (he : p.SameCycle d e) : e ∈ l := by
  obtain ⟨n, rfl⟩ := he
  suffices key : ∀ (n : ℤ), ∀ x ∈ l, (p ^ n) x ∈ l from key n d hd
  intro n
  induction n using Int.induction_on with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
      intro x hx
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact ih _ (h.apply_mem hx)
  | pred k ih =>
      intro x hx
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      exact ih _ (h.inv_apply_mem hx)

/-- Two entries of a cycle list are in one cycle. -/
theorem sameCycle_of_mem (h : IsCycleList p l) {d e : D} (hd : d ∈ l) (he : e ∈ l) : p.SameCycle d e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  refine ⟨((j + l.length - i : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast, h.getElem_add i hi]
  simp only [show i + (j + l.length - i) = j + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- **A cycle list holds exactly the cycle of any of its entries.** -/
theorem mem_iff (h : IsCycleList p l) {d : D} (hd : d ∈ l) (e : D) : e ∈ l ↔ p.SameCycle d e :=
  ⟨h.sameCycle_of_mem hd, h.mem_of_sameCycle hd⟩

/-- **A rotated cycle list is a cycle list.** -/
theorem rotate (h : IsCycleList p l) (k : ℕ) : IsCycleList p (l.rotate k) := by
  refine ⟨by simpa using h.1, List.nodup_rotate.mpr h.2.1, fun i hi => ?_⟩
  have hl : (l.rotate k).length = l.length := List.length_rotate _ _
  have hlen := h.length_pos
  rw [List.getElem_rotate, List.getElem_rotate, h.2.2 _ (Nat.mod_lt _ hlen)]
  simp only [hl]
  have e : ((i + k) % l.length + 1) % l.length = ((i + 1) % l.length + k) % l.length := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  simp only [e]

end IsCycleList

/-! ### Rotations -/

/-- **The trace of a matrix product is invariant under rotation of the factors.** -/
theorem trace_prod_rotate {n : ℕ} (l : List (Matrix (Fin n) (Fin n) ℂ)) (k : ℕ) :
    Matrix.trace (l.rotate k).prod = Matrix.trace l.prod := by
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append, Matrix.trace_mul_comm, ← List.prod_append,
    List.take_append_drop]

/-- The trace of a mapped product is invariant under rotation of the list. -/
theorem trace_map_prod_rotate {α : Type} {n : ℕ} (f : α → Matrix (Fin n) (Fin n) ℂ) (l : List α) (k : ℕ) :
    Matrix.trace ((l.rotate k).map f).prod = Matrix.trace (l.map f).prod := by
  rw [List.map_rotate, trace_prod_rotate]

/-! ### Splitting at an element occurring once -/

/-- **A list splits at most one way at an element that the two first parts avoid.** -/
theorem split_unique {α : Type} {x : α} :
    ∀ {P Q P' Q' : List α}, P ++ x :: Q = P' ++ x :: Q' → x ∉ P → x ∉ P' → P = P' ∧ Q = Q'
  | [], Q, [], Q', h, _, _ => by simpa using h
  | [], Q, y :: P', Q', h, _, h' => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h'
  | y :: P, Q, [], Q', h, hP, _ => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hP
  | y :: P, Q, z :: P', Q', h, hP, hP' => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨e₁, e₂⟩ := split_unique h (fun m => hP (List.mem_cons_of_mem _ m))
        (fun m => hP' (List.mem_cons_of_mem _ m))
      exact ⟨by rw [e₁], e₂⟩

/-! ### Pulling lists back along an embedding -/

/-- **The entries of a list that lie in the image of an embedding**, read in the source. -/
def pullList {E D : Type} (f : E ↪ D) (l : List D) : List E := l.filterMap (Function.partialInv f)

/-- The partial inverse of an embedding sends `f e` to `e`. -/
theorem partialInv_apply {E D : Type} (f : E ↪ D) (e : E) : Function.partialInv f (f e) = some e :=
  Function.partialInv_left f.injective e

/-- The partial inverse of an embedding is undefined off its image. -/
theorem partialInv_eq_none {E D : Type} (f : E ↪ D) {d : D} (h : ∀ e, f e ≠ d) : Function.partialInv f d = none := by
  unfold Function.partialInv
  split_ifs with hh
  · obtain ⟨e, he⟩ := hh
    exact absurd he (h e)
  · rfl

/-- Pulling back `f e :: l` gives `e` followed by the pullback of `l`. -/
theorem pullList_cons_image {E D : Type} (f : E ↪ D) (e : E) (l : List D) :
    pullList f (f e :: l) = e :: pullList f l := by
  simp [pullList, partialInv_apply]

/-- Pulling back `d :: l`, with `d` off the image, gives the pullback of `l`. -/
theorem pullList_cons_out {E D : Type} (f : E ↪ D) {d : D} (h : ∀ e, f e ≠ d) (l : List D) :
    pullList f (d :: l) = pullList f l := by
  simp [pullList, partialInv_eq_none f h]

/-- Pulling back a concatenation is concatenating the pullbacks. -/
theorem pullList_append {E D : Type} (f : E ↪ D) (l l' : List D) :
    pullList f (l ++ l') = pullList f l ++ pullList f l' := by
  simp [pullList, List.filterMap_append]

/-- Pulling back the image of a list along an embedding gives the list. -/
theorem pullList_map {E D : Type} (f : E ↪ D) (l : List E) : pullList f (l.map f) = l := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, pullList_cons_image, ih]

end SymPlGH.Decision.Even.Open
