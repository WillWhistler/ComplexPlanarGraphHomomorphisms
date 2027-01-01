module

public import SymPlGH.Decision.Even.Open.Cycles
public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbedding

/-!
# Cycle lists after a first return

Section 14 and Lemma 14.5: a move of the open reduction removes darts, and on the surviving darts
the rotation (or the face walk) is the first return of the old one. The lists of the vertices and faces of the state
then restrict: a cycle list of `p`, read on the surviving darts (`pullList`), is a cycle list of the first return of
`p` (`IsCycleList.pull_firstReturn`), as long as some dart of the cycle survives. The inverse of a first return is the
first return of the inverse (`firstReturn_inv`), so the lists of vertices, which are cycle lists of the inverse
rotation, restrict in the same way.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source.Permutation Equiv Equiv.Perm

/-- **The inverse of a first return is the first return of the inverse.** -/
theorem firstReturn_inv {α β : Type*} {p : Perm α} {r : Perm β} {emb : β → α}
    (h : FirstReturnOnEmbedding p r emb) : FirstReturnOnEmbedding p⁻¹ r⁻¹ emb := by
  intro z
  obtain ⟨len, pos, hit, miss⟩ := h (r⁻¹ z)
  have hz : r (r⁻¹ z) = z := by simp
  rw [hz] at hit
  refine ⟨len, pos, ?_, fun s spos slt o ho => miss (len - s) (by omega) (by omega) o ?_⟩
  · rw [← hit, inv_pow]
    simp
  · have split : (p ^ len) (emb (r⁻¹ z)) = (p ^ s) ((p ^ (len - s)) (emb (r⁻¹ z))) := by
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' slt.le]
    rw [hit] at split
    rw [← ho, inv_pow, split]
    simp

/-- A first return is determined by any return whose intermediate points avoid the embedding. -/
theorem firstReturn_eq_of_return {α β : Type*} {p : Perm α} {r : Perm β} {emb : β → α}
    (inj : Function.Injective emb) (h : FirstReturnOnEmbedding p r emb) {w w' : β} {m : ℕ} (pos : 0 < m)
    (hit : (p ^ m) (emb w) = emb w') (miss : ∀ j, 0 < j → j < m → ∀ o, (p ^ j) (emb w) ≠ emb o) :
    r w = w' := by
  obtain ⟨k, kpos, ret, avoid⟩ := h w
  rcases lt_trichotomy k m with lt | rfl | gt
  · exact absurd ret (miss k kpos lt _)
  · exact inj (ret.symm.trans hit)
  · exact absurd hit (avoid m pos gt _)

/-! ### Pulling lists back -/

section Pull

variable {D E : Type} (f : E ↪ D)

/-- An element lies in the pullback of a list exactly when its image lies in the list. -/
theorem mem_pullList {l : List D} {e : E} : e ∈ pullList f l ↔ f e ∈ l := by
  unfold pullList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, he⟩
    rw [f.injective.isPartialInv e x] at he
    rw [he]
    exact hx
  · intro h
    exact ⟨f e, h, partialInv_apply f e⟩

/-- The pullback of a list without duplicates has no duplicates. -/
theorem pullList_nodup {l : List D} (h : l.Nodup) : (pullList f l).Nodup := by
  refine List.Nodup.filterMap (fun a a' b ha ha' => ?_) h
  rw [Option.mem_def, f.injective.isPartialInv b a] at ha
  rw [Option.mem_def, f.injective.isPartialInv b a'] at ha'
  exact ha.symm.trans ha'

/-- The pullback of a list is empty exactly when no member is an image. -/
theorem pullList_eq_nil_iff {l : List D} : pullList f l = [] ↔ ∀ x ∈ l, ∀ e, f e ≠ x := by
  unfold pullList
  rw [List.filterMap_eq_nil_iff]
  constructor
  · intro h x hx e he
    have none := h x hx
    rw [← he, partialInv_apply] at none
    simp at none
  · intro h x hx
    exact partialInv_eq_none f (h x hx)

/-- A pulled list starting with `m` comes from a list with no surviving dart before `f m`. -/
theorem pullList_eq_cons {l : List D} {m : E} {tl : List E} (h : pullList f l = m :: tl) :
    ∃ pre post, l = pre ++ f m :: post ∧ pullList f pre = [] ∧ pullList f post = tl := by
  induction l with
  | nil => exact absurd h (by simp [pullList])
  | cons x l ih =>
    by_cases hx : ∃ e, f e = x
    · obtain ⟨e, rfl⟩ := hx
      rw [pullList_cons_image] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨[], l, rfl, rfl, rfl⟩
    · have away : ∀ e, f e ≠ x := fun e he => hx ⟨e, he⟩
      rw [pullList_cons_out f away] at h
      obtain ⟨pre, post, rfl, hpre, hpost⟩ := ih h
      exact ⟨x :: pre, post, rfl, by rw [pullList_cons_out f away, hpre], hpost⟩

/-- Pulling back commutes with rotation. -/
theorem pullList_rotate {l : List D} {i : ℕ} (hi : i ≤ l.length) :
    pullList f (l.rotate i) = (pullList f l).rotate (pullList f (l.take i)).length := by
  have whole : pullList f l = pullList f (l.take i) ++ pullList f (l.drop i) := by
    rw [← pullList_append, List.take_append_drop]
  rw [List.rotate_eq_drop_append_take hi, pullList_append, whole, List.rotate_append_length_eq]

end Pull

/-- At a cycle list starting at `x`, the `s`-th power of `p` reads the `s`-th entry. -/
theorem IsCycleList.pow_head {D : Type} {p : Perm D} {x : D} {rest : List D} (h : IsCycleList p (x :: rest))
    (s : ℕ) (hs : s < (x :: rest).length) : (p ^ s) x = (x :: rest)[s] := by
  have read := h.getElem_add 0 (by simp) s
  simp only [Nat.zero_add, Nat.mod_eq_of_lt hs, List.getElem_cons_zero] at read
  exact read

/-- **A cycle list read after a first return is a cycle list**: if `p'` is the first return of `p` on the image of
`f`, the surviving darts of a cycle list of `p`, in order, list a cycle of `p'`. -/
theorem IsCycleList.pull_firstReturn {D E : Type} {f : E ↪ D} {p : Perm D} {p' : Perm E} {L : List D}
    (h : IsCycleList p L) (ret : FirstReturnOnEmbedding p p' f) (ne : pullList f L ≠ []) :
    IsCycleList p' (pullList f L) := by
  refine ⟨ne, pullList_nodup f h.nodup, ?_⟩
  intro j hj
  have hk : 0 < (pullList f L).length := List.length_pos_of_ne_nil ne
  have memL : f (pullList f L)[j] ∈ L := (mem_pullList f).mp (List.getElem_mem hj)
  obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem memL
  have h' : IsCycleList p (L.rotate i) := h.rotate i
  obtain ⟨x, tail, hxt⟩ := List.exists_cons_of_ne_nil h'.ne_nil
  have hx : x = f (pullList f L)[j] := by
    have first : (L.rotate i)[0]? = L[i]? := by
      rw [List.getElem?_rotate (by exact h.length_pos)]
      simp [Nat.mod_eq_of_lt hi]
    rw [hxt, List.getElem?_cons_zero, List.getElem?_eq_getElem hi, hLi] at first
    exact Option.some.inj first
  rw [hxt] at h'
  -- the pulled rotated list
  have rot : pullList f (L.rotate i) = (pullList f L).rotate (pullList f (L.take i)).length :=
    pullList_rotate f hi.le
  rw [hxt, hx, pullList_cons_image] at rot
  set c := (pullList f (L.take i)).length with hc
  have cj : c % (pullList f L).length = j := by
    have read := congrArg (fun l : List E => l[0]?) rot
    simp only [List.getElem?_cons_zero] at read
    rw [List.getElem?_rotate hk, Nat.zero_add, List.getElem?_eq_getElem (Nat.mod_lt _ hk)] at read
    exact ((List.Nodup.getElem_inj_iff (pullList_nodup f h.nodup)).mp (Option.some.inj read)).symm
  -- read the successor through the rotated list
  suffices goal : (pullList f L)[(j + 1) % (pullList f L).length]? = some (p' (pullList f L)[j]) by
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hk)] at goal
    exact (Option.some.inj goal).symm
  have idx : (j + 1) % (pullList f L).length = (1 % (pullList f L).length + c) % (pullList f L).length := by
    rw [← cj, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_comm]
  rw [idx, ← List.getElem?_rotate (Nat.mod_lt _ hk), ← rot]
  -- the first return of the head of the rotated list
  have hlen : (x :: tail).length = L.length := by rw [← hxt, List.length_rotate]
  rcases hpt : pullList f tail with _ | ⟨m₁, tl⟩
  · have one : (pullList f L).length = 1 := by
      have := congrArg List.length rot
      rw [List.length_rotate, hpt] at this
      simpa using this.symm
    rw [one, Nat.mod_self, List.getElem?_cons_zero]
    congr 1
    symm
    apply firstReturn_eq_of_return f.injective ret (m := (x :: tail).length) (by simp)
    · have read := h'.getElem_add 0 (by simp) (x :: tail).length
      simp only [Nat.zero_add, Nat.mod_self, List.getElem_cons_zero] at read
      rw [← hx]
      exact read
    · intro s spos slt o ho
      rw [← hx, h'.pow_head s slt] at ho
      have mem : (x :: tail)[s] ∈ tail := by
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        simp only [List.getElem_cons_succ]
        exact List.getElem_mem _
      exact ((pullList_eq_nil_iff f).mp hpt _ mem) o ho.symm
  · obtain ⟨pre, post, htail, hpre, hpost⟩ := pullList_eq_cons f hpt
    have two : 1 < (pullList f L).length := by
      have := congrArg List.length rot
      rw [List.length_rotate, hpt] at this
      simp at this
      omega
    rw [Nat.mod_eq_of_lt two, List.getElem?_cons_succ, List.getElem?_cons_zero]
    congr 1
    symm
    have preLen : pre.length + 1 < (x :: tail).length := by
      rw [htail]
      simp
    apply firstReturn_eq_of_return f.injective ret (m := pre.length + 1) (by omega)
    · rw [← hx, h'.pow_head _ preLen]
      simp [htail]
    · intro s spos slt o ho
      rw [← hx, h'.pow_head s (by omega)] at ho
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      have mem : (x :: tail)[t + 1]'(by omega) ∈ pre := by
        simp only [List.getElem_cons_succ, htail]
        rw [List.getElem_append_left (by omega)]
        exact List.getElem_mem _
      exact ((pullList_eq_nil_iff f).mp hpre _ mem) o ho.symm

/-- A cycle list of `p` is one of every permutation agreeing with `p` on its entries. -/
theorem IsCycleList.of_agree {D : Type} {p q : Perm D} {L : List D} (h : IsCycleList p L)
    (agree : ∀ y ∈ L, q y = p y) : IsCycleList q L :=
  ⟨h.1, h.2.1, fun i hi => by rw [agree _ (List.getElem_mem hi)]; exact h.2.2 i hi⟩

/-- **An untouched cycle list after a first return**: a cycle list of `p` on which `q` agrees with `p` restricts to a
cycle list of the first return of `q`. -/
theorem IsCycleList.pull_untouched {D E : Type} {f : E ↪ D} {p q : Perm D} {p' : Perm E} {L : List D}
    (h : IsCycleList p L) (agree : ∀ y ∈ L, q y = p y) (ret : FirstReturnOnEmbedding q p' f)
    (ne : pullList f L ≠ []) : IsCycleList p' (pullList f L) :=
  (h.of_agree agree).pull_firstReturn ret ne

/-! ### Cycle lists through chains -/

/-- `y` follows `x` for the permutation `p'` of the surviving darts, both read at their original addresses. -/
def Follows {D E : Type} (f : E ↪ D) (p' : Perm E) (x y : D) : Prop := ∀ e, f e = x → f (p' e) = y

/-- **A cycle list is a chain with a wrap**: consecutive entries are successors, and the first entry follows the
last. -/
theorem isCycleList_iff_isChain {D : Type} {q : Perm D} {l : List D} :
    IsCycleList q l ↔ l ≠ [] ∧ l.Nodup ∧ l.IsChain (fun x y => q x = y) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, q x = y := by
  constructor
  · intro h
    refine ⟨h.ne_nil, h.nodup, List.isChain_iff_getElem.mpr fun i hi => ?_, ?_⟩
    · have step := h.2.2 i (by omega)
      simp only [Nat.mod_eq_of_lt hi] at step
      exact step
    · intro x hx y hy
      have hlen := h.length_pos
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hy
      have step := h.2.2 (l.length - 1) (by omega)
      simp only [show l.length - 1 + 1 = l.length by omega, Nat.mod_self] at step
      rw [← Option.some.inj hx, ← Option.some.inj hy]
      exact step
  · rintro ⟨ne, nd, chain, wrap⟩
    refine ⟨ne, nd, fun i hi => ?_⟩
    have hlen : 0 < l.length := List.length_pos_of_ne_nil ne
    suffices key : l[(i + 1) % l.length]? = some (q l[i]) by
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ hlen)] at key
      exact (Option.some.inj key).symm
    by_cases last : i + 1 < l.length
    · rw [Nat.mod_eq_of_lt last, List.getElem?_eq_getElem last]
      exact congrArg some (List.isChain_iff_getElem.mp chain i last).symm
    · rw [show i + 1 = l.length by omega, Nat.mod_self, List.getElem?_eq_getElem hlen]
      refine congrArg some (wrap l[i] ?_ l[0] ?_).symm
      · rw [List.getLast?_eq_getElem?, show l.length - 1 = i by omega, List.getElem?_eq_getElem hi]
        rfl
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
        rfl

/-- A rotated cycle list rotates back. -/
theorem IsCycleList.of_rotate {D : Type} {q : Perm D} {l : List D} {n : ℕ} (h : IsCycleList q (l.rotate n)) :
    IsCycleList q l := by
  have hlen : 0 < l.length := by
    have pos := h.length_pos
    rwa [List.length_rotate] at pos
  have back := h.rotate (l.length - n % l.length)
  have key : n + (l.length - n % l.length) = l.length * (n / l.length + 1) := by
    have split := Nat.div_add_mod n l.length
    have small := Nat.mod_lt n hlen
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [List.rotate_rotate, key, ← List.rotate_mod, Nat.mul_mod_right, List.rotate_zero] at back
  exact back

section Follows

variable {D E : Type} (f : E ↪ D)

/-- A list of surviving darts is the image of its pull-back. -/
theorem pullList_map_of_surv {L : List D} (surv : ∀ x ∈ L, ∃ e, f e = x) : (pullList f L).map f = L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨e, rfl⟩ := surv x List.mem_cons_self
    rw [pullList_cons_image, List.map_cons, ih fun y hy => surv y (List.mem_cons_of_mem _ hy)]

/-- **A list of surviving darts in which each entry follows the one before, and the first the last, pulls back to a
cycle list.** -/
theorem isCycleList_pull_of_follows {p' : Perm E} {L : List D} (ne : L ≠ []) (nd : L.Nodup)
    (surv : ∀ x ∈ L, ∃ e, f e = x) (chain : L.IsChain (Follows f p'))
    (wrap : ∀ x ∈ L.getLast?, ∀ y ∈ L.head?, Follows f p' x y) : IsCycleList p' (pullList f L) := by
  have mapped : (pullList f L).map f = L := pullList_map_of_surv f surv
  rw [isCycleList_iff_isChain]
  refine ⟨fun h => ne (by rw [← mapped, h]; rfl), pullList_nodup f nd, ?_, ?_⟩
  · rw [← mapped, List.isChain_map] at chain
    exact chain.imp fun a b h => f.injective (h a rfl)
  · intro x hx y hy
    have hx' : f x ∈ L.getLast? := by
      rw [← mapped, List.getLast?_map]
      simp only [Option.mem_def] at hx ⊢
      rw [hx]
      rfl
    have hy' : f y ∈ L.head? := by
      rw [← mapped, List.head?_map]
      simp only [Option.mem_def] at hy ⊢
      rw [hy]
      rfl
    exact f.injective (wrap _ hx' _ hy' x rfl)

/-- **Following through a first return**: if the iterates of `q` from `x` reach the surviving `y` after avoiding
every surviving dart, then `y` follows `x` for the first return of `q`. -/
theorem follows_of_firstReturn {q : Perm D} {p' : Perm E} (ret : FirstReturnOnEmbedding q p' f) {x y : D} {m : ℕ}
    (pos : 0 < m) (hit : (q ^ m) x = y) (ysurv : ∃ e, f e = y)
    (miss : ∀ j, 0 < j → j < m → ∀ o, (q ^ j) x ≠ f o) : Follows f p' x y := by
  intro e he
  obtain ⟨e', rfl⟩ := ysurv
  subst he
  rw [firstReturn_eq_of_return f.injective ret pos hit miss]

end Follows

end SymPlGH.Decision.Even.Open
