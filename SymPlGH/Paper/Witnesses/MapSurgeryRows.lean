module

public import SymPlGH.Paper.Witnesses.MapSurgeryFirstReturn
public import SymPlGH.Paper.Witnesses.Surgery

/-!
# The rotation and the faces after deleting an edge

The cyclic order of a row with some entries removed is the first-return permutation of the
cyclic order of the full row. Hence the rotation after deleting an edge `e` is the first return of
the old rotation to the darts off `e`, and the face permutation after the deletion is the first
return, to the darts off `e`, of the old face permutation composed with the transposition of the
two darts of `e`.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open Equiv PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles

section Lists

variable {α : Type*} [DecidableEq α]

/-- Erasing one entry of a row without repetitions: the predecessor of `z` now points to the
successor of `z`, and `z` is fixed. -/
theorem formPerm_erase (l : List α) (hl : l.Nodup) {z : α} (hz : z ∈ l) :
    (l.erase z).formPerm = swap z (l.formPerm z) * l.formPerm := by
  have hle := hl.erase z
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hz
  have hz₁ : z ∉ l₁ := fun h => (List.nodup_append.mp hl).2.2 z h z List.mem_cons_self rfl
  have he : (l₁ ++ z :: l₂).erase z = l₁ ++ l₂ := by
    rw [List.erase_append_right _ hz₁, List.erase_cons_head]
  rw [he] at hle ⊢
  rw [List.formPerm_eq_of_isRotated hle List.isRotated_append,
    List.formPerm_eq_of_isRotated hl (List.isRotated_append (l := l₁) (l' := z :: l₂))]
  have hn : (z :: (l₂ ++ l₁)).Nodup := (List.isRotated_append (l := l₁)
      (l' := z :: l₂)).nodup_iff.mp hl
  change (l₂ ++ l₁).formPerm = swap z ((z :: (l₂ ++ l₁)).formPerm z) * (z :: (l₂ ++ l₁)).formPerm
  generalize l₂ ++ l₁ = m at hn ⊢
  rcases m with _ | ⟨y, m⟩
  · simp only [List.formPerm_nil, List.formPerm_singleton, Perm.one_apply, swap_self, mul_one]
    rfl
  · rw [List.formPerm_apply_head _ _ _ hn, List.formPerm_cons_cons, ← mul_assoc, swap_mul_self,
        one_mul]

/-- Erasing one entry from both a row and its filter. -/
theorem filter_erase_of_not {p : α → Prop} [DecidablePred p] (l : List α) {z : α} (hz : ¬ p z) :
    (l.erase z).filter (fun a => decide (p a)) = l.filter (fun a => decide (p a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = z
    · subst ha
      rw [List.erase_cons_head, List.filter_cons_of_neg (by simpa using hz)]
    · rw [List.erase_cons_tail (by intro h; simp at h; exact ha h)]
      by_cases hpa : p a
      · rw [List.filter_cons_of_pos (by simpa using hpa), List.filter_cons_of_pos
            (by simpa using hpa), ih]
      · rw [List.filter_cons_of_neg (by simpa using hpa), List.filter_cons_of_neg
            (by simpa using hpa), ih]

variable [Fintype α]

/-- **The cyclic order of a filtered row** is the first return of the cyclic order of the row. -/
theorem formPerm_filter_apply (p : α → Prop) [DecidablePred p] (l : List α) (hl : l.Nodup)
    (x : {x // p x}) :
    (l.filter (fun a => decide (p a))).formPerm x.1 = (firstReturn l.formPerm p x).1 := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hall : ∀ z ∈ l, p z
    · have hf : l.filter (fun a => decide (p a)) = l := List.filter_eq_self.mpr
          (by simpa using hall)
      rw [hf, firstReturn_apply_of]
      by_cases hxl : x.1 ∈ l
      · exact hall _ (List.formPerm_apply_mem_of_mem hxl)
      · rw [List.formPerm_apply_of_notMem hxl]; exact x.2
    · push Not at hall
      obtain ⟨z, hzl, hz⟩ := hall
      have hlen : (l.erase z).length < n := by
        rw [List.length_erase_of_mem hzl, ← hn]
        exact Nat.sub_lt (List.length_pos_of_mem hzl) one_pos
      rw [← filter_erase_of_not l hz, ih _ hlen (l.erase z) (hl.erase z) rfl,
          formPerm_erase l hl hzl,
        firstReturn_swap_mul _ p z hz]

omit [Fintype α] in
/-- The cyclic order commutes with an injective relabelling. -/
theorem formPerm_map_apply {β : Type*} [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (l : List α) (x : α) : (l.map f).formPerm (f x) = f (l.formPerm x) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · rfl
    · rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, Perm.mul_apply, ← List.map_cons,
          ih,
        List.formPerm_cons_cons, Perm.mul_apply, hf.swap_apply]

end Lists

section Transport

variable {α β : Type*} [Finite α]

/-- Permutations intertwined by a bijection have corresponding cycles. -/
theorem sameCycle_iff_of_intertwine (f : Perm α) (g : Perm β) (k : α ≃ β)
    (hk : ∀ a, k (f a) = g (k a)) (a b : α) : f.SameCycle a b ↔ g.SameCycle (k a) (k b) := by
  have hpow : ∀ (n : ℕ) a, k ((f ^ n) a) = (g ^ n) (k a) := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; rw [pow_succ', Perm.mul_apply, hk, ih, ← Perm.mul_apply, ← pow_succ']
  have : Finite β := Finite.of_equiv α k
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨n, by rw [zpow_natCast, hpow]⟩
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hpow] at hn
    exact ⟨n, by rw [zpow_natCast, k.injective hn]⟩

end Transport

section Deletion

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The darts off `e`. -/
abbrev OffEdge (e : E) (a : Dart E) : Prop := a.1 ≠ e

/-- The darts of the deleted graph are the darts off `e`. -/
def keptDarts (e : E) : Dart {f : E // f ≠ e} ≃ {a : Dart E // OffEdge e a} where
  toFun a := ⟨liftDart a, a.1.2⟩
  invFun a := (⟨a.1.1, a.2⟩, a.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype E] [DecidableEq E] in
@[simp] theorem keptDarts_val (e : E) (a : Dart {f : E // f ≠ e}) : (keptDarts e a).1 =
    liftDart a := rfl

omit [Fintype E] in
theorem map_liftDart_filterMap (e : E) (L : List (Dart E)) :
    (L.filterMap (restrictDart e)).map liftDart = L.filter (fun a => decide (OffEdge e a)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases ha : a.1 = e
    · rw [List.filterMap_cons_none (by simp [restrictDart, ha]),
        List.filter_cons_of_neg (by simp [OffEdge, ha]), ih]
    · rw [List.filterMap_cons_some (b := (⟨a.1, ha⟩, a.2)) (by simp [restrictDart, ha]),
        List.filter_cons_of_pos (by simp [OffEdge, ha]), List.map_cons, ih]
      rfl

omit [Fintype E] [DecidableEq E] in
theorem liftDart_reverse (e : E) (a : Dart {f : E // f ≠ e}) :
    liftDart (reversePerm _ a) = reversePerm E (liftDart a) := rfl

variable {G : PlanarHom.MultiGraph V E}

omit [Fintype V] [Fintype E] in
theorem rotation_apply (R : RotationRows G) (a : Dart E) :
    R.rotation a = (R.row (G.dartPair a).1).formPerm a := rfl

omit [Fintype V] in
/-- **The rotation after deleting `e`** is the first return of the old rotation to the darts off
`e`. -/
theorem keptDarts_deleteRotation (R : RotationRows G) (e : E) (a : Dart {f : E // f ≠ e}) :
    keptDarts e ((deleteRotation R e).rotation a) = firstReturn R.rotation (OffEdge e)
        (keptDarts e a) := by
  apply Subtype.ext
  set v := (G.dartPair (liftDart a)).1
  have hrow : (deleteRotation R e).rotation a =
      ((R.row v).filterMap (restrictDart e)).formPerm a := by
    rw [rotation_apply, dartPair_deleteEdge]; rfl
  rw [keptDarts_val, hrow, ← formPerm_map_apply liftDart liftDart_injective, map_liftDart_filterMap,
    show liftDart a = (keptDarts e a).1 from rfl,
    formPerm_filter_apply (OffEdge e) (R.row v) (R.nodup v) (keptDarts e a)]
  -- the rotation and the row of `v` have the same iterates at a dart of `v`
  congr 1
  apply firstReturn_congr
  intro n
  refine (pow_apply_eq_of_agree (R.row v).formPerm R.rotation (fun b => (G.dartPair b).1 = v) ?_ ?_
    (liftDart a) rfl n).1.symm
  · intro u hu
    exact (R.mem v _).mp (List.formPerm_apply_mem_of_mem ((R.mem v u).mpr hu))
  · intro u hu
    rw [rotation_apply, hu]

/-- The face permutation, before deleting `e`, composed with the transposition of the two
darts of `e`. -/
def mergedFacePerm (R : RotationRows G) (e : E) : Perm (Dart E) :=
  R.facePerm * swap (e, true) (e, false)

omit [Fintype V] in
/-- **The faces after deleting `e`**: the face permutation is the first return of
`mergedFacePerm` to the darts off `e`. -/
theorem keptDarts_deleteFacePerm (R : RotationRows G) (e : E) (a : Dart {f : E // f ≠ e}) :
    keptDarts e ((deleteRotation R e).facePerm a) =
      firstReturn (mergedFacePerm R e) (OffEdge e) (keptDarts e a) := by
  have hg : ∀ y, ¬ OffEdge e y → (reversePerm E * swap (e, true) (e, false)) y = y := by
    rintro ⟨f, b⟩ hy
    simp only [OffEdge, not_not] at hy
    subst hy
    cases b <;> simp [Perm.mul_apply, reversePerm]
  have hgp : ∀ y, OffEdge e y → OffEdge e ((reversePerm E * swap (e, true) (e, false)) y) := by
    rintro ⟨f, b⟩ hy
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by rintro ⟨⟩; exact hy rfl)
        (by rintro ⟨⟩; exact hy rfl)]
    exact hy
  have hm : mergedFacePerm R e = R.rotation * (reversePerm E * swap (e, true) (e, false)) := by
    rw [mergedFacePerm, ← mul_assoc]; rfl
  rw [hm, firstReturn_mul_apply _ _ _ hg hgp]
  change keptDarts e ((deleteRotation R e).rotation (reversePerm _ a)) = _
  rw [keptDarts_deleteRotation]
  congr 2
  apply Subtype.ext
  change liftDart (reversePerm _ a) = (reversePerm E * swap (e, true) (e, false)) (liftDart a)
  rw [liftDart_reverse, Perm.mul_apply, swap_apply_of_ne_of_ne]
  · intro h; exact a.1.2 (congrArg Prod.fst h)
  · intro h; exact a.1.2 (congrArg Prod.fst h)

end Deletion

end SymPlGH.Paper.Witnesses
