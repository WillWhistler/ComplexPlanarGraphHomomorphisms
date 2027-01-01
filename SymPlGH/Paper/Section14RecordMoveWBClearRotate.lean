module

public import SymPlGH.Paper.Section14RecordMoveWBStagesCups

/-!
# A face of a record listed from another dart (proof of Theorem 14.10, `Clearing`)

The face of a record may be listed from any of its darts: its darts and their items rotated together, and its
content rotated by the letters of the items that move to the end of the reading (`NVal.rotateOut`). The match of a
face of the state with the face of the record (`FaceMatch`) survives the change of listing.

* `forall₂_rotate`, `zip_rotate`: rotations of related lists.
* `rotateOut_f`: the value of a rotated content.
* `FaceMatch.rotate`: the match of a face kept by listing it from another dart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem zip_rotate {α β : Type} {X : List α} {Y : List β} (h : X.length = Y.length) (k : ℕ) :
    (X.rotate k).zip (Y.rotate k) = (X.zip Y).rotate k := by
  apply List.ext_getElem
  · simp [h]
  · intro i h₁ h₂
    simp only [List.getElem_zip, List.getElem_rotate, List.length_zip, h, min_self]

theorem forall₂_rotate {α β : Type} {R : α → β → Prop} {X : List α} {Y : List β} (h : List.Forall₂ R X Y)
    (k : ℕ) : List.Forall₂ R (X.rotate k) (Y.rotate k) := by
  have hl := h.length_eq
  rw [List.forall₂_iff_zip] at h ⊢
  refine ⟨by simp [hl], fun {a b} hab => h.2 ?_⟩
  rw [zip_rotate hl, List.mem_rotate] at hab
  exact hab

theorem filterMap_rotate_one {α β : Type} (g : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (g a).isSome) → (l.rotate 1).filterMap g = (l.filterMap g).rotate 1
  | [], _ => rfl
  | a :: t, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    simp [List.rotate_cons_succ, List.filterMap_append, hb]

theorem filterMap_rotate {α β : Type} (g : α → Option β) (l : List α) (h : ∀ a ∈ l, (g a).isSome) :
    ∀ k : ℕ, (l.rotate k).filterMap g = (l.filterMap g).rotate k
  | 0 => by simp
  | k + 1 => by
    rw [← List.rotate_rotate, filterMap_rotate_one g _ (fun a ha => h a (List.mem_rotate.mp ha)),
      filterMap_rotate g l h k, List.rotate_rotate]

theorem dartsOf_rotate {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (l : List ℕ) (hl : ∀ i ∈ l, i < m) (k : ℕ) :
    dartsOf e (l.rotate k) = (dartsOf e l).rotate k :=
  filterMap_rotate _ l (fun i hi => by simp [hl i hi]) k

theorem length_dartsOf {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) : ∀ (l : List ℕ), (∀ i ∈ l, i < m) →
    (dartsOf e l).length = l.length
  | [], _ => rfl
  | i :: l, hl => by
    have := length_dartsOf e l fun j hj => hl j (List.mem_cons_of_mem _ hj)
    simp only [dartsOf, List.filterMap_cons, hl i List.mem_cons_self, ↓reduceDIte, List.length_cons] at this ⊢
    rw [this]

/-- **The value of a rotated content** at an output as long as its target. -/
theorem rotateOut_f (n : ℕ) (x : NVal) (o i : List ℕ) (h : x.tgt.length = o.length) :
    (NVal.rotateOut n x).f o i = x.f (o.rotate (o.length - n)) i := by
  simp only [NVal.rotateOut, h]
  rw [List.rotate_eq_drop_append_take (by omega)]

/-- **The items of a face listed from another dart**, read against the walk: the items of the first `k` darts come
first, then those of the others; the old listing reads them the other way round. -/
theorem reverse_rotate_split {α : Type} (its : List α) (k : ℕ) (hk : k ≤ its.length) :
    (its.rotate k).reverse = (its.take k).reverse ++ (its.drop k).reverse ∧
      its.reverse = (its.drop k).reverse ++ (its.take k).reverse := by
  rw [List.rotate_eq_drop_append_take hk, List.reverse_append]
  refine ⟨rfl, ?_⟩
  conv_lhs => rw [← List.take_append_drop k its]
  rw [List.reverse_append]

theorem rotate_add_eq {α : Type} (l : List α) (a b : ℕ) : l.rotate (a + b) = (l.rotate a).rotate b := by
  rw [List.rotate_rotate]

/-- **The match of a face kept by listing it from another dart** (proof of Theorem 14.10, `Clearing`). Let the face
`f` of `r` match a face of the state, with darts below the number of darts and one list of items per dart. Let `f'`
list the same face from its `k`-th dart: the darts and the items rotated by `k`, each list of items with the same legs
in `r'`, and the content `f'.2.2` the content of `f` read with the letters of the last `n` legs moved to the front,
`n` the number of legs of the items of the darts after the first `k`. Then `f'` matches the same face of the
state. -/
theorem FaceMatch.rotate {K : RecordKit} {r r' : Record} {nm nm' : Naming} {Dt : Type} {m : ℕ}
    {e : Dt ≃ Fin m} {entry : Dt → Dt → List Item} {ltr : ℕ → Letter}
    {f f' : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R : List ℕ → ℂ} {reading : List Item}
    (h : FaceMatch K r nm e entry ltr f ds R reading) (k : ℕ) (hk : k ≤ f.1.length)
    (hlen : f.2.1.length = f.1.length) (hin : ∀ i ∈ f.1, i < m)
    (hf1 : f'.1 = f.1.rotate k) (hf2 : f'.2.1 = f.2.1.rotate k)
    (hitems : ∀ its ∈ f.2.1, readingLegs r'.program nm' its = readingLegs r.program nm its)
    (hval : ∀ l, contentMap K r' f'.2.2 l = contentMap K r f.2.2
      (l.rotate (l.length - (readingLegs r.program nm ((f.2.1.drop k).reverse.flatten)).length))) :
    FaceMatch K r' nm' e entry ltr f' ds R reading := by
  obtain ⟨hent, j, t, hj, hrd, hR⟩ := h
  set D := dartsOf e f.1 with hD
  have hDl : D.length = f.1.length := length_dartsOf e f.1 hin
  have hD' : dartsOf e f'.1 = D.rotate k := by rw [hf1, dartsOf_rotate e f.1 hin]
  have hk2 : k ≤ f.2.1.length := by omega
  obtain ⟨e₁, e₂⟩ := reverse_rotate_split f.2.1 k hk2
  set la := readingLegs r.program nm ((f.2.1.drop k).reverse.flatten)
  set lb := readingLegs r.program nm ((f.2.1.take k).reverse.flatten)
  have hmapL : ∀ X : List (List RItem), (∀ its ∈ X, its ∈ f.2.1) →
      readingLegs r'.program nm' X.flatten = readingLegs r.program nm X.flatten := by
    intro X hX
    rw [readingLegs_flatten, readingLegs_flatten]
    congr 1
    exact List.map_congr_left fun its hits => hitems its (hX its hits)
  have hL : readingLegs r.program nm (Record.faceReading f) = la ++ lb := by
    simp only [Record.faceReading, e₂, List.flatten_append, la, lb, readingLegs, List.flatMap_append]
  have hL' : readingLegs r'.program nm' (Record.faceReading f') = lb ++ la := by
    simp only [Record.faceReading, hf2]
    rw [hmapL _ (fun its hits => List.mem_rotate.mp (List.mem_reverse.mp hits)), e₁]
    simp only [List.flatten_append, la, lb, readingLegs, List.flatMap_append]
  refine ⟨?_, j + (D.length - k), lb.length + t, ?_, ?_, ?_⟩
  · rw [hD', hf2]
    have hrot : (D.rotate k).rotate ((D.rotate k).length - 1) = (D.rotate (D.length - 1)).rotate k := by
      rw [List.length_rotate, List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
    rw [hrot, zip_rotate (by simp)]
    have := forall₂_rotate hent k
    rw [List.forall₂_iff_zip] at this ⊢
    refine ⟨this.1, fun {a b} hab => ?_⟩
    rw [this.2 hab]
    have hb : b ∈ f.2.1 := List.mem_rotate.mp (List.of_mem_zip hab).2
    rw [hitems b hb]
  · rw [hD', hj, ← rotate_add_eq, show k + (j + (D.length - k)) = j + D.length by omega]
    rcases Nat.eq_zero_or_pos D.length with h0 | hpos
    · rw [List.length_eq_zero_iff.mp h0]; simp
    · rw [← List.rotate_mod D (j + D.length), Nat.add_mod_right, List.rotate_mod]
  · rw [hrd, hL, hL', rotate_add_eq, List.map_append, List.map_append,
      show lb.length = (lb.map (Sum.inl : ℕ → Item)).length by simp, List.rotate_append_length_eq]
  · intro l hl
    rw [hL', List.map_append] at hl
    have hll : l.length = lb.length + la.length := by
      have := (List.Forall₂.length_eq hl).symm; simpa using this
    have hv := forall₂_rotate hl lb.length
    rw [show lb.length = (lb.map ltr).length by simp, List.rotate_append_length_eq] at hv
    rw [rotate_add_eq, hR _ (by rw [hL, List.map_append]; simp only [List.length_map] at hv; exact hv), hval]
    congr 2
    omega

end SymPlGH.Paper.Section14Record
