module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesClose
public import SymPlGH.Paper.Section14RecordMoveShadedFacesRotate

/-!
# The removed crossings stand next to each other in turn (proof of Lemma 14.23)

When the near and the far side of each removed crossing stand in a reading with only sides of earlier removed
crossings between them, and no other item has its key, the closings of the removed crossings close, in turn, two
blocks of legs next to each other (`closeOK_of_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- The near side of a crossing as an item. -/
def nearI (x : ℕ × ℕ × Bool) : RItem := ⟨x.1, some false, x.2.1⟩

/-- The far side of a crossing as an item. -/
def farI (x : ℕ × ℕ × Bool) : RItem := ⟨x.1, some true, x.2.1⟩

/-- **The block of a removed crossing in a reading**: its near side, then sides of the earlier crossings `ks`, then its
far side, and no other item with its key. -/
def CloseBlock (x : ℕ × ℕ × Bool) (ks : List ℕ) (its : List RItem) : Prop :=
  ∃ A B C : List RItem, its = A ++ nearI x :: (B ++ farI x :: C) ∧ (∀ it ∈ A ++ B ++ C, it.key ≠ x.1) ∧
    ∀ it ∈ B, it.key ∈ ks

theorem CloseBlock.filter {x y : ℕ × ℕ × Bool} {ks : List ℕ} {its : List RItem} (h : CloseBlock x (y.1 :: ks) its)
    (hxy : x.1 ≠ y.1) : CloseBlock x ks (its.filter fun it => decide (it.key ≠ y.1)) := by
  obtain ⟨A, B, C, rfl, hk, hB⟩ := h
  refine ⟨A.filter fun it => decide (it.key ≠ y.1), B.filter fun it => decide (it.key ≠ y.1),
    C.filter fun it => decide (it.key ≠ y.1), ?_, ?_, ?_⟩
  · simp [List.filter_append, List.filter_cons, nearI, farI, hxy]
  · intro it hit
    simp only [List.mem_append, List.mem_filter] at hit
    rcases hit with (h | h) | h <;> exact hk it (by simp [h.1])
  · intro it hit
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hit
    rcases List.mem_cons.mp (hB it h₁) with h | h
    · exact absurd h (by simpa using h₂)
    · exact h

theorem takeWhile_of_block {A C : List RItem} {κ : ℕ} {it : RItem} (hA : ∀ a ∈ A, a.key ≠ κ) (hit : it.key = κ) :
    (A ++ it :: C).takeWhile (fun a => decide (a.key ≠ κ)) = A := by
  induction A with
  | nil => simp [hit]
  | cons a A ih =>
    have ha := hA a List.mem_cons_self
    simp only [List.cons_append, List.takeWhile_cons, ha, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    rw [ih fun b hb => hA b (List.mem_cons_of_mem _ hb)]

theorem filter_key_ne {A : List RItem} {κ : ℕ} (hA : ∀ a ∈ A, a.key ≠ κ) :
    A.filter (fun a => decide (a.key ≠ κ)) = A :=
  List.filter_eq_self.mpr fun a ha => by simpa using hA a ha

/-- **The closings of crossings that stand in blocks close legs next to each other.** -/
theorem closeOK_of_blocks (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem), (l.map Prod.fst).Nodup →
      (∀ x ∈ l, (stubFar ws nm x).map ltr = WordNode.dualWord ((stubNear ws nm x).map ltr)) →
      (∀ i (hi : i < l.length), CloseBlock l[i] ((l.take i).map Prod.fst) its) →
      CloseOK ws nm ltr l its
  | [], _, _, _, _ => trivial
  | x :: rest, its, hnd, hlet, hblk => by
    have h0 := hblk 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil] at h0
    obtain ⟨A, B, C, rfl, hk, hB⟩ := h0
    have hB0 : B = [] := List.eq_nil_iff_forall_not_mem.mpr fun it h => by simpa using hB it h
    subst hB0
    have hkA : ∀ a ∈ A, a.key ≠ x.1 := fun a ha => hk a (by simp [ha])
    have hkC : ∀ a ∈ C, a.key ≠ x.1 := fun a ha => hk a (by simp [ha])
    have hfil : (A ++ nearI x :: ([] ++ farI x :: C)).filter (fun it => decide (it.key ≠ x.1)) = A ++ C := by
      rw [List.filter_append, List.filter_cons_of_neg (by simp [nearI]), List.nil_append,
        List.filter_cons_of_neg (by simp [farI]), filter_key_ne hkA, filter_key_ne hkC]
    refine ⟨readingLegs ws nm A, readingLegs ws nm C, ?_, ?_, ?_, hlet x List.mem_cons_self, ?_⟩
    · simp [readingLegs, List.flatMap_append, nearI, farI, stubNear, stubFar, RItem.legs, RItem.sideCode]
    · rw [takeWhile_of_block hkA (it := nearI x) rfl, readingLegs_length]
    · rw [hfil, readingLegs, List.flatMap_append]; rfl
    · rw [hfil]
      have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hx : x.1 ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
      refine closeOK_of_blocks ws nm ltr rest (A ++ C) hnd' (fun y hy => hlet y (List.mem_cons_of_mem _ hy))
        fun i hi => ?_
      have h₁ := hblk (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons] at h₁
      have hxy : rest[i].1 ≠ x.1 := fun e => hx (e ▸ List.mem_map_of_mem (List.getElem_mem hi))
      have h₂ := h₁.filter hxy
      rwa [hfil] at h₂

end SymPlGH.Paper.Section14Record
