module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexFaceAtoms

/-!
# Cutting a list at its marked entries (Theorem 14.10, Lemma 14.23)

A list cut at its marked entries (`splitBy`) is the sectors of a contour cut at its corners: the tokens
(`splitCorners_eq_splitBy`), the atoms with stacks (`splitAP_eq_splitBy`), and the tokens with their atoms. Each piece is
a run of the list between two marked entries (`splitBy_piece`), an unmarked entry lies in the piece numbered by the
marked entries before it (`splitBy_locate`), and the pieces of a list of chunks spell the pieces of their atoms
(`splitBy_flatMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **A list cut at its marked entries**, the marked entries dropped. -/
def splitBy {α : Type} (p : α → Bool) : List α → List (List α)
  | [] => [[]]
  | a :: rest =>
    if p a then [] :: splitBy p rest
    else match splitBy p rest with
      | s :: ss => (a :: s) :: ss
      | [] => [[a]]

theorem splitBy_ne_nil {α : Type} (p : α → Bool) : ∀ L : List α, splitBy p L ≠ []
  | [] => by simp [splitBy]
  | a :: rest => by
    unfold splitBy
    split
    · simp
    · split <;> simp

theorem splitBy_eq_cons {α : Type} (p : α → Bool) (L : List α) : ∃ s ss, splitBy p L = s :: ss := by
  cases h : splitBy p L with
  | nil => exact absurd h (splitBy_ne_nil p L)
  | cons s ss => exact ⟨s, ss, rfl⟩

theorem splitBy_cons_free {α : Type} (p : α → Bool) {a : α} (ha : p a = false) (L : List α) :
    splitBy p (a :: L) = (a :: (splitBy p L).headD []) :: (splitBy p L).tail := by
  obtain ⟨s, ss, hs⟩ := splitBy_eq_cons p L
  simp [splitBy, ha, hs]

theorem splitBy_cons_mark {α : Type} (p : α → Bool) {a : α} (ha : p a = true) (L : List α) :
    splitBy p (a :: L) = [] :: splitBy p L := by
  simp [splitBy, ha]

/-- **Mapping commutes with cutting** when the map keeps the marks. -/
theorem splitBy_map {α β : Type} (p : α → Bool) (q : β → Bool) (g : α → β) (hg : ∀ a, q (g a) = p a) :
    ∀ L : List α, (splitBy p L).map (List.map g) = splitBy q (L.map g)
  | [] => by simp [splitBy]
  | a :: L => by
    have ih := splitBy_map p q g hg L
    rw [List.map_cons]
    cases ha : p a
    · rw [splitBy_cons_free p ha, splitBy_cons_free q (by rw [hg]; exact ha), ← ih]
      obtain ⟨s, ss, hs⟩ := splitBy_eq_cons p L
      simp [hs]
    · rw [splitBy_cons_mark p ha, splitBy_cons_mark q (by rw [hg]; exact ha), ← ih]
      simp

/-- The number of marked entries. -/
def markCount {α : Type} (p : α → Bool) (L : List α) : ℕ := (L.filter p).length

theorem length_splitBy {α : Type} (p : α → Bool) : ∀ L : List α, (splitBy p L).length = markCount p L + 1
  | [] => by simp [splitBy, markCount]
  | a :: L => by
    have ih := length_splitBy p L
    cases ha : p a
    · rw [splitBy_cons_free p ha]
      obtain ⟨s, ss, hs⟩ := splitBy_eq_cons p L
      simp only [hs, List.headD_cons, List.tail_cons, List.length_cons] at ih ⊢
      simp [markCount, ha] at ih ⊢; omega
    · rw [splitBy_cons_mark p ha]
      simp [markCount, ha] at ih ⊢; omega

theorem markCount_append_mark {α : Type} (p : α → Bool) (b : List α) {m : α} (hm : p m = true) :
    markCount p (b ++ [m]) = markCount p b + 1 := by
  simp [markCount, List.filter_append, hm]

/-- **Every piece is a run of unmarked entries between two marked entries** (or an end). -/
theorem splitBy_piece {α : Type} (p : α → Bool) : ∀ (L : List α) (j : ℕ), j < (splitBy p L).length →
    ∃ before after, L = before ++ (splitBy p L).getD j [] ++ after ∧ (∀ a ∈ (splitBy p L).getD j [], p a = false) ∧
      (∀ a ∈ after.head?, p a = true) ∧ markCount p before = j ∧
      (before = [] ∨ ∃ b m, before = b ++ [m] ∧ p m = true)
  | [], j, hj => by
    simp [splitBy] at hj; subst hj
    exact ⟨[], [], by simp [splitBy], by simp [splitBy], by simp, by simp [markCount], Or.inl rfl⟩
  | a :: L, j, hj => by
    cases ha : p a
    · obtain ⟨s, ss, hs⟩ := splitBy_eq_cons p L
      have e : splitBy p (a :: L) = (a :: s) :: ss := by rw [splitBy_cons_free p ha, hs]; rfl
      rw [e] at hj ⊢
      rcases j with _ | j
      · obtain ⟨b, c, h₁, h₂, h₃, h₄, h₅⟩ := splitBy_piece p L 0 (by rw [hs]; simp)
        simp only [hs, List.getD_cons_zero] at h₁ h₂ h₄
        have hb : b = [] := by
          rcases h₅ with h₅ | ⟨b', m, rfl, hm⟩
          · exact h₅
          · exfalso; rw [markCount_append_mark p b' hm] at h₄; omega
        subst hb
        refine ⟨[], c, by simp [h₁], ?_, h₃, by simp [markCount], Or.inl rfl⟩
        intro x hx
        simp only [List.getD_cons_zero] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact h₂ x hx
      · obtain ⟨b, c, h₁, h₂, h₃, h₄, h₅⟩ := splitBy_piece p L (j + 1) (by rw [hs]; simpa using hj)
        simp only [hs, List.getD_cons_succ] at h₁ h₂ h₄ ⊢
        refine ⟨a :: b, c, by simp [h₁], h₂, h₃, by simp [markCount, ha] at h₄ ⊢; exact h₄, ?_⟩
        rcases h₅ with h₅ | ⟨b', m, rfl, hm⟩
        · subst h₅; simp [markCount] at h₄
        · exact Or.inr ⟨a :: b', m, rfl, hm⟩
    · rw [splitBy_cons_mark p ha] at hj ⊢
      rcases j with _ | j
      · refine ⟨[], a :: L, by simp, by simp, by simp [ha], by simp [markCount], Or.inl rfl⟩
      · obtain ⟨b, c, h₁, h₂, h₃, h₄, h₅⟩ := splitBy_piece p L j (by simpa using hj)
        simp only [List.getD_cons_succ]
        refine ⟨a :: b, c, by simp only [List.cons_append]; exact congrArg (a :: ·) h₁, h₂, h₃,
          by simp only [markCount, List.filter_cons, ha, ite_true, List.length_cons] at h₄ ⊢; omega, ?_⟩
        rcases h₅ with h₅ | ⟨b', m, rfl, hm⟩
        · subst h₅; exact Or.inr ⟨[], a, rfl, ha⟩
        · exact Or.inr ⟨a :: b', m, rfl, hm⟩

theorem splitBy_mem_free {α : Type} (p : α → Bool) : ∀ (L : List α) (s : List α), s ∈ splitBy p L →
    ∀ a ∈ s, p a = false
  | [], s, hs => by simp [splitBy] at hs; subst hs; simp
  | b :: L, s, hs => by
    cases hb : p b
    · rw [splitBy_cons_free p hb] at hs
      obtain ⟨s₀, ss, e⟩ := splitBy_eq_cons p L
      rw [e] at hs
      simp only [List.headD_cons, List.tail_cons, List.mem_cons] at hs
      rcases hs with rfl | hs
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hb
        · exact splitBy_mem_free p L s₀ (by rw [e]; simp) a ha
      · exact splitBy_mem_free p L s (by rw [e]; simp [hs])
    · rw [splitBy_cons_mark p hb] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simp
      · exact splitBy_mem_free p L s hs

/-- **An unmarked entry lies in the piece numbered by the marked entries before it.** -/
theorem splitBy_locate {α : Type} (p : α → Bool) : ∀ (pre : List α) (a : α) (post : List α), p a = false →
    markCount p pre < (splitBy p (pre ++ a :: post)).length ∧ ∃ sp sq : List α,
      (splitBy p (pre ++ a :: post)).getD (markCount p pre) [] = sp ++ a :: sq ∧
      (∃ before, pre = before ++ sp ∧ (before = [] ∨ ∃ b m, before = b ++ [m] ∧ p m = true)) ∧
      (∃ after, post = sq ++ after ∧ ∀ c ∈ after.head?, p c = true)
  | [], a, post, ha => by
    rw [List.nil_append, splitBy_cons_free p ha]
    obtain ⟨s, ss, hs⟩ := splitBy_eq_cons p post
    obtain ⟨b, c, h₁, -, h₃, h₄, h₅⟩ := splitBy_piece p post 0 (by rw [hs]; simp)
    simp only [hs, List.getD_cons_zero] at h₁ h₄
    have hb : b = [] := by
      rcases h₅ with h₅ | ⟨b', m, rfl, hm⟩
      · exact h₅
      · exfalso; rw [markCount_append_mark p b' hm] at h₄; omega
    subst hb
    refine ⟨by simp [markCount, hs], [], s, by simp [markCount, hs], ⟨[], rfl, Or.inl rfl⟩,
      ⟨c, by simpa using h₁, h₃⟩⟩
  | b :: pre, a, post, ha => by
    obtain ⟨h, sp, sq, h₁, ⟨bef, hb, hbe⟩, h₃⟩ := splitBy_locate p pre a post ha
    rw [List.cons_append]
    cases hp : p b
    · rw [splitBy_cons_free p hp]
      obtain ⟨s, ss, hs⟩ := splitBy_eq_cons p (pre ++ a :: post)
      have hm : markCount p (b :: pre) = markCount p pre := by simp [markCount, hp]
      rw [hs] at h h₁
      rw [hm, hs]
      rcases hk : markCount p pre with _ | k
      · rw [hk] at h₁
        simp only [List.getD_cons_zero] at h₁
        have hbef : bef = [] := by
          rcases hbe with hbe | ⟨b', m, rfl, hm'⟩
          · exact hbe
          · exfalso
            have : markCount p (b' ++ [m] ++ sp) = 0 := by rw [← hb]; exact hk
            simp [markCount, List.filter_append, hm'] at this
        subst hbef
        refine ⟨by simp, b :: sp, sq, by simp [h₁], ⟨[], by simp [hb], Or.inl rfl⟩, h₃⟩
      · rw [hk] at h h₁
        simp only [List.getD_cons_succ] at h₁
        refine ⟨by simpa using h, sp, sq, by simpa [List.getD_eq_getElem?_getD] using h₁, ⟨b :: bef, by simp [hb], ?_⟩, h₃⟩
        rcases hbe with hbe | ⟨b', m, rfl, hm'⟩
        · subst hbe
          exfalso
          have h0 : markCount p sp = k + 1 := by rw [← hk, hb]; rfl
          have hlt : k < ss.length := by simpa using h
          have hmem : sp ++ a :: sq ∈ s :: ss := by
            refine List.mem_cons_of_mem _ ?_
            rw [← h₁, List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _
          rw [← hs] at hmem
          have hfree : ∀ y ∈ sp, p y = false := fun y hy =>
            splitBy_mem_free p _ _ hmem y (by simp [hy])
          have : markCount p sp = 0 := by
            simp only [markCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro y hy; simp [hfree y hy]
          omega
        · exact Or.inr ⟨b :: b', m, rfl, hm'⟩
    · rw [splitBy_cons_mark p hp]
      have hm : markCount p (b :: pre) = markCount p pre + 1 := by simp [markCount, hp]
      refine ⟨by simp [hm]; exact h, sp, sq, by simpa [hm, List.getD_eq_getElem?_getD] using h₁,
        ⟨b :: bef, by simp [hb], ?_⟩, h₃⟩
      rcases hbe with hbe | ⟨b', m, rfl, hm'⟩
      · subst hbe; exact Or.inr ⟨[], b, rfl, hp⟩
      · exact Or.inr ⟨b :: b', m, rfl, hm'⟩

theorem splitBy_append_free {α : Type} (p : α → Bool) : ∀ (C L : List α), (∀ a ∈ C, p a = false) →
    splitBy p (C ++ L) = (C ++ (splitBy p L).headD []) :: (splitBy p L).tail
  | [], L, _ => by obtain ⟨s, ss, hs⟩ := splitBy_eq_cons p L; simp [hs]
  | a :: C, L, h => by
    rw [List.cons_append, splitBy_cons_free p (h a List.mem_cons_self),
      splitBy_append_free p C L fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp

/-- **The pieces of a list of chunks spell the pieces of their entries**, when the marked chunks are single marked
entries and the other chunks have no marked entry. -/
theorem splitBy_flatMap {α β : Type} (p : α → Bool) (q : β → Bool) (g : α → List β) :
    ∀ L : List α, (∀ a ∈ L, p a = true → ∃ b, g a = [b] ∧ q b = true) →
      (∀ a ∈ L, p a = false → ∀ b ∈ g a, q b = false) →
      (splitBy p L).map (List.flatMap g) = splitBy q (L.flatMap g)
  | [], _, _ => by simp [splitBy]
  | a :: L, hm, hf => by
    have ih := splitBy_flatMap p q g L (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons]
    cases ha : p a
    · rw [splitBy_cons_free p ha, splitBy_append_free q _ _ (hf a List.mem_cons_self ha), ← ih]
      obtain ⟨s, ss, hs⟩ := splitBy_eq_cons p L
      simp [hs]
    · obtain ⟨b, hb, hq⟩ := hm a List.mem_cons_self ha
      rw [splitBy_cons_mark p ha, hb, List.singleton_append, splitBy_cons_mark q hq, ← ih]
      simp

/-- A corner token. -/
def CTok.isCornerB : CTok → Bool
  | .corner _ => true
  | _ => false

/-- A corner atom with a stack. -/
def PAtom.isCornerB : PAtom → Bool
  | .corner _ => true
  | _ => false

theorem splitCorners_eq_splitBy : ∀ T : List CTok, splitCorners T = splitBy CTok.isCornerB T
  | [] => rfl
  | .corner c :: T => by rw [splitBy_cons_mark _ rfl, ← splitCorners_eq_splitBy T]; rfl
  | .item it :: T => by
    rw [splitBy_cons_free _ rfl, ← splitCorners_eq_splitBy T]
    simp only [splitCorners]
    cases splitCorners T <;> rfl
  | .gap g :: T => by
    rw [splitBy_cons_free _ rfl, ← splitCorners_eq_splitBy T]
    simp only [splitCorners]
    cases splitCorners T <;> rfl

theorem splitAP_eq_splitBy : ∀ A : List PAtom, splitAP A = splitBy PAtom.isCornerB A
  | [] => rfl
  | .corner c :: A => by rw [splitBy_cons_mark _ rfl, ← splitAP_eq_splitBy A]; rfl
  | .old it inv :: A => by
    rw [splitBy_cons_free _ rfl, ← splitAP_eq_splitBy A]
    simp only [splitAP]
    cases splitAP A <;> rfl
  | .cupA P S :: A => by
    rw [splitBy_cons_free _ rfl, ← splitAP_eq_splitBy A]
    simp only [splitAP]
    cases splitAP A <;> rfl
  | .cupB P S :: A => by
    rw [splitBy_cons_free _ rfl, ← splitAP_eq_splitBy A]
    simp only [splitAP]
    cases splitAP A <;> rfl
  | .gapM g :: A => by
    rw [splitBy_cons_free _ rfl, ← splitAP_eq_splitBy A]
    simp only [splitAP]
    cases splitAP A <;> rfl

end SymPlGH.Paper.Section14Record
