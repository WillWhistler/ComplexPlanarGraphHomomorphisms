module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvShape

/-!
# The reading of the face beyond the leg of `P_z`, before and after the move (proof of Lemma 14.23)

At an unshaded doubled leaf (`wlpStep`, Lemma 14.11), the entry of `P_z` in the face beyond starts with the items `S`
of the stretch on the edge before `P_z`, then the far side of `U`, then the rest of the sector; the reading of the
face, against the walk, is the entries after it (`R₂`), that entry, and the entries before it (`R₁`). After the move
the far side of `U` is gone and the new items stand after `S` (`beyond_readings`): the reading `R₂ S F rest R₁`
becomes `R₂ S new rest R₁`, every other item untouched, since no other item of the face is a side of `U` with the far
side (the items are keyed).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {lk : LeafEmission} {r r' : Record} {d : ℕ} {K : RecordKit} {letters : List ℕ}

theorem modify_middle {α : Type} (f : α → α) (l₁ l₂ : List α) (x : α) :
    (l₁ ++ x :: l₂).modify l₁.length f = l₁ ++ f x :: l₂ := by
  induction l₁ with
  | nil => simp
  | cons y l₁ ih => simp [List.modify_succ_cons, ih]

theorem forall₂_append_left_split {α β : Type} {P : α → β → Prop} :
    ∀ (l₁ l₂ : List α) (m : List β), List.Forall₂ P (l₁ ++ l₂) m →
      ∃ m₁ m₂, m = m₁ ++ m₂ ∧ List.Forall₂ P l₁ m₁ ∧ List.Forall₂ P l₂ m₂
  | [], l₂, m, h => ⟨[], m, rfl, List.Forall₂.nil, h⟩
  | a :: l₁, l₂, m, h => by
    cases h with
    | cons hab h' =>
      obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := forall₂_append_left_split l₁ l₂ _ h'
      exact ⟨_ :: m₁, m₂, rfl, List.Forall₂.cons hab h₁, h₂⟩

theorem flatten_reverse_perm {α : Type} : ∀ l : List (List α), l.reverse.flatten.Perm l.flatten
  | [] => List.Perm.refl _
  | a :: l => by
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact ((flatten_reverse_perm l).append_right a).trans List.perm_append_comm

theorem itemsLetters_perm (ws : WordProgram) {l₁ l₂ : List RItem} (h : l₁.Perm l₂) :
    itemsLetters ws l₁ = itemsLetters ws l₂ := (h.map _).sum_eq

theorem dropSide_eq_self {U : Option (ℕ × ℕ × Bool)} {l : List RItem}
    (h : ∀ it ∈ l, ∀ k p inv, U = some (k, p, inv) → ¬ (it.key = k ∧ it.side = some true)) :
    dropSide U true l = l := by
  rcases U with _ | ⟨k, p, inv⟩
  · rfl
  · simp only [dropSide]
    refine List.filter_eq_self.mpr fun it hit => ?_
    have := h it hit k p inv rfl
    simp only [isSide, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hk : it.key = k
    · exact Or.inr fun hs => this ⟨hk, hs⟩
    · exact Or.inl hk

/-- **The reading of the face beyond, before and after the move.** -/
theorem beyond_readings (hI : StageInv K letters r) {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U) :
    ∃ R₂ rest R₁ : List RItem,
      Record.faceReading (r.faceWith (r.graph.leafKi d)) =
        R₂ ++ r.stretchItems (r.graph.R (r.graph.leafKi d)) ++ leafFar U ++ rest ++ R₁ ∧
      (r.leafEntries lk d U (r.faceWith (r.graph.leafKi d))).reverse.flatten =
        R₂ ++ r.stretchItems (r.graph.R (r.graph.leafKi d)) ++ r.leafNew lk d ++ rest ++ R₁ ∧
      itemsLetters r.program (((r.faceWith (r.graph.leafKi d)).2.1.drop (r.leafIdx d + 1)).flatten) =
        itemsLetters r.program R₂ ∧
      itemsLetters r.program (((r.faceWith (r.graph.leafKi d)).2.1).flatten) =
        itemsLetters r.program (R₂ ++ r.stretchItems (r.graph.R (r.graph.leafKi d)) ++ leafFar U ++ rest ++ R₁) := by
  set ki := r.graph.leafKi d
  set Y := r.faceWith ki
  set Es := Y.2.1
  set i := r.leafIdx d
  set S := r.stretchItems (r.graph.R ki)
  obtain ⟨e, rest, he, hdrop⟩ := hF.farItem
  have hi : i < Es.length := by
    rw [hI.facesNodup.2.2 Y hF.beyond.1]; exact List.idxOf_lt_length_of_mem hF.beyond.2.1
  have hei : Es[i] = e := by
    have := List.getElem?_eq_getElem hi
    rw [he] at this; exact (Option.some.inj this).symm
  have hEs : Es = Es.take i ++ e :: Es.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i Es]
    rw [List.drop_eq_getElem_cons hi, hei]
  -- the entry of `P_z` starts with the stretch
  have hki : Y.1[i]'(by rw [hI.facesNodup.2.2 Y hF.beyond.1] at hi; exact hi) = ki :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hF.beyond.2.1)
  have hpre : S <+: e := by
    have hmem : (ki, e) ∈ Y.1.zip Es := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by rw [List.length_zip]; rw [hI.facesNodup.2.2 Y hF.beyond.1] at hi ⊢; omega, ?_⟩
      simp only [List.getElem_zip, hki, hei]
    exact hI.entriesStart Y hF.beyond.1 _ hmem
  have hS : e.take (r.leafMF d) = S := by
    obtain ⟨t, rfl⟩ := hpre; exact List.take_left
  have he' : e = S ++ (leafFar U ++ rest) := by
    rw [← hS, ← hdrop, List.take_append_drop]
  -- the far side of `U` is no other item of the face
  have hYnd : ((Es.take i).flatten ++ (S ++ (leafFar U ++ rest)) ++ (Es.drop (i + 1)).flatten).map RItem.ks |>.Nodup := by
    have h₀ := (List.nodup_append.mp (List.nodup_append.mp (items_blocks_nodup hI hF)).1).2.1
    have e₀ : Y.2.1.flatten = (Es.take i).flatten ++ (S ++ (leafFar U ++ rest)) ++ (Es.drop (i + 1)).flatten := by
      show Es.flatten = _
      conv_lhs => rw [hEs]
      rw [List.flatten_append, List.flatten_cons, ← he', List.append_assoc]
    rw [← e₀]; exact h₀
  have notFar : ∀ l : List RItem, (∀ it ∈ l, RItem.ks it ∈ ((Es.take i).flatten ++ S ++ rest ++
      (Es.drop (i + 1)).flatten).map RItem.ks) →
      ∀ it ∈ l, ∀ k p inv, U = some (k, p, inv) → ¬ (it.key = k ∧ it.side = some true) := by
    intro l hl it hit k p inv hU ⟨hk, hsd⟩
    have hin := hl it hit
    have hfar : RItem.ks it = RItem.ks ⟨k, some true, p⟩ := by simp [RItem.ks, hk, hsd]
    rw [hfar] at hin
    rw [hU] at hYnd
    simp only [leafFar, List.singleton_append] at hYnd
    have p : ((Es.take i).flatten ++ (S ++ (⟨k, some true, p⟩ :: rest)) ++ (Es.drop (i + 1)).flatten).Perm
        (⟨k, some true, p⟩ :: ((Es.take i).flatten ++ S ++ rest ++ (Es.drop (i + 1)).flatten)) := by
      have e1 : (Es.take i).flatten ++ (S ++ (⟨k, some true, p⟩ :: rest)) ++ (Es.drop (i + 1)).flatten =
          ((Es.take i).flatten ++ S) ++ ⟨k, some true, p⟩ :: (rest ++ (Es.drop (i + 1)).flatten) := by simp
      rw [e1]
      refine List.perm_middle.trans ?_
      simp
    have hnd := (p.map RItem.ks).nodup_iff.mp hYnd
    rw [List.map_cons] at hnd
    exact (List.nodup_cons.mp hnd).1 hin
  have mem_of : ∀ (l : List RItem) (it : RItem), it ∈ l → (∀ y ∈ l, y ∈ (Es.take i).flatten ++ S ++ rest ++
      (Es.drop (i + 1)).flatten) → RItem.ks it ∈ ((Es.take i).flatten ++ S ++ rest ++
      (Es.drop (i + 1)).flatten).map RItem.ks := fun l it hit hsub => List.mem_map_of_mem (hsub it hit)
  have dsT : ((Es.take i).map (dropSide U true)) = Es.take i := by
    refine (List.map_congr_left fun x hx => dropSide_eq_self (notFar x fun it hit =>
      mem_of x it hit (fun y hy => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatten.mpr ⟨x, hx, hy⟩)))))).trans (List.map_id _)
  have dsD : ((Es.drop (i + 1)).map (dropSide U true)) = Es.drop (i + 1) := by
    refine (List.map_congr_left fun x hx => dropSide_eq_self (notFar x fun it hit =>
      mem_of x it hit (fun y hy => List.mem_append_right _
        (List.mem_flatten.mpr ⟨x, hx, hy⟩)))).trans (List.map_id _)
  have dsE : dropSide U true e = S ++ rest := by
    rw [he', dropSide_append, dropSide_append]
    rw [dropSide_eq_self (notFar S fun it hit => mem_of S it hit (fun y hy =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hy)))),
      dropSide_eq_self (notFar rest fun it hit => mem_of rest it hit (fun y hy =>
      List.mem_append_left _ (List.mem_append_right _ hy)))]
    rcases U with _ | ⟨k, p, inv⟩
    · rfl
    · simp [dropSide, leafFar, isSide]
  have hlen : (Es.take i).length = i := List.length_take_of_le (by omega)
  refine ⟨(Es.drop (i + 1)).reverse.flatten, rest, (Es.take i).reverse.flatten, ?_, ?_, ?_, ?_⟩
  · show Es.reverse.flatten = _
    conv_lhs => rw [hEs]
    rw [List.reverse_append, List.reverse_cons, List.flatten_append, List.flatten_append, he']
    simp [List.append_assoc]
  · unfold Record.leafEntries
    show ((Es.map (dropSide U true)).modify i _).reverse.flatten = _
    conv_lhs => rw [hEs]
    rw [List.map_append, List.map_cons, dsT, dsD, dsE]
    have hm := modify_middle (fun e => e.take (r.leafMF d) ++ r.leafNew lk d ++ e.drop (r.leafMF d))
      (Es.take i) (Es.drop (i + 1)) (S ++ rest)
    rw [hlen] at hm
    rw [hm, List.reverse_append, List.reverse_cons, List.flatten_append, List.flatten_append]
    have hmF : r.leafMF d = S.length := rfl
    rw [hmF, List.take_left, List.drop_left]
    simp [List.append_assoc]
  · exact (itemsLetters_perm _ (flatten_reverse_perm _)).symm
  · have e₁ : Es.flatten = (Es.take i).flatten ++ e ++ (Es.drop (i + 1)).flatten := by
      conv_lhs => rw [hEs]
      rw [List.flatten_append, List.flatten_cons, List.append_assoc]
    show itemsLetters r.program Es.flatten = _
    refine itemsLetters_perm _ ?_
    rw [e₁, he']
    have p₁ := (flatten_reverse_perm (Es.drop (i + 1))).symm
    have p₂ := (flatten_reverse_perm (Es.take i)).symm
    refine (List.Perm.trans ?_ (p₁.append (List.Perm.append_left (S ++ (leafFar U ++ rest)) p₂))).trans ?_
    · have h1 : ((Es.take i).flatten ++ ((S ++ (leafFar U ++ rest)) ++ (Es.drop (i + 1)).flatten)).Perm
          (((S ++ (leafFar U ++ rest)) ++ (Es.drop (i + 1)).flatten) ++ (Es.take i).flatten) := List.perm_append_comm
      have h2 : (((S ++ (leafFar U ++ rest)) ++ (Es.drop (i + 1)).flatten) ++ (Es.take i).flatten).Perm
          (((Es.drop (i + 1)).flatten ++ (S ++ (leafFar U ++ rest))) ++ (Es.take i).flatten) :=
        List.perm_append_comm.append_right _
      simpa [List.append_assoc] using h1.trans h2
    · simp [List.append_assoc]

end SymPlGH.Paper.Section14Record
