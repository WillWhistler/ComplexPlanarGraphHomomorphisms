module

public import SymPlGH.Paper.Section14RecordMoveWLPInvProgOn

/-!
# The reading of the face beyond, cut at the far side of `U` (proof of Lemma 14.23)

At an unshaded doubled leaf the reading of the face beyond is the items before the far side of `U` (the entries after
that of `P_z` and the items of the stretch on the edge before `P_z`, `Record.wlpPre`), the far side of `U`, and the
items after it (the rest of the entry of `P_z` and the entries before it, `Record.wlpSuf`). After the move the new
items stand in place of the far side (`beyond_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {lk : LeafEmission} {r : Record} {d : ℕ} {K : RecordKit} {letters : List ℕ}

/-- **The reading of the face beyond, before and after the move**, cut at the far side of `U`: the items before it
(`Record.wlpPre`), the far side or the new items, and the items after it (`Record.wlpSuf`). -/
theorem beyond_split (hI : StageInv K letters r) {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    Record.faceReading (r.faceWith (r.graph.leafKi d)) = r.wlpPre d ++ leafFar U ++ r.wlpSuf d U ∧
      (r.leafEntries lk d U (r.faceWith (r.graph.leafKi d))).reverse.flatten =
        r.wlpPre d ++ r.leafNew lk d ++ r.wlpSuf d U := by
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
  have hpre' : r.wlpPre d = (Es.drop (i + 1)).reverse.flatten ++ S := rfl
  have hsuf' : r.wlpSuf d U = rest ++ (Es.take i).reverse.flatten := by
    show ((Es.getD i []).drop (r.leafMF d)).drop (wlpUSide U) ++ (Es.take i).reverse.flatten = _
    rw [List.getD_eq_getElem _ _ hi, hei, hdrop]
    rcases U with _ | ⟨k, p, inv⟩ <;> rfl
  rw [hpre', hsuf']
  refine ⟨?_, ?_⟩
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

end SymPlGH.Paper.Section14Record
