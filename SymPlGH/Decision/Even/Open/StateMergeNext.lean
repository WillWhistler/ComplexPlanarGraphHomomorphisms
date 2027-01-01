module

public import SymPlGH.Decision.Even.Open.StateMergeOuterMap

/-!
# The invariant after the merge of a white bigon

Lemma 14.5, Theorem 42.1 and Theorem 14.10 (the unshaded bigon): the state after the
merge of a white bigon (`OState.mgNext`) keeps the invariant of the open state (`StateInv.mgNext`). The outer region
stays plane (`MergeData.mg_outer_ok`): with two pieces the outer map is the composite of the old one with the old map of
the disk; with one piece the replaced block lies in one of the two intervals between the marks, whose map becomes the
composite, the other map kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Next

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat move in
/-- **The outer region after the merge is plane.** -/
theorem MergeData.mg_outer_ok : (st.mgNext Kt move).OuterPlane Kt PM := by
  have hor := dat.mg_outerReading inv move
  have hom : (st.mgNext Kt move).outerMap = st.mgOuterMap pl Kt := rfl
  have hlw : (st.mgNext Kt move).legWord = st.legWord := rfl
  have hp : (st.mgNext Kt move).pieces = st.pieces.map (Piece.pullTo (move.cut st.C).flag) := rfl
  have old := inv.outer_ok
  unfold OState.OuterPlane at old ⊢
  rw [hp]
  by_cases hz : st.mgKz pl ∈ (facePieces st.pieces).flatten
  · obtain ⟨X, Y, e₁, e₂⟩ := dat.outer_replace inv hz
    have hmap : st.mgOuterMap pl Kt = st.mgCompose pl Kt (itemLegs st.frame.outerReading)
        (itemLegs (st.mgOuterReading pl)) st.outerMap := by
      unfold OState.mgOuterMap
      rw [ite_eq_left hz]
    have OL : itemLegs st.frame.outerReading = itemLegs X ++ stackSecond pl.ps ++ itemLegs Y := by
      rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl]
    have NL : itemLegs (st.mgOuterReading pl) = itemLegs X ++ pl.a ++ itemLegs Y := by
      rw [e₂, itemLegs_append, itemLegs_append, itemLegs_map_inl]
    obtain ⟨hnd, hdd, hdisj⟩ := dat.outer_beyond_legs inv e₁
    have hD := dat.disk_mem inv
    have hread := (dat.readX inv).2.2
    rcases inv.pieces_shape with ⟨P, h, -, hm₂⟩ | ⟨P₁, P₂, h, -, -⟩
    · rw [h] at old ⊢
      obtain ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩ := old
      simp only [List.map_cons, List.map_nil]
      rw [hor, hom, hlw, hmap]
      have m₂ : Sum.inr markTwo ∈ X ∨ Sum.inr markTwo ∈ Y := by
        have hm : Sum.inr markTwo ∈ st.frame.outerReading := by
          rw [Frame.outerReading_one (fr := st.frame) h]
          exact List.mem_rotate.mpr hm₂
        rw [e₁] at hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact .inl hm
          · exact absurd hm (inr_not_mem_map_inl _ _)
        · exact .inr hm
      have hR' : st.outerMap = fun l₀ => g₁ (l₀.take k) * g₂ (l₀.drop k) := funext hR
      have ndNL : (itemLegs (st.mgOuterReading pl)).Nodup := by rw [NL]; exact hnd
      have offNL : ∀ n ∈ itemLegs (st.mgOuterReading pl), n ∉ stackSecond pl.ps := fun n hn hd' => by
        rw [NL] at hn
        exact hdisj n hd' hn
      by_cases hX2 : Sum.inr markTwo ∈ X
      · -- the second mark lies before the block: the second interval holds it
        have pm : (fun x : Item => decide (x ≠ Sum.inr markTwo)) (Sum.inr markTwo) = false := by simp
        have tw : ∀ Z : List Item, (X ++ Z ++ Y).takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) =
            X.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) := fun Z => by
          rw [List.append_assoc]
          exact takeWhile_append_of_not (p := fun x : Item => decide (x ≠ Sum.inr markTwo)) (a := Sum.inr markTwo) pm _
            hX2
        rw [e₁, tw] at hk
        have hkle : k ≤ (itemLegs X).length := by
          rw [hk]
          conv_rhs => rw [← List.takeWhile_append_dropWhile (p := fun x => decide (x ≠ Sum.inr markTwo)) (l := X)]
          rw [itemLegs_append, List.length_append]
          omega
        set O₁ := (itemLegs X).take k with hO₁def
        set A₂ := (itemLegs X).drop k with hA₂def
        have hO₁ : O₁.length = k := by simp only [hO₁def, List.length_take]; omega
        have OL' : itemLegs st.frame.outerReading = O₁ ++ (A₂ ++ stackSecond pl.ps ++ itemLegs Y) := by
          rw [OL, hO₁def, hA₂def]
          conv_lhs => rw [← List.take_append_drop k (itemLegs X)]
          simp only [List.append_assoc]
        have NL' : itemLegs (st.mgOuterReading pl) = O₁ ++ (A₂ ++ pl.a ++ itemLegs Y) := by
          rw [NL, hO₁def, hA₂def]
          conv_lhs => rw [← List.take_append_drop k (itemLegs X)]
          simp only [List.append_assoc]
        refine ⟨k, fun l₁ => if l₁.length = O₁.length then g₁ l₁ else 0,
          st.mgCompose pl Kt (A₂ ++ stackSecond pl.ps ++ itemLegs Y) (A₂ ++ pl.a ++ itemLegs Y) g₂, ?_, ?_, ?_, ?_⟩
        · rw [e₂, tw, hk]
        · rw [NL', List.take_left' hO₁]
          rw [OL', List.take_left' hO₁] at h₁
          exact PM.ext h₁ fun l₁ hl₁ => by
            rw [ite_eq_left (by rw [← hl₁.length_eq]; simp [OState.legWord])]
        · rw [NL', List.drop_left' hO₁]
          rw [OL', List.drop_left' hO₁] at h₂
          rw [NL'] at ndNL offNL
          exact st.mgCompose_mem pl Kt PM h₂ hD hread (List.nodup_append.mp ndNL).2.1 hdd
            fun n hn h' => offNL n (List.mem_append_right _ h') hn
        · intro l
          rw [hR', NL', OL', ← hO₁]
          rw [NL'] at ndNL offNL
          refine st.mgCompose_mul pl Kt O₁ _ _ g₁ g₂ l ndNL (fun n hn => offNL n (List.mem_append_left _ hn))
            (fun n hn => ?_) (fun n hn => List.mem_append_left _ (List.mem_append_right _ hn))
          rcases List.mem_append.mp hn with hn | hn
          · rcases List.mem_append.mp hn with hn | hn
            · exact .inr (List.mem_append_left _ (List.mem_append_left _ hn))
            · exact .inl hn
          · exact .inr (List.mem_append_right _ hn)
      · -- the second mark lies after the block: the first interval holds it
        have hY2 : Sum.inr markTwo ∈ Y := m₂.resolve_left hX2
        have allX : ∀ x ∈ X, (fun x : Item => decide (x ≠ Sum.inr markTwo)) x = true := fun x hx => by
          simp only [ne_eq, decide_eq_true_eq]
          rintro rfl
          exact hX2 hx
        have allZ : ∀ (l : List ℕ), ∀ x ∈ l.map (Sum.inl : ℕ → Item),
            (fun x : Item => decide (x ≠ Sum.inr markTwo)) x = true := fun l x hx => by
          obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
          simp
        have tw : ∀ l : List ℕ, (X ++ l.map Sum.inl ++ Y).takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) =
            X ++ l.map Sum.inl ++ Y.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) := fun l => by
          rw [List.append_assoc, List.takeWhile_append_of_pos allX, List.takeWhile_append_of_pos (allZ l),
            List.append_assoc]
        rw [e₁, tw] at hk
        set tY := Y.takeWhile (fun x => decide (x ≠ Sum.inr markTwo)) with htY
        set dY := Y.dropWhile (fun x => decide (x ≠ Sum.inr markTwo)) with hdY
        have hY : itemLegs Y = itemLegs tY ++ itemLegs dY := by
          rw [← itemLegs_append, htY, hdY, List.takeWhile_append_dropWhile]
        set O₁ := itemLegs X ++ stackSecond pl.ps ++ itemLegs tY with hO₁def
        set N₁ := itemLegs X ++ pl.a ++ itemLegs tY with hN₁def
        have hO₁ : O₁.length = k := by
          rw [hk, hO₁def, itemLegs_append, itemLegs_append, itemLegs_map_inl]
        have OL' : itemLegs st.frame.outerReading = O₁ ++ itemLegs dY := by
          rw [OL, hY, hO₁def]
          simp only [List.append_assoc]
        have NL' : itemLegs (st.mgOuterReading pl) = N₁ ++ itemLegs dY := by
          rw [NL, hY, hN₁def]
          simp only [List.append_assoc]
        refine ⟨N₁.length, st.mgCompose pl Kt O₁ N₁ g₁,
          fun l₂ => if l₂.length = (itemLegs dY).length then g₂ l₂ else 0, ?_, ?_, ?_, ?_⟩
        · rw [e₂, tw, hN₁def, itemLegs_append, itemLegs_append, itemLegs_map_inl]
        · rw [NL', List.take_left' rfl]
          rw [OL', List.take_left' hO₁] at h₁
          rw [NL', hN₁def] at ndNL offNL
          rw [hO₁def] at h₁
          rw [hO₁def, hN₁def]
          exact st.mgCompose_mem pl Kt PM h₁ hD hread (List.nodup_append.mp ndNL).1 hdd
            fun n hn h' => offNL n (List.mem_append_left _ h') hn
        · rw [NL', List.drop_left' rfl]
          rw [OL', List.drop_left' hO₁] at h₂
          exact PM.ext h₂ fun l₂ hl₂ => by
            rw [ite_eq_left (by rw [← hl₂.length_eq]; simp [OState.legWord])]
        · intro l
          rw [hR', NL', OL', ← hO₁]
          rw [NL'] at ndNL offNL
          refine st.mgCompose_mul' pl Kt O₁ N₁ (itemLegs dY) g₁ g₂ l ndNL
            (fun n hn => offNL n (List.mem_append_right _ hn)) (fun n hn => ?_) (fun n hn => ?_)
          · rw [hO₁def] at hn
            rw [hN₁def]
            rcases List.mem_append.mp hn with hn | hn
            · rcases List.mem_append.mp hn with hn | hn
              · exact .inr (List.mem_append_left _ (List.mem_append_left _ hn))
              · exact .inl hn
            · exact .inr (List.mem_append_right _ hn)
          · rw [hN₁def]
            exact List.mem_append_left _ (List.mem_append_right _ hn)
    · rw [h] at old ⊢
      simp only [List.map_cons, List.map_nil]
      rw [hor, hom, hlw, hmap, NL, OL]
      change PM.mem (st.legWord (itemLegs st.frame.outerReading)) st.outerMap at old
      rw [OL] at old
      exact st.mgCompose_mem pl Kt PM old hD hread hnd hdd hdisj
  · have hmap : st.mgOuterMap pl Kt = st.outerMap := by
      unfold OState.mgOuterMap
      rw [ite_eq_right hz]
    rw [inv.mgOuterReading_same hz] at hor
    rcases inv.pieces_one_two with ⟨P, h⟩ | ⟨P₁, P₂, h⟩
    · rw [h] at old ⊢
      simp only [List.map_cons, List.map_nil]
      rw [hor, hom, hlw, hmap]
      exact old
    · rw [h] at old ⊢
      simp only [List.map_cons, List.map_nil]
      rw [hor, hom, hlw, hmap]
      exact old

include inv dat move in
/-- **The invariant after the merge of a white bigon** (Theorem 14.10): the state after the merge keeps
the invariant of the open state. -/
theorem StateInv.mgNext : StateInv Kt letters decs PM (st.mgNext Kt move) where
  records := dat.mg_records inv move
  cname_inj := dat.mg_cname_inj inv move
  cname_mark := dat.mg_cname_mark inv move
  corners := dat.mg_corners inv move
  items := dat.mg_items inv move
  seg_items := dat.mg_seg_items inv move
  tree_ok := dat.mg_tree_ok inv move
  leaves_nodup := dat.mg_leaves_nodup inv move
  marks_left := dat.mg_marks_left inv move
  fringe_ok := MergeData.mg_fringe_ok inv move
  piece_ok := MergeData.mg_piece_ok inv move
  legs_nodup := inv.legs_nodup.filter _
  legs_obj := dat.mg_legs_obj inv move
  region_mem := dat.mg_region_mem inv move
  inner_marks := dat.mg_inner_marks inv move
  pieces_shape := dat.mg_pieces_shape inv move
  outer_ok := dat.mg_outer_ok inv move
  sel := dat.mg_sel inv move

include inv dat move in
/-- **The merge keeps each mark read once by the outer region**: the outer reading only trades legs. -/
theorem OState.MarksOnce.mgNext (h : st.MarksOnce) : (st.mgNext Kt move).MarksOnce := by
  by_cases hz : st.mgKz pl ∈ (facePieces st.pieces).flatten
  · obtain ⟨X, Y, e₁, e₂⟩ := dat.outer_replace inv hz
    exact h.of_legs e₁ (by rw [dat.mg_outerReading inv move, e₂])
  · exact h.of_eq (by rw [dat.mg_outerReading inv move, inv.mgOuterReading_same hz])

include move in
/-- The merge keeps the tree pieces. -/
theorem OState.RootsFirst.mgNext (h : st.RootsFirst) : (st.mgNext Kt move).RootsFirst :=
  h.of_subset fun _ ht => mem_pullTo_tree (move.cut st.C).flag ht

end Next

end SymPlGH.Decision.Even.Open
