module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvCorner
public import SymPlGH.Paper.Section14RecordMoveShadedInvKeyed

/-!
# The shaded doubled leaf on records: the items before the steps (Lemma 14.9(b), proof of Lemma 14.23)

Before the re-rooting and the steps of the normal forms, the items of the readings after the shaded doubled leaf are
the old items of the faces other than `W` and the items of the new entries of the merged face (`Record.slS`): the
old items of `W` but those of the entries of `R d` and `L d`, with the items of the graft of the hub and the white
corner of the hub. The entry of `R d` is the stretch `B` on the edge of `d` and the white corner of the hub, that of
`L d` the stretch `A` on the edge of `L d` and the white corner of the leaf. So, counted by key and side, these items
with `B`, `A` and the white corner of the leaf are the old items with those of the graft of the hub
(`Record.sl_pre_count`). The items after the move lie among the items before the steps, re-keyed, through the steps
(`Record.sl_allItems_sub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Lists -/

theorem flatMap_mapIdx_gen_sl {α β γ : Type} (p : β → List γ) :
    ∀ (l : List α) (g : ℕ → α → β), (l.mapIdx g).flatMap p = (l.mapIdx fun i a => p (g i a)).flatten
  | [], _ => rfl
  | a :: l, g => by
    rw [List.mapIdx_cons, List.mapIdx_cons, List.flatMap_cons, List.flatten_cons,
      flatMap_mapIdx_gen_sl p l (fun i => g (i + 1))]

theorem flatten_mapIdx_sublist_sl {α β : Type} :
    ∀ (l : List α) (u w : ℕ → α → List β), (∀ i a, (u i a).Sublist (w i a)) →
      ((l.mapIdx u).flatten).Sublist ((l.mapIdx w).flatten)
  | [], _, _, _ => List.Sublist.slnil
  | a :: l, u, w, h => by
    rw [List.mapIdx_cons, List.mapIdx_cons, List.flatten_cons, List.flatten_cons]
    exact (h 0 a).append (flatten_mapIdx_sublist_sl l (fun i => u (i + 1)) (fun i => w (i + 1)) fun i a => h (i + 1) a)

theorem applyAll_flatten_mapIdx_sl {α : Type} (steps : List NormStep) (f : RItem → RItem) :
    ∀ (l : List α) (q : ℕ → α → List RItem), NormStep.applyAll steps (((l.mapIdx q).flatten).map f) =
      (l.mapIdx fun i a => NormStep.applyAll steps ((q i a).map f)).flatten
  | [], _ => by simp [NormStep.applyAll_nil_items]
  | a :: l, q => by
    rw [List.mapIdx_cons, List.mapIdx_cons, List.flatten_cons, List.flatten_cons, List.map_append,
      Record.applyAll_append_items, applyAll_flatten_mapIdx_sl steps f l (fun i => q (i + 1))]

theorem mapIdx_const_sl {α β : Type} (Y : α → β) :
    ∀ (l : List α) (g : ℕ → α → β), (∀ i a, g i a = Y a) → l.mapIdx g = l.map Y
  | [], _, _ => rfl
  | a :: l, g, h => by
    rw [List.mapIdx_cons, List.map_cons, h, mapIdx_const_sl Y l (fun i => g (i + 1)) fun i a => h (i + 1) a]

theorem ksCount_mapIdx_ite_sl {α : Type} (v : ℕ × Option Bool) (X : List RItem) (Y : α → List RItem) :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length),
      ksCount v ((l.mapIdx fun i a => if i = j then X else Y a).flatten) + ksCount v (Y l[j]) =
        ksCount v (l.flatMap Y) + ksCount v X
  | [], _, hj => by simp at hj
  | a :: l, 0, _ => by
    rw [List.mapIdx_cons, List.flatten_cons, List.flatMap_cons, ksCount_append, ksCount_append]
    have e : (l.mapIdx fun i a => if i + 1 = 0 then X else Y a) = l.map Y :=
      mapIdx_const_sl Y l _ fun i a => by simp
    simp only [↓reduceIte, List.getElem_cons_zero]
    rw [e, List.flatMap_def]
    omega
  | a :: l, j + 1, hj => by
    have ih := ksCount_mapIdx_ite_sl v X Y l j (by simpa using hj)
    rw [List.mapIdx_cons, List.flatten_cons, List.flatMap_cons, ksCount_append, ksCount_append]
    simp only [Nat.zero_ne_add_one, ↓reduceIte, List.getElem_cons_succ, Nat.add_right_cancel_iff]
    omega

/-- **A list of at least three entries**: its first, its middle and its last two. -/
theorem list_head_mid_two {α : Type} (l : List (List α)) (h : 3 ≤ l.length) :
    l = l.headD [] :: (l.drop 1).dropLast.dropLast ++ [l.getD (l.length - 2) [], l.getLastD []] := by
  match l, h with
  | a :: b :: c :: t, _ =>
    have e : (b :: c :: t) = (b :: c :: t).dropLast.dropLast ++
        [(b :: c :: t).getD ((b :: c :: t).length - 2) [], (b :: c :: t).getLastD []] := by
      apply List.ext_getElem
      · simp only [List.length_append, List.length_dropLast, List.length_cons, List.length_nil]; omega
      · intro i h₁ h₂
        have hl : (b :: c :: t).length = t.length + 2 := by simp
        by_cases hi : i < t.length
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_dropLast]
        · rw [List.getElem_append_right (by simp; omega)]
          have : i = t.length ∨ i = t.length + 1 := by simp at h₁; omega
          rcases this with rfl | rfl
          · simp [List.getD_eq_getElem?_getD]
          · simp [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    have e2 : (a :: b :: c :: t).getD ((a :: b :: c :: t).length - 2) [] =
        (b :: c :: t).getD ((b :: c :: t).length - 2) [] := by
      simp [List.getD_eq_getElem?_getD]
    have e3 : (a :: b :: c :: t).getLastD [] = (b :: c :: t).getLastD [] := by
      simp [List.getLastD_eq_getLast?, List.getLast?_cons]
    rw [e2, e3]
    simp only [List.headD_cons, List.drop_one, List.tail_cons, List.cons_append]
    exact congrArg (a :: ·) e

/-! ## The items before the steps -/

namespace Record

variable {r : Record} {d : ℕ}

/-- The items of the new entries of the merged face, before the steps. -/
def slB (r : Record) (d : ℕ) : List RItem := (r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast).flatten

/-- The items before the steps, at a face: the new entries of the merged face at `W`, the old items elsewhere. -/
def slP (r : Record) (d : ℕ) : ℕ → List ℕ × List (List RItem) × ℕ → List RItem :=
  fun i f => if i = Section14Record.faceOf r (r.graph.L d) then r.slB d else f.2.1.flatten

/-- **The items before the steps.** -/
def slS (r : Record) (d : ℕ) : List RItem := (r.faces.mapIdx (r.slP d)).flatten

section Sub

variable (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
  (scale : ℕ → ℕ) {r' : Record}

/-- **The items after the move lie among the items before the steps, re-keyed, through the steps.** -/
theorem sl_allItems_sub (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false) :
    r'.allItems.Sublist (NormStep.applyAll (r.slParts d).steps ((r.slS d).map (r.slRR d))) := by
  obtain ⟨c, hfa⟩ := shadedLeafOp_faces ops test scale h hf
  unfold Record.allItems Record.slS
  rw [hfa, flatMap_mapIdx_gen_sl, applyAll_flatten_mapIdx_sl]
  refine flatten_mapIdx_sublist_sl _ _ _ fun i f => ?_
  unfold Record.slP
  split
  · simp only [renumberFace, Record.slMents', Record.slMents, Record.slB, List.map_map]
    rw [applyAll_flatten]
    exact map_flatten_sublist (fun e => List.filter_sublist) _
  · simp only [Record.slFi, renumberFace]
    rw [applyAll_flatten]

end Sub

section Count

variable (hI : RunInv K r) (hFS : SLFaceShape r d)
  (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
  (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hdc : d < r.graph.count)

include hI hFS hRR hdc in
/-- **The entries of `R d` and `L d`**: the stretch `B` and the white corner of the hub, the stretch `A` and the
white corner of the leaf; with the first entry and the middle ones they make up `W`. -/
theorem sl_W_split :
    r.slEn d = (r.slEn d).headD [] :: ((r.slEn d).drop 1).dropLast.dropLast ++
      [r.slBs d ++ r.slSegR d, r.slA d ++ r.slSegU d] := by
  obtain ⟨M, hM0, hM⟩ := hFS.ends
  set g := endAt r.program (r.slW d) (r.graph.L d) with hg
  have hl : g.2.1.length = g.1.length := by
    simp only [hg, endAt, List.length_rotate]; exact hI.facesNodup.2.2 _ hFS.W_mem
  have hg1 : g.1.length = M.length + 2 := by rw [hM]; simp
  have hM1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM0
  have hEn : r.slEn d = g.2.1 := rfl
  have hn : 3 ≤ (r.slEn d).length := by rw [hEn]; omega
  have hsplit := list_head_mid_two (r.slEn d) hn
  have hW := hI.facesNodup.2.2 _ hFS.W_mem
  -- the pairs of the last two darts
  have pair : ∀ i (hi : i < g.1.length), (g.1[i], g.2.1[i]'(by omega)) ∈ (r.slW d).1.zip (r.slW d).2.1 :=
    fun i hi => zip_rotate_mem (r.slW d).1 (r.slW d).2.1 hW.symm _ i (by simp only [hg, endAt, List.length_rotate] at hi; omega)
  have hR : g.1[M.length]'(by omega) = r.graph.R d := by simp [hM]
  have hL : g.1[M.length + 1]'(by omega) = r.graph.L d := by simp [hM]
  have sR := hI.entriesStart _ hFS.W_mem _ (pair M.length (by omega))
  have sL := hI.entriesStart _ hFS.W_mem _ (pair (M.length + 1) (by omega))
  simp only [hR, hL] at sR sL
  have eR : r.graph.right.getD (r.graph.R d) 0 = d := (hRR d hdc).2
  have eL : r.graph.right.getD (r.graph.L d) 0 = r.graph.R (r.graph.L d) := rfl
  rw [eR] at sR
  rw [eL] at sL
  have hBs : r.stretchItems d = r.slBs d := rfl
  have hA : r.stretchItems (r.graph.R (r.graph.L d)) = r.slA d := rfl
  rw [hBs] at sR
  rw [hA] at sL
  have gR : g.2.1[M.length]'(by omega) = (r.slEn d).getD ((r.slEn d).length - 2) [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hEn]; omega)]
    simp only [Option.getD_some, hEn]
    congr 1; omega
  have gL : g.2.1[M.length + 1]'(by omega) = (r.slEn d).getLastD [] := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hEn]; omega)]
    simp only [Option.getD_some, hEn]
    congr 1; omega
  rw [gR] at sR
  rw [gL] at sL
  have e1 : (r.slEn d).getD ((r.slEn d).length - 2) [] = r.slBs d ++ r.slSegR d := by
    obtain ⟨T, hT⟩ := sR
    unfold Record.slSegR
    rw [← hT]; simp
  have e2 : (r.slEn d).getLastD [] = r.slA d ++ r.slSegU d := by
    obtain ⟨T, hT⟩ := sL
    unfold Record.slSegU
    rw [← hT]; simp
  rw [← e1, ← e2]
  exact hsplit

include hI hFS hRR hdc in
/-- **The items before the steps, counted**: with the stretches `B` and `A` and the white corner of the leaf, they
are the old items with those of the graft of the hub. -/
theorem sl_pre_count (v : ℕ × Option Bool) :
    ksCount v (r.slS d) + ksCount v (r.slBs d) + ksCount v (r.slA d) + ksCount v (r.slSegU d) =
      ksCount v r.allItems + ksCount v (r.slGh d).ritems := by
  have hc := ksCount_mapIdx_ite_sl v (r.slB d) (fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten) r.faces
    _ hFS.W_lt
  have hW : r.faces[Section14Record.faceOf r (r.graph.L d)]'hFS.W_lt = r.slW d := (slW_eq_getElem hFS).symm
  rw [hW] at hc
  have hS : r.slS d = (r.faces.mapIdx fun i f => if i = Section14Record.faceOf r (r.graph.L d) then r.slB d
      else f.2.1.flatten).flatten := rfl
  have hA : r.allItems = r.faces.flatMap fun f => f.2.1.flatten := rfl
  have hrot : ksCount v (r.slW d).2.1.flatten = ksCount v (r.slEn d).flatten := by
    have := (((List.rotate_perm (r.slW d).2.1 ((r.slW d).1.idxOf (r.graph.L d) + 1)).flatten).map
      RItem.kside).count_eq v
    exact this.symm
  have hsplit := sl_W_split hI hFS hRR hdc
  have cW : ksCount v (r.slEn d).flatten = ksCount v ((r.slEn d).headD []) +
      ksCount v (((r.slEn d).drop 1).dropLast.dropLast).flatten + ksCount v (r.slBs d) + ksCount v (r.slSegR d) +
      ksCount v (r.slA d) + ksCount v (r.slSegU d) := by
    conv_lhs => rw [hsplit]
    simp only [List.cons_append, List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil,
      ksCount_append]
    omega
  have cB : ksCount v (r.slB d) = ksCount v ((r.slEn d).headD []) + ksCount v (r.slGh d).ritems +
      ksCount v (r.slSegR d) + ksCount v (((r.slEn d).drop 1).dropLast.dropLast).flatten := by
    simp only [Record.slB, Record.slE₁, List.flatten_cons, ksCount_append]
  rw [hS, hA]
  rw [← hA] at hc ⊢
  omega

end Count

end Record

end SymPlGH.Paper.Section14Record
