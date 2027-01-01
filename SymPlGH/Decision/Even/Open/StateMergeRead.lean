module

public import SymPlGH.Decision.Even.Open.StateMergeGeo

/-!
# The readings of the faces around the merge of a white bigon

Theorem 14.10, on the open state: which faces read which legs,
before and after the merge of a white bigon.

* `StateInv.seg_leg_face`: a face reading a leg of a white corner holds the dart after which it turns into that corner;
  so the legs of a white corner are read by one face only (the legs of the white corners and of the fringes are the
  legs of distinct trees, `StateInv.seg_leg_unique`, `StateInv.seg_leg_not_fringe`).
* `StateInv.mgReading_same`, `MergeData.reading_beyond`: after the merge the faces other than the face beyond the stem
  of the deleted `P` read as before; that face reads the first side of the root strip of `x` where it read the second
  sides of the stack.
* `MergeData.reading_off_disk`, `MergeData.reading_off_beyond`: no other face reads the legs of the disk, and no face
  but the face beyond the stem reads the second sides of the stack.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Legs of lists of items -/

/-- `n` is a leg of an item list exactly when the leg item `n` lies in it. -/
theorem mem_itemLegs {l : List Item} {n : ℕ} : n ∈ itemLegs l ↔ Sum.inl n ∈ l := by
  unfold itemLegs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, e⟩
    cases x with
    | inl m =>
        simp only [Sum.getLeft?_inl, Option.some.injEq] at e
        rw [← e]
        exact hx
    | inr m => simp at e
  · intro h
    exact ⟨_, h, rfl⟩

/-- The legs of a flattened mapped list are the flat map of the legs. -/
theorem itemLegs_flatten_map {α : Type} (f : α → List Item) :
    ∀ l : List α, itemLegs (l.map f).flatten = l.flatMap fun x => itemLegs (f x)
  | [] => rfl
  | x :: l => by
      rw [List.map_cons, List.flatten_cons, itemLegs_append, itemLegs_flatten_map f l, List.flatMap_cons]

/-- Two members of a list whose images share an element, in a list of all the images without repetition, are
equal. -/
theorem eq_of_mem_flatMap_nodup {α β : Type} (f : α → List β) {x : β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → x ∈ f a → x ∈ f b → a = b
  | [], _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | c :: l, h, a, b, ha, hb, hxa, hxb => by
      rw [List.flatMap_cons] at h
      have apart : ∀ y ∈ l, x ∈ f y → x ∈ f c → False := fun y hy h₁ h₂ =>
        (List.nodup_append.mp h).2.2 x h₂ x (List.mem_flatMap.mpr ⟨y, hy, h₁⟩) rfl
      rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
      · rw [ea, eb]
      · rw [ea] at hxa
        exact (apart b hb' hxb hxa).elim
      · rw [eb] at hxb
        exact (apart a ha' hxa hxb).elim
      · exact eq_of_mem_flatMap_nodup f (List.nodup_append.mp h).2.1 ha' hb' hxa hxb

/-! ### Items of a reading -/

namespace Deco

variable {D : Type} (dc : Deco D)

/-- An item of a run is an item of the entry of one of its pairs. -/
theorem mem_chain_pairs {x : Item} : ∀ (p : D) (L : List D), x ∈ dc.chain p L →
    ∃ pr ∈ pairsOf p L, x ∈ dc.entry pr.1 pr.2
  | _, [], h => absurd h List.not_mem_nil
  | p, w :: L, h => by
      rw [chain_cons, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨pr, hpr, hx⟩ := mem_chain_pairs w L h
        exact ⟨pr, List.mem_cons_of_mem _ hpr, hx⟩
      · exact ⟨(w, p), List.mem_cons_self, h⟩

/-- Faces whose entries agree along their darts read the same. -/
theorem reading_congr (dc' : Deco D) (L : List D) (h : ∀ w ∈ L, ∀ w' ∈ L, dc'.entry w w' = dc.entry w w') :
    dc'.reading L = dc.reading L := by
  cases L with
  | nil => rfl
  | cons w₀ L₀ =>
      have ne : w₀ :: L₀ ≠ [] := List.cons_ne_nil _ _
      simp only [reading, List.getLast?_eq_some_getLast ne]
      refine dc.chain_congr dc' _ _ fun w hw w' hw' => h w hw w' ?_
      rcases hw' with e | e
      · rw [e]
        exact List.getLast_mem ne
      · exact e

/-- **A replacement in the entry of one dart is a replacement in the run**: if the entries agree along the run except
at the dart `ra`, whose new entry replaces `Y` after `X` by `Y'`, the new run replaces `Y` by `Y'` in the old one. -/
theorem chain_replace_pairs (dc' : Deco D) (ra : D) (X Y Y' : List Item) : ∀ (p : D) (L : List D),
    ra ∈ L → L.Nodup →
    (∀ pr ∈ pairsOf p L, pr.1 ≠ ra → dc'.entry pr.1 pr.2 = dc.entry pr.1 pr.2) →
    (∀ pr ∈ pairsOf p L, pr.1 = ra →
      ∃ Z, dc.entry pr.1 pr.2 = X ++ Y ++ Z ∧ dc'.entry pr.1 pr.2 = X ++ Y' ++ Z) →
    ∃ A B, dc.chain p L = A ++ Y ++ B ∧ dc'.chain p L = A ++ Y' ++ B
  | p, [], h, _, _, _ => absurd h List.not_mem_nil
  | p, w :: L, hra, hnd, hsame, hrep => by
      have hnd' := List.nodup_cons.mp hnd
      have hsame' : ∀ pr ∈ pairsOf w L, pr.1 ≠ ra → dc'.entry pr.1 pr.2 = dc.entry pr.1 pr.2 :=
        fun pr hpr hne => hsame pr (by simp [pairsOf, hpr]) hne
      have hrep' : ∀ pr ∈ pairsOf w L, pr.1 = ra → ∃ Z, dc.entry pr.1 pr.2 = X ++ Y ++ Z ∧
          dc'.entry pr.1 pr.2 = X ++ Y' ++ Z := fun pr hpr he => hrep pr (by simp [pairsOf, hpr]) he
      simp only [chain_cons]
      by_cases hw : w = ra
      · subst hw
        have hrest : dc'.chain w L = dc.chain w L := chain_congr_pairs dc dc' w L fun pr hpr =>
          hsame' pr hpr fun e => hnd'.1 (e ▸ mem_pairsOf_fst hpr)
        obtain ⟨Z, h₁, h₂⟩ := hrep (w, p) (by simp [pairsOf]) rfl
        refine ⟨dc.chain w L ++ X, Z, ?_, ?_⟩
        · rw [h₁]
          simp only [List.append_assoc]
        · rw [hrest, h₂]
          simp only [List.append_assoc]
      · have hra' : ra ∈ L := (List.mem_cons.mp hra).resolve_left fun e => hw e.symm
        obtain ⟨A, B, h₁, h₂⟩ := chain_replace_pairs dc' ra X Y Y' w L hra' hnd'.2 hsame' hrep'
        refine ⟨A, B ++ dc.entry w p, ?_, ?_⟩
        · rw [h₁]
          simp only [List.append_assoc]
        · rw [h₂, hsame (w, p) (by simp [pairsOf]) hw]
          simp only [List.append_assoc]

end Deco

/-! ### The outer reading -/

/-- An item of the outer reading is an item of the reading of a piece. -/
theorem Frame.mem_outerReading {D : Type} {fr : Frame D} {x : Item} (h : x ∈ fr.outerReading) :
    ∃ P ∈ fr.pieces, x ∈ fr.dc.pieceReading P := by
  unfold Frame.outerReading at h
  split at h
  · rename_i P hp
    exact ⟨P, by rw [hp]; exact List.mem_cons_self, List.mem_rotate.mp h⟩
  · rename_i P₁ P₂ hp
    rcases List.mem_append.mp h with h | h
    · exact ⟨P₁, by rw [hp]; exact List.mem_cons_self, List.mem_rotate.mp h⟩
    · exact ⟨P₂, by rw [hp]; exact List.mem_cons_of_mem _ List.mem_cons_self, List.mem_rotate.mp h⟩
  · exact absurd h List.not_mem_nil

/-- With one or two pieces, an item of the reading of a piece is an item of the outer reading. -/
theorem Frame.mem_outerReading_of {D : Type} {fr : Frame D}
    (hs : (∃ P, fr.pieces = [P]) ∨ ∃ P₁ P₂, fr.pieces = [P₁, P₂]) {P : Piece D} (hP : P ∈ fr.pieces) {x : Item}
    (hx : x ∈ fr.dc.pieceReading P) : x ∈ fr.outerReading := by
  unfold Frame.outerReading
  rcases hs with ⟨P₀, hp⟩ | ⟨P₁, P₂, hp⟩
  · rw [hp] at hP ⊢
    rw [List.mem_singleton.mp hP] at hx
    exact List.mem_rotate.mpr hx
  · rw [hp] at hP ⊢
    rcases List.mem_cons.mp hP with e | hP
    · rw [e] at hx
      exact List.mem_append_left _ (List.mem_rotate.mpr hx)
    · rw [List.mem_singleton.mp hP] at hx
      exact List.mem_append_right _ (List.mem_rotate.mpr hx)

/-- Frames with the same pieces read the same when the pieces read the same. -/
theorem Frame.outerReading_congr_pieces {D : Type} {fr fr' : Frame D} (h₁ : fr.pieces = fr'.pieces)
    (h₂ : ∀ P ∈ fr.pieces, fr.dc.pieceReading P = fr'.dc.pieceReading P) : fr.outerReading = fr'.outerReading := by
  unfold Frame.outerReading
  rw [← h₁]
  rcases hp : fr.pieces with _ | ⟨P, _ | ⟨P₂, _ | ⟨P₃, rest⟩⟩⟩
  · rfl
  · rw [hp] at h₂
    show afterMark (fr.dc.pieceReading P) markOne = afterMark (fr'.dc.pieceReading P) markOne
    rw [h₂ P List.mem_cons_self]
  · rw [hp] at h₂
    show afterMark (fr.dc.pieceReading P) markOne ++ afterMark (fr.dc.pieceReading P₂) markTwo =
      afterMark (fr'.dc.pieceReading P) markOne ++ afterMark (fr'.dc.pieceReading P₂) markTwo
    rw [h₂ P List.mem_cons_self, h₂ P₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
  · rfl

/-- Every face piece list comes from a face piece. -/
theorem face_mem_of_mem_facePieces {E : Type} {L : List E} : ∀ {ps : List (Piece E)}, L ∈ facePieces ps →
    Piece.face L ∈ ps
  | [], h => absurd h List.not_mem_nil
  | .face ds :: ps, h => by
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (face_mem_of_mem_facePieces h)
  | .tree m t :: ps, h => List.mem_cons_of_mem _ (face_mem_of_mem_facePieces (ps := ps) h)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Which trees hold which legs -/

section Legs

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- The legs of all trees of the state are distinct. -/
theorem StateInv.objLegs_nodup : st.objLegs.Nodup := inv.legs_obj.nodup_iff.mpr inv.legs_nodup

include inv in
/-- A face other than a black face is a white cycle of the face walk. -/
theorem StateInv.white_face {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    IsCycleList (facePerm st.S) L ∧ ∀ x ∈ L, st.C.faceColour x = false := by
  rcases List.mem_append.mp hL with h | h
  · exact inv.records.whiteCycle L h
  · exact inv.records.outerCycle L h

include inv in
/-- Two root trees with a common leg are one. -/
theorem StateInv.tree_leg_unique {v v' : VRec D} (hv : v ∈ st.verts) (hv' : v' ∈ st.verts) {n : ℕ}
    (hn : n ∈ v.tree.legs) (hn' : n ∈ v'.tree.legs) : v = v' := by
  have nd := inv.objLegs_nodup
  unfold OState.objLegs at nd
  exact eq_of_mem_flatMap_nodup (fun v => v.tree.legs) (List.nodup_append.mp (List.nodup_append.mp nd).1).1 hv hv'
    hn hn'

include inv in
/-- A leg of a root tree is no leg of a fringe. -/
theorem StateInv.tree_leg_not_fringe {v : VRec D} (hv : v ∈ st.verts) {n : ℕ} (hn : n ∈ v.tree.legs) {f : D}
    (hf : f ∈ st.blacks.flatten) (hnf : n ∈ st.deco.fringeLegs f) : False := by
  have nd := inv.objLegs_nodup
  unfold OState.objLegs at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 n (List.mem_flatMap.mpr ⟨v, hv, hn⟩) n
    (List.mem_flatMap.mpr ⟨f, hf, hnf⟩) rfl

include inv in
/-- A leg of a root tree is no leg of a detached tree. -/
theorem StateInv.tree_leg_not_piece {v : VRec D} (hv : v ∈ st.verts) {n : ℕ} (hn : n ∈ v.tree.legs) {m : ℕ}
    {t : CTree} (ht : Piece.tree m t ∈ st.pieces) (hnt : n ∈ t.legs) : False := by
  have nd := inv.objLegs_nodup
  unfold OState.objLegs at nd
  exact (List.nodup_append.mp nd).2.2 n (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hn⟩)) n
    (List.mem_flatMap.mpr ⟨t, mem_treePieces ht, hnt⟩) rfl

include inv in
/-- **A leg of a white corner is a leg of the tree of its vertex**, at that corner. -/
theorem StateInv.seg_leg_tree {e : D} (he : st.black e = false) {n : ℕ} (hn : Sum.inl n ∈ st.seg e) :
    ∃ v ∈ st.verts, e ∈ v.ds ∧ n ∈ itemLegs (st.cornerItems e) ∧ n ∈ v.tree.legs := by
  obtain ⟨v, hv, hev⟩ := inv.record_exists e
  have hds : e ∈ v.ds := by
    have h : e ∈ v.root :: v.ds := by simpa [recordHas] using hev
    rcases List.mem_cons.mp h with h | h
    · have hb := inv.root_black hv
      rw [← h, he] at hb
      exact absurd hb (by decide)
    · exact h
  have hc : st.cornerItems e = st.seg e := by
    unfold OState.cornerItems
    rw [ite_eq_right (by rw [he]; decide)]
  have hni : n ∈ itemLegs (st.cornerItems e) := by
    rw [hc]
    exact mem_itemLegs.mpr hn
  refine ⟨v, hv, hds, hni, ?_⟩
  rw [CTree.legs_eq_items, inv.items v hv]
  change n ∈ itemLegs (v.ds.map st.cornerItems).flatten
  rw [itemLegs_flatten_map]
  exact List.mem_flatMap.mpr ⟨e, hds, hni⟩

include inv in
/-- **A leg lies in one white corner only.** -/
theorem StateInv.seg_leg_unique {e e' : D} (he : st.black e = false) (he' : st.black e' = false) {n : ℕ}
    (hn : Sum.inl n ∈ st.seg e) (hn' : Sum.inl n ∈ st.seg e') : e = e' := by
  obtain ⟨v, hv, hev, hni, hnv⟩ := inv.seg_leg_tree he hn
  obtain ⟨v', hv', hev', hni', hnv'⟩ := inv.seg_leg_tree he' hn'
  have hvv : v = v' := inv.tree_leg_unique hv hv' hnv hnv'
  subst hvv
  have nd := inv.objLegs_nodup
  unfold OState.objLegs at nd
  have ndT : (v.ds.flatMap fun x => itemLegs (st.cornerItems x)).Nodup := by
    have h := (List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).1 v hv
    rw [CTree.legs_eq_items, inv.items v hv] at h
    change (itemLegs (v.ds.map st.cornerItems).flatten).Nodup at h
    rwa [itemLegs_flatten_map] at h
  exact eq_of_mem_flatMap_nodup (fun x => itemLegs (st.cornerItems x)) ndT hev hev' hni hni'

include inv in
/-- **A leg of a white corner is no leg of a fringe.** -/
theorem StateInv.seg_leg_not_fringe {e : D} (he : st.black e = false) {n : ℕ} (hn : Sum.inl n ∈ st.seg e)
    {f : D} (hf : f ∈ st.blacks.flatten) (hnf : n ∈ st.deco.fringeLegs f) : False := by
  obtain ⟨v, hv, -, -, hnv⟩ := inv.seg_leg_tree he hn
  exact inv.tree_leg_not_fringe hv hnv hf hnf

include inv in
/-- The mate of a dart of a white face lies on a black face. -/
theorem StateInv.right_mem_blacks {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) {w : D}
    (hw : w ∈ L) : st.S.right w ∈ st.blacks.flatten := by
  have hb : st.C.faceColour (st.S.right w) = true := by
    rw [st.C.colourAcrossEdge, (inv.white_face hL).2 w hw]
    rfl
  obtain ⟨L', hL', h⟩ := inv.mem_blacks_of_colour hb
  exact List.mem_flatten.mpr ⟨L', hL', h⟩

include inv in
/-- **A face reading a leg of a white corner** holds the dart after which it turns into that corner. -/
theorem StateInv.seg_leg_face {e : D} (he : st.black e = false) {n : ℕ} (hn : Sum.inl n ∈ st.seg e)
    {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) (hr : Sum.inl n ∈ st.deco.reading L) :
    st.S.right e ∈ L := by
  obtain ⟨cyc, col⟩ := inv.white_face hL
  obtain ⟨w, hw, w', hw', hx⟩ := Deco.mem_reading hr
  unfold Deco.entry at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, e'⟩ := List.mem_map.mp h
    rw [Sum.inl.inj e'] at hm
    exact (inv.seg_leg_not_fringe he hn (inv.right_mem_blacks hL hw) hm).elim
  · have e' := inv.seg_leg_unique (inv.right_white cyc col hw').1 he h hn
    rw [← e', st.C.pairInvolutive]
    exact hw'

include inv in
/-- The legs of the fringes of a dart of a black face are distinct, and distinct darts have distinct fringe legs. -/
theorem StateInv.fringe_legs_ok : (∀ e ∈ st.blacks.flatten, (st.deco.fringeLegs e).Nodup) ∧
    ∀ e ∈ st.blacks.flatten, ∀ e' ∈ st.blacks.flatten, ∀ n ∈ st.deco.fringeLegs e, n ∈ st.deco.fringeLegs e' →
      e = e' := by
  have nd := inv.objLegs_nodup
  unfold OState.objLegs at nd
  have h := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  exact ⟨fun e he => (List.nodup_flatMap.mp h).1 e he, fun e he e' he' n hn hn' =>
    eq_of_mem_flatMap_nodup _ h he he' hn hn'⟩

include inv in
/-- The legs of a white corner are distinct. -/
theorem StateInv.seg_legs_nodup {e : D} (he : st.black e = false) : (itemLegs (st.seg e)).Nodup := by
  obtain ⟨v, hv, hev⟩ := inv.record_exists e
  have hds : e ∈ v.ds := by
    have h : e ∈ v.root :: v.ds := by simpa [recordHas] using hev
    rcases List.mem_cons.mp h with h | h
    · have hb := inv.root_black hv
      rw [← h, he] at hb
      exact absurd hb (by decide)
    · exact h
  have hc : st.cornerItems e = st.seg e := by
    unfold OState.cornerItems
    rw [ite_eq_right (by rw [he]; decide)]
  have nd := inv.objLegs_nodup
  unfold OState.objLegs at nd
  have h := (List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).1 v hv
  rw [CTree.legs_eq_items, inv.items v hv] at h
  change (itemLegs (v.ds.map st.cornerItems).flatten).Nodup at h
  rw [itemLegs_flatten_map] at h
  have := (List.nodup_flatMap.mp h).1 e hds
  rwa [hc] at this

include inv in
/-- **The legs read by a white face are distinct.** -/
theorem StateInv.reading_legs_nodup {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    (itemLegs (st.deco.reading L)).Nodup := by
  obtain ⟨cyc, col⟩ := inv.white_face hL
  obtain ⟨fnd, funiq⟩ := inv.fringe_legs_ok
  have white : ∀ w' ∈ L, st.black (st.S.right w') = false := fun w' hw' => (inv.right_white cyc col hw').1
  have entry_nd : ∀ w ∈ L, ∀ w' ∈ L, (itemLegs (st.deco.entry w w')).Nodup := fun w hw w' hw' => by
    unfold Deco.entry
    rw [itemLegs_append, itemLegs_map_inl]
    refine List.nodup_append.mpr ⟨fnd _ (inv.right_mem_blacks hL hw), inv.seg_legs_nodup (white w' hw'),
      fun a ha b hb e => ?_⟩
    rw [← e] at hb
    exact inv.seg_leg_not_fringe (white w' hw') (mem_itemLegs.mp hb) (inv.right_mem_blacks hL hw) ha
  have entry_apart : ∀ w ∈ L, ∀ w' ∈ L, ∀ u ∈ L, ∀ u' ∈ L, w ≠ u → w' ≠ u' →
      ∀ n ∈ itemLegs (st.deco.entry w w'), n ∉ itemLegs (st.deco.entry u u') := by
    intro w hw w' hw' u hu u' hu' h₁ h₂ n hn hn'
    unfold Deco.entry at hn hn'
    rw [itemLegs_append, itemLegs_map_inl, List.mem_append] at hn hn'
    rcases hn with hn | hn <;> rcases hn' with hn' | hn'
    · exact h₁ (st.S.right.injective (funiq _ (inv.right_mem_blacks hL hw) _ (inv.right_mem_blacks hL hu) n hn hn'))
    · exact inv.seg_leg_not_fringe (white u' hu') (mem_itemLegs.mp hn') (inv.right_mem_blacks hL hw) hn
    · exact inv.seg_leg_not_fringe (white w' hw') (mem_itemLegs.mp hn) (inv.right_mem_blacks hL hu) hn'
    · exact h₂ (st.S.right.injective (inv.seg_leg_unique (white w' hw') (white u' hu') (mem_itemLegs.mp hn)
        (mem_itemLegs.mp hn')))
  have chain : ∀ (M : List D) (p : D), (∀ x ∈ M, x ∈ L) → p ∈ L → M.Nodup → p ∉ M.dropLast →
      (itemLegs (st.deco.chain p M)).Nodup := by
    intro M
    induction M with
    | nil => intro _ _ _ _ _; exact List.nodup_nil
    | cons w M ih =>
        intro p hM hp hnd hpd
        rw [Deco.chain_cons, itemLegs_append]
        have hw : w ∈ L := hM w List.mem_cons_self
        obtain ⟨hwM, hndM⟩ := List.nodup_cons.mp hnd
        refine List.nodup_append.mpr ⟨ih w (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hw hndM
          (fun h => hwM (List.mem_of_mem_dropLast h)), entry_nd w hw p hp, fun a ha b hb e => ?_⟩
        rw [← e] at hb
        obtain ⟨pr, hpr, hx⟩ := Deco.mem_chain_pairs _ w M (mem_itemLegs.mp ha)
        have h₁ : pr.1 ∈ M := mem_pairsOf_fst hpr
        have h₂ : pr.2 ∈ w :: M.dropLast := mem_pairsOf_snd hpr
        have h₂L : pr.2 ∈ L := by
          rcases List.mem_cons.mp h₂ with h | h
          · rw [h]; exact hw
          · exact hM _ (List.mem_cons_of_mem _ (List.mem_of_mem_dropLast h))
        refine entry_apart pr.1 (hM _ (List.mem_cons_of_mem _ h₁)) pr.2 h₂L w hw p hp (fun e' => hwM (e' ▸ h₁))
          (fun e' => hpd ?_) a (mem_itemLegs.mpr hx) hb
        rw [← e']
        cases M with
        | nil => simp [pairsOf] at hpr
        | cons m M' =>
            rw [List.dropLast_cons_cons]
            exact h₂
  have ne := cyc.ne_nil
  have e : st.deco.reading L = st.deco.chain (L.getLast ne) L := by
    simp only [Deco.reading, List.getLast?_eq_some_getLast ne]
  rw [e]
  refine chain L _ (fun x hx => hx) (List.getLast_mem ne) cyc.nodup ?_
  have nd := cyc.nodup
  rw [← List.dropLast_append_getLast ne] at nd
  exact fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl

include inv in
/-- The outer region has one or two pieces. -/
theorem StateInv.pieces_one_two : (∃ P, st.pieces = [P]) ∨ ∃ P₁ P₂, st.pieces = [P₁, P₂] := by
  rcases inv.pieces_shape with ⟨P, h, -⟩ | ⟨P₁, P₂, h, -⟩
  · exact .inl ⟨P, h⟩
  · exact .inr ⟨P₁, P₂, h⟩

end Legs

/-! ### Sums whose base is read on a part of the names -/

/-- A sum over names does not depend on its base off the names that its integrand reads. -/
theorem sumVars_base_on (rng : ℕ → ℕ) (G : (ℕ → ℕ) → ℂ) (P : ℕ → Prop)
    (hG : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, P n → ℓ₁ n = ℓ₂ n) → G ℓ₁ = G ℓ₂) :
    ∀ (N : List ℕ) (b₁ b₂ : ℕ → ℕ), (∀ n, P n → n ∉ N → b₁ n = b₂ n) → sumVars rng N G b₁ = sumVars rng N G b₂
  | [], b₁, b₂, hb => hG b₁ b₂ fun n hn => hb n hn List.not_mem_nil
  | m :: N, b₁, b₂, hb => by
      simp only [sumVars]
      refine Finset.sum_congr rfl fun x _ => sumVars_base_on rng G P hG N _ _ fun n hn hnN => ?_
      by_cases e : n = m
      · rw [e, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact hb n hn fun h => (List.mem_cons.mp h).elim e hnN

/-- The names of a list read back their indices, repeated or not. -/
theorem assign_map_mem (ℓ : ℕ → ℕ) :
    ∀ (base : ℕ → ℕ) (ns : List ℕ) {n : ℕ}, n ∈ ns → assign base ns (ns.map ℓ) n = ℓ n
  | _, [], _, h => absurd h List.not_mem_nil
  | base, m :: ns, n, h => by
      simp only [List.map_cons, assign]
      by_cases hn : n ∈ ns
      · exact assign_map_mem ℓ _ ns hn
      · rw [assign_of_not_mem _ ns _ hn, (List.mem_cons.mp h).resolve_right hn, Function.update_self]

/-- **The map reading the old map of the disk, on the legs after the merge**: the sum over the second sides of the
stack of the old map of the disk times the old map, when every old leg is a second side of the stack or a new leg and
the first side of the root strip of `x` is new. -/
theorem OState.mgCompose_apply (st : OState D) (pl : MergePlan D) (Kt : OpenKit) (old new : List ℕ)
    (R : List ℕ → ℂ) (ℓ : ℕ → ℕ) (hold : ∀ n ∈ old, n ∈ stackSecond pl.ps ∨ n ∈ new) (ha : ∀ n ∈ pl.a, n ∈ new) :
    st.mgCompose pl Kt old new R (new.map ℓ) = sumVars (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps)
      (fun ℓ₁ => pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse * R (old.map ℓ₁)) ℓ := by
  unfold OState.mgCompose
  rw [ite_eq_left (List.length_map _)]
  refine sumVars_base_on _ _ (fun n => n ∈ stackSecond pl.ps ∨ n ∈ pl.a ∨ n ∈ old) (fun ℓ₁ ℓ₂ h => ?_) _ _ _
    fun n hn hnN => ?_
  · rw [List.map_congr_left fun n hn => h n (.inl hn), List.map_congr_left fun n hn => h n (.inr (.inl hn)),
      List.map_congr_left fun n hn => h n (.inr (.inr hn))]
  · have hnew : n ∈ new := by
      rcases hn with hn | hn | hn
      · exact absurd hn hnN
      · exact ha n hn
      · exact (hold n hn).resolve_left hnN
    exact assign_map_mem ℓ _ new hnew

/-! ### The faces around the merge -/

/-- The face walk takes the mate of the corner beyond the stem of the deleted `P` to its dart. -/
theorem OState.phi_beyond (st : OState D) (pl : MergePlan D) :
    facePerm st.S (st.S.right (st.mgBeyond pl)) = st.mgKz pl := by
  show st.S.left (st.S.right (st.S.right (st.mgBeyond pl))) = st.mgKz pl
  rw [st.C.pairInvolutive]
  show st.S.left (st.S.left⁻¹ (st.mgKz pl)) = st.mgKz pl
  simp

section MergeRead

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)

include inv dat in
/-- The white corner beyond the stem of the deleted `P` is white. -/
theorem MergeData.white_beyond : st.black (st.mgBeyond pl) = false := by
  obtain ⟨rest, hrest⟩ := dat.dsX_head inv
  have halt := (dat.alt_x inv).2.2
  rw [hrest] at halt
  cases rest with
  | nil => exact halt
  | cons _ _ => exact halt.1

include dat in
/-- The other inner white faces and the outer faces are faces of the state. -/
theorem MergeData.rest_mem {L : List D} (hL : L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces) :
    L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
  rcases List.mem_append.mp hL with h | h
  · rw [dat.whites, List.map_cons]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
  · exact List.mem_append_right _ h

include inv dat in
/-- The disk is not among the other inner white faces and the outer faces. -/
theorem MergeData.disk_not_mem : [pl.d, facePerm st.S pl.d] ∉ pl.restW.map (·.ds) ++ facePieces st.pieces := by
  have nd := inv.records.faces_nodup
  rw [dat.whites, List.map_cons] at nd
  intro h
  rcases List.mem_append.mp h with h | h
  · exact (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1).1 h
  · exact (List.nodup_append.mp nd).2.2 _ (List.mem_append_right _ List.mem_cons_self) _ h rfl

include inv dat in
/-- **The other faces read no leg of the white corner of the disk at `x`**: neither the first side of the root strip
nor the first sides of the stack. -/
theorem MergeData.reading_off_disk {L : List D} (hL : L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces) {n : ℕ}
    (hr : Sum.inl n ∈ st.deco.reading L) : n ∉ pl.a ++ stackFirst pl.ps := by
  intro hn
  have hseg : Sum.inl n ∈ st.seg (st.S.left⁻¹ pl.d) := by
    rw [(dat.split_x inv).1]
    exact List.mem_map_of_mem hn
  have hφ := inv.seg_leg_face (dat.white_x₁ inv) hseg (dat.rest_mem hL) hr
  have e : st.S.right (st.S.left⁻¹ pl.d) = facePerm st.S pl.d := by
    rw [← dat.right_phi inv, st.C.pairInvolutive]
  rw [e] at hφ
  have hB : [pl.d, facePerm st.S pl.d] ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_append_right _ dat.memB)
  have hL' : L ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := by
    rcases List.mem_append.mp (dat.rest_mem hL) with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ h
  have same := inv.face_eq hL' hB hφ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [same] at hL
  exact dat.disk_not_mem inv hL

include inv dat in
/-- **A face without the dart of the deleted `P` reads no second side of the stack.** -/
theorem MergeData.reading_off_beyond {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hz : st.mgKz pl ∉ L) {n : ℕ} (hr : Sum.inl n ∈ st.deco.reading L) : n ∉ stackSecond pl.ps := by
  intro hn
  obtain ⟨S, hS⟩ := dat.seg_beyond inv
  have hseg : Sum.inl n ∈ st.seg (st.mgBeyond pl) := by
    rw [hS]
    exact List.mem_append_left _ (List.mem_map_of_mem hn)
  have h := inv.seg_leg_face (dat.white_beyond inv) hseg hL hr
  exact hz (by rw [← st.phi_beyond pl]; exact (inv.white_face hL).1.apply_mem h)

include inv in
/-- **A face without the dart of the deleted `P` reads as before the merge.** -/
theorem StateInv.mgReading_same {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hz : st.mgKz pl ∉ L) : (st.mgDeco pl).reading L = st.deco.reading L :=
  Deco.reading_congr _ _ L fun w _ w' hw' => by
    show (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++ st.mgSeg pl (st.S.right w') =
      (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++ st.seg (st.S.right w')
    unfold OState.mgSeg
    rw [Function.update_of_ne fun e => hz (by
      rw [← st.phi_beyond pl, ← e, st.C.pairInvolutive]
      exact (inv.white_face hL).1.apply_mem hw')]

include inv dat in
/-- **The face beyond the stem of the deleted `P`** reads the first side of the root strip of `x` where it read the
second sides of the stack. -/
theorem MergeData.reading_beyond {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hz : st.mgKz pl ∈ L) : ∃ A B, st.deco.reading L = A ++ (stackSecond pl.ps).map Sum.inl ++ B ∧
      (st.mgDeco pl).reading L = A ++ pl.a.map Sum.inl ++ B := by
  obtain ⟨cyc, -⟩ := inv.white_face hL
  obtain ⟨S, hS⟩ := dat.seg_beyond inv
  have e₁ : st.deco.reading L = st.deco.chain (L.getLast cyc.ne_nil) L := by
    simp only [Deco.reading, List.getLast?_eq_some_getLast cyc.ne_nil]
  have e₂ : (st.mgDeco pl).reading L = (st.mgDeco pl).chain (L.getLast cyc.ne_nil) L := by
    simp only [Deco.reading, List.getLast?_eq_some_getLast cyc.ne_nil]
  rw [e₁, e₂]
  have step := pairsOf_step cyc
  -- the pair whose second dart turns into the corner beyond the stem is the pair of the dart of the deleted `P`
  have key : ∀ pr ∈ pairsOf (L.getLast cyc.ne_nil) L, (st.S.right pr.2 = st.mgBeyond pl ↔ pr.1 = st.mgKz pl) := by
    intro pr hpr
    constructor
    · intro h
      rw [← step pr hpr, ← st.phi_beyond pl, ← h, st.C.pairInvolutive]
    · intro h
      have h' : facePerm st.S pr.2 = facePerm st.S (st.S.right (st.mgBeyond pl)) := by
        rw [step pr hpr, h, st.phi_beyond pl]
      rw [(facePerm st.S).injective h', st.C.pairInvolutive]
  have hd : ((stackSecond pl.ps).map Sum.inl ++ S).drop (stackSecond pl.ps).length = S := List.drop_left' (by simp)
  refine Deco.chain_replace_pairs st.deco (st.mgDeco pl) (st.mgKz pl)
    ((st.deco.fringeLegs (st.S.right (st.mgKz pl))).map Sum.inl) ((stackSecond pl.ps).map Sum.inl)
    (pl.a.map Sum.inl) _ L hz cyc.nodup (fun pr hpr hne => ?_) (fun pr hpr he => ?_)
  · show (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.mgSeg pl (st.S.right pr.2) =
      (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.seg (st.S.right pr.2)
    unfold OState.mgSeg
    rw [Function.update_of_ne fun h => hne ((key pr hpr).mp h)]
  · refine ⟨S, ?_, ?_⟩
    · show (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.seg (st.S.right pr.2) = _
      rw [(key pr hpr).mpr he, he, hS, List.append_assoc]
    · show (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.mgSeg pl (st.S.right pr.2) = _
      rw [(key pr hpr).mpr he, he]
      unfold OState.mgSeg
      rw [Function.update_self, hS, hd, List.append_assoc]

include inv in
/-- **Without the dart of the deleted `P` on the outer faces, the outer reading is kept.** -/
theorem StateInv.mgOuterReading_same (hz : st.mgKz pl ∉ (facePieces st.pieces).flatten) :
    st.mgOuterReading pl = st.frame.outerReading := by
  refine Frame.outerReading_congr_pieces rfl fun P hP => ?_
  cases P with
  | face L =>
      show (st.mgDeco pl).reading L = st.deco.reading L
      exact inv.mgReading_same (List.mem_append_right _ (mem_facePieces hP))
        fun h => hz (List.mem_flatten.mpr ⟨L, mem_facePieces hP, h⟩)
  | tree m t => rfl

include inv dat in
/-- **The outer reading after the merge**, when the face beyond the stem is outer: every leg read before is a second
side of the stack or read after, and the first side of the root strip of `x` is read after. -/
theorem MergeData.outer_beyond (hz : st.mgKz pl ∈ (facePieces st.pieces).flatten) :
    (∀ n ∈ itemLegs st.frame.outerReading, n ∈ stackSecond pl.ps ∨ n ∈ itemLegs (st.mgOuterReading pl)) ∧
      ∀ n ∈ pl.a, n ∈ itemLegs (st.mgOuterReading pl) := by
  have hP : ∀ P ∈ st.pieces, ∀ x ∈ (st.mgDeco pl).pieceReading P, x ∈ st.mgOuterReading pl :=
    fun P hP x hx => Frame.mem_outerReading_of
      (fr := ⟨st.mgDeco pl, [], [], [], st.pieces, fun _ => 0, st.ltr, [], []⟩) inv.pieces_one_two hP hx
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨P, hPm, hx⟩ := Frame.mem_outerReading (mem_itemLegs.mp hn)
    cases P with
    | face L =>
        have hLp : L ∈ facePieces st.pieces := mem_facePieces hPm
        have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ hLp
        change Sum.inl n ∈ st.deco.reading L at hx
        by_cases hzL : st.mgKz pl ∈ L
        · obtain ⟨A, B, h₁, h₂⟩ := dat.reading_beyond inv hL hzL
          have hnew : ∀ x, x ∈ A ∨ x ∈ B → x ∈ st.mgOuterReading pl := by
            intro x hx'
            refine hP _ hPm _ ?_
            show x ∈ (st.mgDeco pl).reading L
            rw [h₂]
            rcases hx' with hx' | hx'
            · exact List.mem_append_left _ (List.mem_append_left _ hx')
            · exact List.mem_append_right _ hx'
          rw [h₁] at hx
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact .inr (mem_itemLegs.mpr (hnew _ (.inl hx)))
            · obtain ⟨m, hm, e⟩ := List.mem_map.mp hx
              rw [Sum.inl.inj e] at hm
              exact .inl hm
          · exact .inr (mem_itemLegs.mpr (hnew _ (.inr hx)))
        · refine .inr (mem_itemLegs.mpr (hP _ hPm _ ?_))
          show _ ∈ (st.mgDeco pl).reading L
          rw [inv.mgReading_same hL hzL]
          exact hx
    | tree m t => exact .inr (mem_itemLegs.mpr (hP _ hPm _ hx))
  · obtain ⟨L, hLp, hzL⟩ := List.mem_flatten.mp hz
    have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ hLp
    obtain ⟨A, B, -, h₂⟩ := dat.reading_beyond inv hL hzL
    refine mem_itemLegs.mpr (hP _ (face_mem_of_mem_facePieces hLp) _ ?_)
    show _ ∈ (st.mgDeco pl).reading L
    rw [h₂]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hn))

end MergeRead

end SymPlGH.Decision.Even.Open
