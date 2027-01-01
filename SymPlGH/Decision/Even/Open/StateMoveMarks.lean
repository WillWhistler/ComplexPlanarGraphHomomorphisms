module

public import SymPlGH.Decision.Even.Open.StateM2Next
public import SymPlGH.Decision.Even.Open.StateVac
public import SymPlGH.Decision.Even.Open.MarkInv

/-!
# The marks kept by the moves of the open state

Lemma 14.5 and Section 14: every move of the open state keeps each of the two marks
read once by the outer region (`OState.MarksOnce`) and the tree pieces rooted at the second mark without leaves
(`OState.RootsFirst`). The moves only list the records again, rotate the pieces, or trade legs in the outer reading:

* `withRecords`, `reroot`, the normal forms for M2 and for the pass keep the outer reading;
* the graft of a root keeps it (`GraftData.outerReading`);
* the vacuum leaving the disk, the pass and M2 insert legs into it (`VacData.outer_change`, `PassData.outer_change`,
  `m2_outer_change`);
* a vertex tree replaced with cups inserts cups into it (`VertCupsData.outer_cupsIn`, `CupsIn.itemRights_eq`).

The normal form of a root tree (`StateInv.rootBare_marks`) and the pass of a black corner from any state
(`StateInv.passCorner_marks`) therefore keep the invariant, the value and the marks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- Cups inserted into a contour leave its names. -/
theorem CupsIn.itemRights_eq {o n : List Item} {c : List (List ℕ × List ℕ)} (h : CupsIn o n c) :
    itemRights n = itemRights o := by
  induction h with
  | nil => rfl
  | item x _ ih =>
      show itemRights ([x] ++ _) = itemRights ([x] ++ _)
      rw [itemRights_append, itemRights_append, ih]
  | cup yf ys _ ih => rw [itemRights_append, itemRights_map_inl, List.nil_append, ih]

/-- Legs inserted into a contour leave its names. -/
theorem itemRights_insert (A B : List Item) (x : List ℕ) :
    itemRights (A ++ x.map Sum.inl ++ B) = itemRights (A ++ B) := by
  rw [itemRights_append, itemRights_append, itemRights_map_inl, List.append_nil, itemRights_append]

/-- A tree piece among the rotated pieces is among the pieces. -/
theorem mem_rotateBy_tree {E : Type} (k : List E → ℕ) {m : ℕ} {t : CTree} :
    ∀ {ps : List (Piece E)}, Piece.tree m t ∈ ps.map (Piece.rotateBy k) → Piece.tree m t ∈ ps
  | [], h => absurd h List.not_mem_nil
  | P :: ps, h => by
      rcases List.mem_cons.mp h with h | h
      · cases P with
        | face L => simp [Piece.rotateBy] at h
        | tree m' t' =>
            simp only [Piece.rotateBy, Piece.tree.injEq] at h
            rw [h.1, h.2]
            exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_rotateBy_tree k h)

/-- A tree piece among the relabelled and pulled-back pieces is among the pieces. -/
theorem mem_mapFace_pullTo_tree {D E : Type} (f : E ↪ D) (tr : List D → List D) {m : ℕ} {t : CTree} :
    ∀ {ps : List (Piece D)}, Piece.tree m t ∈ (ps.map (Piece.mapFace tr)).map (Piece.pullTo f) → Piece.tree m t ∈ ps
  | [], h => absurd h List.not_mem_nil
  | P :: ps, h => by
      rcases List.mem_cons.mp h with h | h
      · cases P with
        | face L => simp [Piece.mapFace, Piece.pullTo] at h
        | tree m' t' =>
            simp only [Piece.mapFace, Piece.pullTo, Piece.tree.injEq] at h
            rw [h.1, h.2]
            exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_mapFace_pullTo_tree f tr h)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Records listed again, pieces rotated -/

section Records

variable {st : OState D}

/-- Listing the records again keeps each mark read once. -/
theorem OState.MarksOnce.withRecords (h : st.MarksOnce) (verts : List (VRec D)) (blacks : List (List D))
    (whites : List (WRec D)) : (st.withRecords verts blacks whites).MarksOnce :=
  h.of_eq rfl

/-- Listing the records again keeps the tree pieces. -/
theorem OState.RootsFirst.withRecords (h : st.RootsFirst) (verts : List (VRec D)) (blacks : List (List D))
    (whites : List (WRec D)) : (st.withRecords verts blacks whites).RootsFirst :=
  h.of_subset fun _ ht => ht

/-- Rerooting keeps each mark occurring once. -/
theorem OState.MarksOnce.reroot (h : st.MarksOnce) (r : VRec D → D) : (st.reroot r).MarksOnce :=
  h.withRecords _ _ _

/-- Rerooting keeps the roots first. -/
theorem OState.RootsFirst.reroot (h : st.RootsFirst) (r : VRec D → D) : (st.reroot r).RootsFirst :=
  h.withRecords _ _ _

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- Listing the outer faces from other darts keeps each mark read once. -/
theorem OState.MarksOnce.rotatePieces (inv : StateInv Kt letters decs PM st) (h : st.MarksOnce) (k : List D → ℕ) :
    (st.withPieces (st.pieces.map (Piece.rotateBy k))).MarksOnce :=
  h.of_eq (inv.outerReading_rotateBy k)

/-- Listing the outer faces from other darts keeps the tree pieces. -/
theorem OState.RootsFirst.rotatePieces (h : st.RootsFirst) (k : List D → ℕ) :
    (st.withPieces (st.pieces.map (Piece.rotateBy k))).RootsFirst :=
  h.of_subset fun _ ht => mem_rotateBy_tree k ht

/-- The normal form for the pass keeps each mark read once. -/
theorem OState.MarksOnce.passNorm (inv : StateInv Kt letters decs PM st) (h : st.MarksOnce) (r : D) :
    (st.passNorm r).MarksOnce :=
  OState.MarksOnce.rotatePieces (inv.passMid r) (h.withRecords _ _ _) _

/-- The normal form for the pass keeps the tree pieces. -/
theorem OState.RootsFirst.passNorm (h : st.RootsFirst) (r : D) : (st.passNorm r).RootsFirst :=
  OState.RootsFirst.rotatePieces (h.withRecords _ _ _) _

end Records

/-! ### Moves trading legs in the outer reading -/

section Moves

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **The graft of a root keeps each mark read once.** -/
theorem OState.MarksOnce.graftOut {pre post : List (VRec D)} {r : D} {ds : List D} {gs rest : List CTree}
    (dat : GraftData st pre post r ds gs rest) (h : st.MarksOnce) :
    (st.graftOut pre post r ds gs rest).MarksOnce :=
  h.of_eq (dat.outerReading inv)

/-- The graft of a root keeps the tree pieces. -/
theorem OState.RootsFirst.graftOut (h : st.RootsFirst) (pre post : List (VRec D)) (r : D) (ds : List D)
    (gs rest : List CTree) : (st.graftOut pre post r ds gs rest).RootsFirst :=
  h.of_subset fun _ ht => ht

include inv in
/-- **The vacuum leaving the disk keeps each mark read once**: it inserts a leg into the outer reading. -/
theorem OState.MarksOnce.vacExit {vac : Letter → ℕ → ℂ} {pre post : List (VRec D)} {v₀ : D} {ds : List D}
    {T₀ : CTree} {r : D} {M : Letter} {a₁ a₂ : ℕ} {Φd : List ℕ → ℕ → ℂ}
    (dat : VacData Kt letters PM vac st pre post v₀ ds T₀ r M a₁ a₂ Φd) (h : st.MarksOnce) :
    (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).MarksOnce := by
  have e : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).frame.outerReading =
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading := rfl
  by_cases hr : r ∈ (facePieces st.pieces).flatten
  · obtain ⟨A, B, e₁, e₂⟩ := (dat.outer_change inv).2 hr
    refine h.of_rights ?_
    rw [e, e₂, e₁, show A ++ [Sum.inl a₂] ++ B = A ++ [a₂].map Sum.inl ++ B from rfl, itemRights_insert]
  · exact h.of_eq (by rw [e, (dat.outer_change inv).1 hr])

/-- The vacuum leaving the disk keeps the tree pieces. -/
theorem OState.RootsFirst.vacExit (h : st.RootsFirst) (vac : Letter → ℕ → ℂ) (pre post : List (VRec D)) (v₀ : D)
    (ds : List D) (T₀ : CTree) (r : D) (M : Letter) (a₁ a₂ : ℕ) (Φd : List ℕ → ℕ → ℂ) :
    (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).RootsFirst :=
  h.of_subset fun _ ht => ht

include inv in
/-- **The pass keeps each mark read once**: it inserts the cup of its new legs into the outer reading. -/
theorem OState.MarksOnce.passNext {pre post : List (VRec D)} {v₀ : D} {ds : List D} {T₀ : CTree} {r : D}
    {yf ys : List ℕ} (dat : PassData Kt st pre post v₀ ds T₀ r yf ys) (h : st.MarksOnce) :
    (st.passNext Kt pre post v₀ ds T₀ r yf ys).MarksOnce := by
  have e : (st.passNext Kt pre post v₀ ds T₀ r yf ys).frame.outerReading =
      (st.passNext₁ Kt pre post v₀ ds T₀ r yf ys).frame.outerReading := rfl
  by_cases hr : r ∈ (facePieces st.pieces).flatten
  · obtain ⟨A, B, e₁, e₂⟩ := (dat.outer_change inv).2 hr
    refine h.of_rights ?_
    rw [e, e₂, e₁, itemRights_insert]
  · exact h.of_eq (by rw [e, (dat.outer_change inv).1 hr])

/-- The pass keeps the tree pieces. -/
theorem OState.RootsFirst.passNext (h : st.RootsFirst) (pre post : List (VRec D)) (v₀ : D) (ds : List D)
    (T₀ : CTree) (r : D) (yf ys : List ℕ) : (st.passNext Kt pre post v₀ ds T₀ r yf ys).RootsFirst :=
  h.of_subset fun _ ht => ht

include inv in
/-- **A vertex tree replaced with cups keeps each mark read once**: the cups enter the outer reading. -/
theorem OState.MarksOnce.vertCups {pre post : List (VRec D)} {r : D} {ds : List D} {T T' : CTree}
    {ci' : D → List Item} {cx : D → List (List ℕ × List ℕ)} {cups : List (List ℕ × List ℕ)}
    (dat : VertCupsData Kt letters decs st pre post r ds T T' ci' cx cups) (h : st.MarksOnce) :
    (st.vertCups pre post r ds T' ci' cups).MarksOnce := by
  obtain ⟨c, hc, -⟩ := dat.outer_cupsIn inv
  exact h.of_rights hc.itemRights_eq

/-- A vertex tree replaced with cups keeps the tree pieces. -/
theorem OState.RootsFirst.vertCups (h : st.RootsFirst) (pre post : List (VRec D)) (r : D) (ds : List D) (T' : CTree)
    (ci' : D → List Item) (cups : List (List ℕ × List ℕ)) : (st.vertCups pre post r ds T' ci' cups).RootsFirst :=
  h.of_subset fun _ ht => ht

include inv in
/-- **M2 keeps each mark read once**: it inserts the cup of its new legs into the outer reading. -/
theorem OState.MarksOnce.m2Next {d : D} (move : M2At st.S st.markedP d) (hd : st.black d = true)
    (normal : M2Normal st d) {yf ys : List ℕ} (fresh : M2Fresh Kt st d yf ys) (h : st.MarksOnce) :
    (st.m2Next Kt d move yf ys).MarksOnce := by
  have hren := m2_rename inv move hd normal yf ys fresh
  have hread := m2_outer_change inv move hd normal yf ys hren
  rw [OState.MarksOnce, m2_next_outerReading inv move hd normal yf ys Kt]
  by_cases hra : st.S.left⁻¹ (st.S.right d) ∈ (facePieces st.pieces).flatten
  · obtain ⟨A, B, e₁, e₂⟩ := hread.2 hra
    rw [e₂, itemRights_insert, ← e₁]
    exact h
  · rw [hread.1 hra]
    exact h

/-- M2 keeps the tree pieces. -/
theorem OState.RootsFirst.m2Next (h : st.RootsFirst) {d : D} (move : M2At st.S st.markedP d) (yf ys : List ℕ) :
    (st.m2Next Kt d move yf ys).RootsFirst :=
  h.of_subset fun _ ht => mem_mapFace_pullTo_tree (move.cut st.C).flag (OState.m2Tr d) ht

end Moves

/-! ### The moves from any state, with the marks -/

section Any

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **The normal form of the root tree of a vertex keeps the marks** (Section 14): the normal form of
`StateInv.rootBare` keeps the invariant, the value, each mark read once and the tree pieces. -/
theorem StateInv.rootBare_marks (laws : KitLaws Kt letters decs) (hf : Supply st.ltr) {pre post : List (VRec D)}
    {r : D} {ds : List D} {T : CTree} (hv : st.verts = pre ++ ⟨r, ds, T⟩ :: post) (hm : st.MarksOnce)
    (hrf : st.RootsFirst) :
    ∃ (chains : List CTree) (cups : List (Word × List ℕ × List ℕ)) (ci' : D → List Item), Pushes [] T chains cups ∧
      StateInv Kt letters decs PM (st.vertCups pre post r ds (.copy (CForest.ofList chains)) ci' (cupPairs cups)) ∧
      (∀ m₁ m₂, (st.vertCups pre post r ds (.copy (CForest.ofList chains)) ci' (cupPairs cups)).value Kt m₁ m₂ =
        st.value Kt m₁ m₂) ∧
      (st.vertCups pre post r ds (.copy (CForest.ofList chains)) ci' (cupPairs cups)).MarksOnce ∧
      (st.vertCups pre post r ds (.copy (CForest.ofList chains)) ci' (cupPairs cups)).RootsFirst := by
  obtain ⟨chains, cups, ci', cx, hp, hl, dat, hfr⟩ := inv.exists_rootBare hf hv
  exact ⟨chains, cups, ci', hp, inv.vertCups dat,
    fun m₁ m₂ => ((dat.treeStep inv laws hp hl hfr).value_eq m₁ m₂).symm, OState.MarksOnce.vertCups inv dat hm,
    OState.RootsFirst.vertCups hrf pre post r ds _ ci' _⟩

include inv in
/-- **The pass of a black corner from any state keeps the marks** (Theorem 14.10): the pass of `StateInv.passCorner`
keeps the invariant, the value, each mark read once and the tree pieces. -/
theorem StateInv.passCorner_marks (laws : KitLaws Kt letters decs) (hf : Supply st.ltr) {pre post : List (VRec D)}
    {v₀ : D} {ds : List D} {T₀ : CTree} {r : D} (hv : st.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post) (hr : r ∈ ds)
    (hbr : st.black r = true) (hne : st.S.right r ≠ st.S.left r)
    (hloop : st.S.left (st.S.left r) ≠ st.S.right (st.S.left r)) (hm : st.MarksOnce) (hrf : st.RootsFirst) :
    ∃ yf ys, StateInv Kt letters decs PM ((st.passNorm r).passNext Kt pre post v₀ ds T₀ r yf ys) ∧
      (∀ m₁ m₂ : ℕ, ((st.passNorm r).passNext Kt pre post v₀ ds T₀ r yf ys).value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧
      ((st.passNorm r).passNext Kt pre post v₀ ds T₀ r yf ys).MarksOnce ∧
      ((st.passNorm r).passNext Kt pre post v₀ ds T₀ r yf ys).RootsFirst := by
  obtain ⟨yf, ys, dat, inv', hval⟩ := inv.passCorner laws hf hv hr hbr hne hloop
  exact ⟨yf, ys, inv', hval, OState.MarksOnce.passNext (inv.passNorm r) dat (OState.MarksOnce.passNorm inv hm r),
    OState.RootsFirst.passNext (OState.RootsFirst.passNorm hrf r) pre post v₀ ds T₀ r yf ys⟩

end Any

end SymPlGH.Decision.Even.Open
