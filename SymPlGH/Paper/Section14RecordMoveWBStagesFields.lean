module

public import SymPlGH.Decision.Even.Open.StateWBClear
public import SymPlGH.Paper.Section14RecordMoveWBStagesCups

/-!
# The data of the stages of the clearing of a white bigon (proof of Theorem 14.10, `Clearing`)

The three steps of the clearing of a white bigon on the open state, read field by field, for the comparison with the
record: the root tree made bare (`bigonRootNext`), the grafts moved into the host (`graftOutNext`), and the pass of a
black corner (`passAtNext`). Each keeps the drawing, the colouring, the names of the corners, the letters of the legs
and the summed corners; the first changes the record of the vertex, its white corners, the legs and the maps of the
white regions by the cups; the second changes the record of the vertex, one white corner and the fringes of one
edge; the third changes the record of the vertex, two white corners, the fringes of two edges, the legs and the maps
by one cup, and lists the faces from the darts of the pass.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## The root tree made bare -/

section VertCups

variable (st : OState D) (pre post : List (VRec D)) (r : D) (ds : List D) (T' : CTree) (ci' : D → List Item)
  (cups : List (List ℕ × List ℕ))

/-- **The fields of a vertex tree replaced with cups**. -/
theorem vertCups_fields :
    (st.vertCups pre post r ds T' ci' cups).S = st.S ∧ (st.vertCups pre post r ds T' ci' cups).C = st.C ∧
      (st.vertCups pre post r ds T' ci' cups).verts = pre ++ ⟨r, ds, T'⟩ :: post ∧
      (st.vertCups pre post r ds T' ci' cups).blacks = st.blacks ∧
      (st.vertCups pre post r ds T' ci' cups).pieces = st.pieces ∧
      (st.vertCups pre post r ds T' ci' cups).cname = st.cname ∧
      (st.vertCups pre post r ds T' ci' cups).seg = (fun e => if st.black e then st.seg e else ci' e) ∧
      (st.vertCups pre post r ds T' ci' cups).fringes = st.fringes ∧
      (st.vertCups pre post r ds T' ci' cups).ltr = st.ltr ∧
      (st.vertCups pre post r ds T' ci' cups).legs = st.legs ++ cupNames cups ∧
      (st.vertCups pre post r ds T' ci' cups).corners = st.corners :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The white faces after a vertex tree replaced with cups**: listed alike, each map with the cups read in it
inserted. -/
theorem vertCups_whites :
    (st.vertCups pre post r ds T' ci' cups).whites = st.whites.map fun w => ⟨w.ds,
      insertCupsAt (orderCups (itemLegs ((st.vertCups pre post r ds T' ci' cups).deco.reading w.ds)) cups)
        (itemLegs ((st.vertCups pre post r ds T' ci' cups).deco.reading w.ds)) w.R⟩ := rfl

/-- **The outer map after a vertex tree replaced with cups.** -/
theorem vertCups_outerMap :
    (st.vertCups pre post r ds T' ci' cups).outerMap = insertCupsAt
      (orderCups (itemLegs (st.vertCups pre post r ds T' ci' cups).frame.outerReading) cups)
      (itemLegs (st.vertCups pre post r ds T' ci' cups).frame.outerReading) st.outerMap := rfl

/-- **The entry of a dart after a vertex tree replaced with cups**: the fringes of its edge, then the new contents of
the corner where the walk turned. -/
theorem vertCups_entry (w w' : D) :
    (st.vertCups pre post r ds T' ci' cups).deco.entry w w' =
      (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++
        (if st.black (st.S.right w') then st.seg (st.S.right w') else ci' (st.S.right w')) := rfl

/-- The entry of a dart is kept where the new contents of the corner are the old ones. -/
theorem vertCups_entry_of_seg (w w' : D) (h : st.black (st.S.right w') = true ∨ ci' (st.S.right w') =
    st.seg (st.S.right w')) :
    (st.vertCups pre post r ds T' ci' cups).deco.entry w w' = st.deco.entry w w' := by
  rw [vertCups_entry]
  unfold Deco.entry
  congr 1
  rcases h with h | h
  · simp [h]; rfl
  · split <;> [rfl; exact h.trans rfl]

end VertCups

/-- **The fields of the root tree made bare at a vertex**: those of `vertCups` with the tree over the chains of the
normal form, the contents `rootBareCorners` and the cups of the normal form. -/
theorem bigonRootNext_eq (st : OState D) (r : D) (ds : List D) (T : CTree)
    (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) :
    st.bigonRootNext r ds T blk = st.vertCups (listSplit st.verts ⟨r, ds, T⟩).1 (listSplit st.verts ⟨r, ds, T⟩).2 r ds
      (.copy (CForest.ofList (T.pushNF blk [] []).1))
      (st.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).1
      (cupPairs (T.pushNF blk [] []).2) := rfl

/-! ## The grafts moved into the host -/

section Graft

variable (st : OState D) (pre post : List (VRec D)) (r : D) (ds : List D) (gs rest : List CTree)

/-- **The fields of the grafts moved into the host**. -/
theorem graftOut_fields :
    (st.graftOut pre post r ds gs rest).S = st.S ∧ (st.graftOut pre post r ds gs rest).C = st.C ∧
      (st.graftOut pre post r ds gs rest).verts = pre ++ ⟨r, ds, .copy (CForest.ofList rest)⟩ :: post ∧
      (st.graftOut pre post r ds gs rest).blacks = st.blacks ∧
      (st.graftOut pre post r ds gs rest).whites = st.whites ∧
      (st.graftOut pre post r ds gs rest).pieces = st.pieces ∧
      (st.graftOut pre post r ds gs rest).outerMap = st.outerMap ∧
      (st.graftOut pre post r ds gs rest).cname = st.cname ∧
      (st.graftOut pre post r ds gs rest).seg = Function.update st.seg (st.S.left⁻¹ r)
        ((st.seg (st.S.left⁻¹ r)).drop (gs.flatMap CTree.legs).length) ∧
      (st.graftOut pre post r ds gs rest).fringes = Function.update st.fringes (st.S.right r)
        (st.fringes (st.S.right r) ++ gs.map fun g => (st.C.shore r, g)) ∧
      (st.graftOut pre post r ds gs rest).ltr = st.ltr ∧
      (st.graftOut pre post r ds gs rest).legs = st.legs ∧
      (st.graftOut pre post r ds gs rest).corners = st.corners :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The fringe legs of the edge of the root after the grafts moved into the host: the old ones, then the legs of the
grafts. -/
theorem graftOut_fringeLegs_root :
    (st.graftOut pre post r ds gs rest).deco.fringeLegs (st.S.right r) =
      st.deco.fringeLegs (st.S.right r) ++ gs.flatMap CTree.legs := by
  show ((Function.update st.fringes (st.S.right r) _) (st.S.right r)).flatMap _ = _
  rw [Function.update_self, List.flatMap_append, List.flatMap_map]
  rfl

/-- The fringe legs of the other edges are kept. -/
theorem graftOut_fringeLegs_of_ne {x : D} (hx : x ≠ st.S.right r) :
    (st.graftOut pre post r ds gs rest).deco.fringeLegs x = st.deco.fringeLegs x := by
  show ((Function.update st.fringes (st.S.right r) _) x).flatMap _ = _
  rw [Function.update_of_ne hx]
  rfl

end Graft

theorem graftOutNext_eq (st : OState D) (r : D) (ds : List D) (gs rest : List CTree) :
    st.graftOutNext r ds gs rest = st.graftOut
      (listSplit st.verts ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩).1
      (listSplit st.verts ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩).2 r ds gs rest := rfl

/-! ## The pass of a black corner -/

section Pass

variable (Kt : OpenKit) (st : OState D) (pre post : List (VRec D)) (v₀ : D) (ds : List D) (T₀ : CTree) (k : D)
  (yf ys : List ℕ)

/-- **The fields of the normal form for the pass.** -/
theorem passNorm_fields :
    (st.passNorm k).S = st.S ∧ (st.passNorm k).C = st.C ∧ (st.passNorm k).verts = st.verts ∧
      (st.passNorm k).blacks = st.blacks.map (fun L => L.rotate (turnTo (st.S.right k) L)) ∧
      (st.passNorm k).whites = st.whites.map (fun w => w.rotate st.deco (turnTo (st.S.right (st.S.left k)) w.ds)) ∧
      (st.passNorm k).pieces = st.pieces.map (Piece.rotateBy (turnTo (st.S.right (st.S.left k)))) ∧
      (st.passNorm k).outerMap = st.outerMap ∧ (st.passNorm k).cname = st.cname ∧ (st.passNorm k).seg = st.seg ∧
      (st.passNorm k).fringes = st.fringes ∧ (st.passNorm k).ltr = st.ltr ∧ (st.passNorm k).legs = st.legs ∧
      (st.passNorm k).corners = st.corners ∧ (st.passNorm k).deco = st.deco :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The fields of the pass of the corner `k`**. -/
theorem passNext_fields :
    (st.passNext Kt pre post v₀ ds T₀ k yf ys).S = st.S ∧ (st.passNext Kt pre post v₀ ds T₀ k yf ys).C = st.C ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).verts = pre ++ ⟨v₀, ds, st.passTree Kt T₀ k ys⟩ :: post ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).blacks = st.blacks ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).pieces = st.pieces ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).cname = st.cname ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).seg = st.passSeg k ys ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).fringes = st.passFringes k yf ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).ltr = st.ltr ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).legs = st.legs ++ (yf ++ ys) ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).corners = st.corners ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).whites = st.whites.map (fun w => ⟨w.ds, insertCup yf.head?
        yf.length (itemLegs ((st.passNext₁ Kt pre post v₀ ds T₀ k yf ys).deco.reading w.ds)) w.R⟩) ∧
      (st.passNext Kt pre post v₀ ds T₀ k yf ys).outerMap = insertCup yf.head? yf.length
        (itemLegs (st.passNext₁ Kt pre post v₀ ds T₀ k yf ys).frame.outerReading) st.outerMap :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The decorations read by the white maps after the pass are those of the pass. -/
theorem passNext_deco :
    (st.passNext Kt pre post v₀ ds T₀ k yf ys).deco = (st.passNext₁ Kt pre post v₀ ds T₀ k yf ys).deco := rfl

end Pass

theorem passAtNext_eq (Kt : OpenKit) (st : OState D) (r₀ : D) (ds : List D) (T : CTree) (k : D) (yf ys : List ℕ) :
    st.passAtNext Kt r₀ ds T k yf ys = (st.passNorm k).passNext Kt (listSplit st.verts ⟨r₀, ds, T⟩).1
      (listSplit st.verts ⟨r₀, ds, T⟩).2 r₀ ds T k yf ys := rfl

end SymPlGH.Paper.Section14Record
