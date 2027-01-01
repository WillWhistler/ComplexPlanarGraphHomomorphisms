module

public import SymPlGH.Paper.Section14RecordMoveWBClearMarks
public import SymPlGH.Paper.Section14RecordMoveWBClearReorder

/-!
# Re-rooting another vertex commutes with clearing a vertex (proof of Theorem 14.10, `Clearing`)

Making the root tree of a vertex bare (`OState.bigonRootNext`) and moving its grafts into the host
(`OState.graftOutNext`) read the other vertex records only through their place in the list of records. Re-rooting
records that keep the record of that vertex (and its new record) therefore commutes with both steps
(`reroot_bigonRootNext`, `reroot_graftOutNext`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The split of a list mapped by a function fixing the member and hitting it only there.** -/
theorem listSplit_map {α : Type} {l : List α} {a : α} (g : α → α) (ha : a ∈ l) (hnd : (l.map g).Nodup)
    (hga : g a = a) :
    listSplit (l.map g) a = ((listSplit l a).1.map g, (listSplit l a).2.map g) := by
  have hs := listSplit_spec ha
  refine listSplit_eq hnd ?_
  conv_lhs => rw [hs]
  rw [List.map_append, List.map_cons, hga]

theorem rootBareNext_withVerts (st : OState D) (V : List (VRec D)) (pre post : List (VRec D)) (r : D) (ds : List D)
    (T : CTree) (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) :
    ({ st with verts := V } : OState D).rootBareNext pre post r ds T blk = st.rootBareNext pre post r ds T blk := rfl

theorem graftOut_withVerts (st : OState D) (V : List (VRec D)) (pre post : List (VRec D)) (r : D) (ds : List D)
    (gs rest : List CTree) :
    ({ st with verts := V } : OState D).graftOut pre post r ds gs rest = st.graftOut pre post r ds gs rest := rfl

variable {f : VRec D → D}

/-- The re-rooting of the records, as a map of the records. -/
theorem reroot_eq_withVerts (st : OState D) (f : VRec D → D) :
    st.reroot f = { st with verts := st.verts.map fun v => v.reroot st.cname (f v) } := rfl

/-- **Re-rooting commutes with making the root tree of a kept vertex bare.** -/
theorem reroot_bigonRootNext (st : OState D) {x : D} {ds : List D} {T : CTree}
    {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
    (hv : (⟨x, ds, T⟩ : VRec D) ∈ st.verts)
    (hnd : (st.verts.map fun v => v.reroot st.cname (f v)).Nodup)
    (hfix : (⟨x, ds, T⟩ : VRec D).reroot st.cname (f ⟨x, ds, T⟩) = ⟨x, ds, T⟩)
    (hfix' : (⟨x, ds, .copy (CForest.ofList (T.pushNF blk [] []).1)⟩ : VRec D).reroot st.cname
      (f ⟨x, ds, .copy (CForest.ofList (T.pushNF blk [] []).1)⟩) = ⟨x, ds, .copy (CForest.ofList (T.pushNF blk [] []).1)⟩) :
    (st.reroot f).bigonRootNext x ds T blk = (st.bigonRootNext x ds T blk).reroot f := by
  have hsplit := listSplit_map (fun v => v.reroot st.cname (f v)) hv hnd hfix
  unfold OState.bigonRootNext
  rw [reroot_eq_withVerts st f, rootBareNext_withVerts, hsplit]
  set pre := (listSplit st.verts ⟨x, ds, T⟩).1
  set post := (listSplit st.verts ⟨x, ds, T⟩).2
  have hV : (st.rootBareNext pre post x ds T blk).verts =
      pre ++ ⟨x, ds, .copy (CForest.ofList (T.pushNF blk [] []).1)⟩ :: post := rfl
  have hc : (st.rootBareNext pre post x ds T blk).cname = st.cname := rfl
  rw [reroot_eq_withVerts, hV, hc, List.map_append, List.map_cons, hfix']
  rfl

/-- **Re-rooting commutes with moving the grafts of a kept vertex into the host.** -/
theorem reroot_graftOutNext (st : OState D) {x : D} {ds : List D} {gs rest : List CTree}
    (hv : (⟨x, ds, .copy (CForest.ofList (gs ++ rest))⟩ : VRec D) ∈ st.verts)
    (hnd : (st.verts.map fun v => v.reroot st.cname (f v)).Nodup)
    (hfix : (⟨x, ds, .copy (CForest.ofList (gs ++ rest))⟩ : VRec D).reroot st.cname
      (f ⟨x, ds, .copy (CForest.ofList (gs ++ rest))⟩) = ⟨x, ds, .copy (CForest.ofList (gs ++ rest))⟩)
    (hfix' : (⟨x, ds, .copy (CForest.ofList rest)⟩ : VRec D).reroot st.cname
      (f ⟨x, ds, .copy (CForest.ofList rest)⟩) = ⟨x, ds, .copy (CForest.ofList rest)⟩) :
    (st.reroot f).graftOutNext x ds gs rest = (st.graftOutNext x ds gs rest).reroot f := by
  have hsplit := listSplit_map (fun v => v.reroot st.cname (f v)) hv hnd hfix
  unfold OState.graftOutNext
  rw [reroot_eq_withVerts st f, graftOut_withVerts, hsplit]
  set pre := (listSplit st.verts ⟨x, ds, .copy (CForest.ofList (gs ++ rest))⟩).1
  set post := (listSplit st.verts ⟨x, ds, .copy (CForest.ofList (gs ++ rest))⟩).2
  have hV : (st.graftOut pre post x ds gs rest).verts = pre ++ ⟨x, ds, .copy (CForest.ofList rest)⟩ :: post := rfl
  have hc : (st.graftOut pre post x ds gs rest).cname = st.cname := rfl
  rw [reroot_eq_withVerts, hV, hc, List.map_append, List.map_cons, hfix']
  rfl

end SymPlGH.Paper.Section14Record

