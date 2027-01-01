module

public import SymPlGH.Paper.Section14OpenUnmarkedCleanIter
public import SymPlGH.Paper.Section14OpenUnmarkedStripInv
public import SymPlGH.Decision.Even.Open.StateVisitTree

/-!
# The canonical cleaned state has the unmarked invariant (proof of Theorem 14.10)

The invariant of the unmarked open state (`UInv`, Lemma 14.23) holds in every state similar to a state that has it
(`UInv.of_similar`). So the state with every ghost removed at once has it (`uinv_canonU`), the canonical cleaned
state of a marked state has it (`uinv_canon`, `uinv_canon_of_stateInv`), and so does the canonical cleaned state
after a host visit (`uinv_canon_visitHost`). The trees and fringe trees of a state with the invariant are read node by
node (`UInv.nodesRead_verts`, `UInv.nodesRead_fringes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- Two lists related member by member with the same darts list the same darts. -/
theorem forall₂_map_ds {P : WRec D → WRec D → Prop} (hP : ∀ w w', P w w' → w.ds = w'.ds) :
    ∀ {l m : List (WRec D)}, List.Forall₂ P l m → l.map (·.ds) = m.map (·.ds)
  | _, _, .nil => rfl
  | _, _, .cons h r => by
      simp only [List.map_cons]
      rw [hP _ _ h, forall₂_map_ds hP r]

/-- **The listed vertices and faces up to order**: the records with the vertices, the black faces and the inner white
faces listed in another order. -/
theorem RecInv.perm {S : PermutationSystem D} {C : S.CheckerboardColouring} {verts verts' : List (D × List D)}
    {blacks blacks' whites whites' outers : List (List D)} (h : RecInv S C verts blacks whites outers)
    (pv : verts.Perm verts') (pb : blacks.Perm blacks') (pw : whites.Perm whites') :
    RecInv S C verts' blacks' whites' outers := by
  have pf : (blacks ++ whites ++ outers).flatten.Perm (blacks' ++ whites' ++ outers).flatten :=
    ((pb.append pw).append (List.Perm.refl outers)).flatten
  have pvf : (verts.flatMap fun v => v.1 :: v.2).Perm (verts'.flatMap fun v => v.1 :: v.2) :=
    pv.flatMap_right _
  exact
    { vertCycle := fun v hv => h.vertCycle v (pv.mem_iff.mpr hv)
      rootBlack := fun v hv => h.rootBlack v (pv.mem_iff.mpr hv)
      blackCycle := fun L hL => h.blackCycle L (pb.mem_iff.mpr hL)
      whiteCycle := fun L hL => h.whiteCycle L (pw.mem_iff.mpr hL)
      outerCycle := h.outerCycle
      vertNodup := pvf.nodup_iff.mp h.vertNodup
      vertCover := fun d => pvf.mem_iff.mp (h.vertCover d)
      faceNodup := pf.nodup_iff.mp h.faceNodup
      face_cover := fun d => pf.mem_iff.mp (h.face_cover d) }

/-- **The unmarked invariant holds in every similar state.** -/
theorem UInv.of_similar {s t : OState D} (h : s.Similar Kt.dim t) (hu : UInv Kt letters decs PM s) :
    UInv Kt letters decs PM t := by
  obtain ⟨S, C, vs, bs, ws, ps, om, cn, sg, fr, lt, lg, cr⟩ := s
  obtain ⟨S', C', vs', bs', ws', ps', om', cn', sg', fr', lt', lg', cr'⟩ := t
  have hb := h.base
  simp only [OState.base, Sigma.mk.inj_iff] at hb
  obtain ⟨rfl, hC⟩ := hb
  obtain rfl := eq_of_heq hC
  have e₁ : ps = ps' := h.pieces
  have e₂ : cn = cn' := h.cname
  have e₃ : fr = fr' := h.fringes
  have e₄ : lt = lt' := h.ltr
  subst e₁ e₂ e₃ e₄
  have pv : vs.Perm vs' := h.verts
  have pb : bs.Perm bs' := h.blacks
  have pl : lg.Perm lg' := h.legs
  have pc : cr.Perm cr' := h.corners
  obtain ⟨ws₀, pw₀, fw⟩ := h.whites
  have hwds : (ws.map (·.ds)).Perm (ws'.map (·.ds)) := by
    rw [forall₂_map_ds (fun _ _ hww => hww.1) fw]
    exact pw₀.map _
  have hci : (OState.cornerItems ⟨S, C, vs, bs, ws, ps, om, cn, sg, fr, lt, lg, cr⟩ : D → List Item) =
      OState.cornerItems ⟨S, C, vs', bs', ws', ps, om', cn, sg', fr, lt, lg', cr'⟩ := by
    funext d
    have hs := h.seg d
    unfold OState.cornerItems OState.black at *
    dsimp only at hs ⊢
    cases hd : C.faceColour (S.left d)
    · simp only [Bool.false_eq_true, ite_false]
      exact hs hd
    · rfl
  exact
    { records := by
        have hr := hu.records
        have pvr : (vs.map fun v => (v.root, v.ds)).Perm (vs'.map fun v => (v.root, v.ds)) := pv.map _
        exact hr.perm pvr pb hwds
      cname_inj := hu.cname_inj
      cname_mark := hu.cname_mark
      corners := pc.symm.trans (hu.corners.trans ((pb.flatten).map _))
      items := fun v hv => by
        rw [hu.items v (pv.mem_iff.mpr hv), hci]
      seg_legs := fun d hd x hx => by
        rw [← h.seg d hd] at hx
        exact hu.seg_legs d hd x hx
      tree_ok := fun v hv => hu.tree_ok v (pv.mem_iff.mpr hv)
      leaves_nodup := ((pv.flatMap_right _).nodup_iff).mp hu.leaves_nodup
      fringe_ok := hu.fringe_ok
      legs_nodup := pl.nodup_iff.mp hu.legs_nodup
      legs_obj := by
        refine List.Perm.trans ?_ (hu.legs_obj.trans pl)
        exact (((pv.flatMap_right _).append ((pb.flatten).flatMap_right _)).append
          (List.Perm.refl _)).symm
      region_mem := fun w' hw' => by
        obtain ⟨w, hw, hds, hR⟩ := forall₂_exists_mem_right fw (pw₀.mem_iff.mpr hw')
        have hwh : ∀ z ∈ w.ds, C.faceColour z = false := fun z hz =>
          h.white w.ds (List.mem_append_left _ (List.mem_map_of_mem hw)) z hz
        have hrd := h.reading_eq hwh
        have hm := hu.region_mem w hw
        rw [← hds]
        exact PM.ext (by rw [← hrd]; exact hm) fun l hl => hR l (by rw [hrd]; exact hl)
      pieces_face := hu.pieces_face
      outer_plane := fun hne => by
        have hm := hu.outer_plane hne
        exact PM.ext (by rw [← h.outerReading_eq]; exact hm) fun l hl => h.outer l (by rw [h.outerReading_eq]; exact hl)
      sel := hu.sel
      supply := hu.supply }

/-- **The state with every ghost removed at once keeps the unmarked invariant.** -/
theorem uinv_canonU {st : OState D} (hu : UInv Kt letters decs PM st) {ds₀ : List D}
    (hp : st.pieces = [.face ds₀]) : UInv Kt letters decs PM (st.canonU Kt) :=
  UInv.of_similar (dropGhosts_similar_canonU hu hp) (uinv_dropGhosts' hu hp)

/-- **The canonical cleaned state of a marked state has the unmarked invariant** when its strip has it. -/
theorem uinv_canon {s : OState D} (hu : UInv Kt letters decs PM s.strip) {ds : List D}
    (hp : s.pieces = [.face ds]) : UInv Kt letters decs PM (s.canon Kt) :=
  uinv_canonU hu (ds₀ := ds) hp

/-- **The canonical cleaned state of a marked state with one face piece has the unmarked invariant.** -/
theorem uinv_canon_of_stateInv {s : OState D} (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr)
    {ds : List D} (hp : s.pieces = [.face ds]) : UInv Kt letters decs PM (s.canon Kt) :=
  uinv_canon (OState.uinv_strip inv hsup hp) hp

/-- **The canonical cleaned state after a host visit has the unmarked invariant.** -/
theorem uinv_canon_visitHost {s : OState D} (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr)
    {ds : List D} (hp : s.pieces = [.face ds]) {x : D} {pl : VisitPlan D} (dat : VisitData (s.hostFrom x) pl) :
    UInv Kt letters decs PM (((s.hostFrom x).visitHost pl).canon Kt) :=
  uinv_canon_of_stateInv ((inv.hostFrom x).visitHost dat) hsup hp

/-- **The root trees of a state with the unmarked invariant are read node by node.** -/
theorem UInv.nodesRead_verts {st : OState D} (hu : UInv Kt letters decs PM st) :
    ∀ v ∈ st.verts, v.tree.NodesRead (Kt.strand (st.C.shore v.root)) st.ltr := fun v hv =>
  (CTree.nodesRead_iff st.ltr v.tree (hu.tree_ok v hv).1).mp (hu.tree_ok v hv).2.1.symm

/-- **The fringe trees of a state with the unmarked invariant are read node by node.** -/
theorem UInv.nodesRead_fringes {st : OState D} (hu : UInv Kt letters decs PM st) :
    ∀ d, ∀ f ∈ st.fringes d, f.2.NodesRead (Kt.strand f.1) st.ltr := fun d f hf =>
  (CTree.nodesRead_iff st.ltr f.2 (hu.fringe_ok d f hf).2.1).mp (hu.fringe_ok d f hf).2.2.1.symm

end SymPlGH.Decision.Even.Open
