module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitBase
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitReading

/-!
# The faces of the cups of the visit (Theorem 14.10, `The diagram`)

In the context of the visit of the unshaded bigon (`VisitCtx`) every visit is tagged with an edge of the host, the
face across such an edge is a white face of the record (`VisitCtx.face_across`), and it is the only face with a dart
across that edge (`VisitCtx.face_unique`). So the cup between the visits `i` and `i+1` is a cup of one face of the
record (`VisitCtx.seam_face`), its face `VisitCtx.cupFace` (`VisitCtx.cupFace_spec`, `VisitCtx.faceCup_index`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open WBVisitKeys

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]
variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- Every visit is tagged with an edge of the host. -/
theorem tag_host {p : ℕ × Visit} (hp : p ∈ V.visitTagged r) : ∃ y ∈ pl.L, p.1 = (e y).val := by
  rw [c.visitTagged_eq] at hp
  obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hm
  exact ⟨y, hy, rfl⟩

/-- **The face across an edge of the host** is a face of the record. -/
theorem face_across {y : Dt} (hy : y ∈ pl.L) :
    ∃ g < r.faces.length, (faceAt r g).1.any (fun w => r.graph.R w == (e y).val) = true := by
  have hw : t.C.faceColour (t.S.right y) = false := by
    rw [t.C.colourAcrossEdge, c.vf.hostBlack y hy]; rfl
  obtain ⟨f, hf, hm⟩ := vac_white_dart_face c.hu c.den hw
  obtain ⟨g, hg, rfl⟩ := List.mem_iff_getElem.mp hf
  refine ⟨g, hg, List.any_eq_true.mpr ⟨_, by unfold faceAt; rw [List.getD_eq_getElem _ _ hg]; exact hm, ?_⟩⟩
  rw [c.R_enum, t.C.pairInvolutive]; simp

/-- **Only one face has a dart across a given edge.** -/
theorem face_unique {E g g' : ℕ} (hg : g < r.faces.length) (hg' : g' < r.faces.length)
    (h : (faceAt r g).1.any (fun w => r.graph.R w == E) = true)
    (h' : (faceAt r g').1.any (fun w => r.graph.R w == E) = true) : g = g' := by
  obtain ⟨w, hw, hwE⟩ := List.any_eq_true.mp h
  obtain ⟨w', hw', hwE'⟩ := List.any_eq_true.mp h'
  have hf : faceAt r g ∈ r.faces := by unfold faceAt; rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem _
  have hf' : faceAt r g' ∈ r.faces := by unfold faceAt; rw [List.getD_eq_getElem _ _ hg']; exact List.getElem_mem _
  have hwl : w < r.graph.count := c.si.facesNodup.2.1 _ hf w hw
  have hwl' : w' < r.graph.count := c.si.facesNodup.2.1 _ hf' w' hw'
  have hRw : (e (t.S.right (e.symm ⟨w, hwl⟩))).val = E := by
    rw [← c.R_enum]; simpa using hwE
  have hRw' : (e (t.S.right (e.symm ⟨w', hwl'⟩))).val = E := by
    rw [← c.R_enum]; simpa using hwE'
  have hx := c.right_inj (c.val_inj (hRw.trans hRw'.symm))
  have hww : w = w' := by
    have := congrArg (fun x => (e x).val) hx
    simpa using this
  subst hww
  by_contra hne
  have hp := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp c.si.facesNodup.1).2
  unfold faceAt at hw hw'
  rw [List.getD_eq_getElem _ _ hg] at hw
  rw [List.getD_eq_getElem _ _ hg'] at hw'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp g g' hg hg' hlt hw hw'
  · exact hp g' g hg' hg hlt hw' hw

omit c in
theorem visitAt_of_getElem? {i : ℕ} {a : ℕ × Visit} (h : (V.visitTagged r)[i]? = some a) : V.visitAt r i = a.2 := by
  unfold WBVisitKeys.visitAt; rw [List.getD_eq_getElem?_getD, h]; rfl

/-- **The cup between the visits `i` and `i+1` is a cup of a face.** -/
theorem seam_face {i : ℕ} (hin : i + 1 < V.nVisits r) :
    ∃ g < r.faces.length, ∃ cp ∈ V.faceC r g, cp.1.ks = (V.leaveIt r i).ks ∧ cp.2.ks = (V.enterIt r (i + 1)).ks := by
  obtain ⟨a, b, ha, hb, hm⟩ := tagCups_of_index r V (V.visitTagged r) i hin
  obtain ⟨y, hy, hby⟩ := c.tag_host (List.mem_of_getElem? hb)
  obtain ⟨g, hg, hany⟩ := c.face_across hy
  refine ⟨g, hg, (V.leaveOf r a.2, V.enterOf r b.2), ?_, by simp only [leaveIt, enterIt, visitAt_of_getElem? ha],
    by simp only [leaveIt, enterIt, visitAt_of_getElem? hb]⟩
  unfold faceC WBVisitKeys.faceCups
  refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩
  rw [hby]; exact hany

omit c in
/-- **The face of the cup `i`.** -/
def cupFace (r : Record) (V : WBVisitKeys) (i : ℕ) : ℕ :=
  open Classical in
  if h : ∃ g < r.faces.length, ∃ cp ∈ V.faceC r g, cp.1.ks = (V.leaveIt r i).ks then Classical.choose h else 0

theorem cupFace_spec {i : ℕ} (hin : i + 1 < V.nVisits r) :
    cupFace r V i < r.faces.length ∧ ∃ cp ∈ V.faceC r (cupFace r V i), cp.1.ks = (V.leaveIt r i).ks := by
  have h : ∃ g < r.faces.length, ∃ cp ∈ V.faceC r g, cp.1.ks = (V.leaveIt r i).ks := by
    obtain ⟨g, hg, cp, hcp, h1, -⟩ := c.seam_face hin
    exact ⟨g, hg, cp, hcp, h1⟩
  unfold cupFace
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- **A cup of a face is the cup between two consecutive visits, of that face.** -/
theorem faceCup_index {g : ℕ} (hg : g < r.faces.length) {cp : RItem × RItem} (hcp : cp ∈ V.faceC r g) :
    ∃ i, i + 1 < V.nVisits r ∧ cupFace r V i = g ∧ cp.1.ks = (V.leaveIt r i).ks ∧
      cp.2.ks = (V.enterIt r (i + 1)).ks := by
  have tagOf : ∀ {g' : ℕ} {cp' : RItem × RItem}, cp' ∈ V.faceC r g' →
      ∃ k a b, (V.visitTagged r)[k]? = some a ∧ (V.visitTagged r)[k + 1]? = some b ∧
        cp' = (V.leaveOf r a.2, V.enterOf r b.2) ∧ (faceAt r g').1.any (fun w => r.graph.R w == b.1) = true := by
    intro g' cp' h
    unfold faceC WBVisitKeys.faceCups at h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨hp, hface⟩ := List.mem_filter.mp hp
    obtain ⟨k, a, b, ha, hb, rfl⟩ := tagCups_mem_index r V _ hp
    exact ⟨k, a, b, ha, hb, rfl, hface⟩
  obtain ⟨k, a, b, ha, hb, rfl, hany⟩ := tagOf hcp
  have hkn : k + 1 < V.nVisits r := by
    have := (List.getElem?_eq_some_iff.mp hb).1; simpa using this
  refine ⟨k, hkn, ?_, by simp only [leaveIt, enterIt, visitAt_of_getElem? ha], by simp only [leaveIt, enterIt, visitAt_of_getElem? hb]⟩
  obtain ⟨hlt, cp'', hcp'', h1⟩ := c.cupFace_spec hkn
  obtain ⟨k', a', b', ha', hb', rfl, hany'⟩ := tagOf hcp''
  have hok : ∀ {j : ℕ} {x : ℕ × Visit}, (V.visitTagged r)[j]? = some x → visitOk r x.2 :=
    fun hx => c.visits_ok (List.mem_of_getElem? hx)
  have hlv := V.leaveOf_inj r (hok ha') (hok ha) (by rw [h1]; simp only [leaveIt, visitAt_of_getElem? ha])
  have hk : k' = k := by
    have hj := List.getElem?_eq_some_iff.mp ha'
    have hj' := List.getElem?_eq_some_iff.mp ha
    have e1 : ((V.visitTagged r).map Prod.snd)[k']'(by simpa using hj.1) =
        ((V.visitTagged r).map Prod.snd)[k]'(by simpa using hj'.1) := by
      simp [hj.2, hj'.2, hlv]
    exact (c.visits_nodup.getElem_inj_iff).mp e1
  subst hk
  rw [hb] at hb'
  cases hb'
  exact c.face_unique hlt hg hany' hany

end VisitCtx

end SymPlGH.Paper.Section14Record
