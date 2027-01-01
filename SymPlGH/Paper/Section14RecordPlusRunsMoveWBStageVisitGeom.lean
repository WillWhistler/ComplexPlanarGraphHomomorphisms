module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitCupFaces
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpotA
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitBackCyc
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitAdj
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvStage
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvKeyed
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvInputs

/-!
# The faces of the visit (Theorem 14.10, `The diagram`)

In the context of the visit of the unshaded bigon (`VisitCtx`) the facts of the faces of the visit hold with the face
`VisitCtx.cupFace r V i` of the cup `i` (`VisitCtx.visitGeom`): an item of a new reading is an old item other than the
far side of `κQ`, a side of a cup of its face, or the entering side of the first visit or the leaving side of the last
(`VisitCtx.newItem_class`, `VisitCtx.kQfar_not_new`); the far side of `κQ` is read at the corner `q`, in a face where
the leaving side of the last visit is read.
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

theorem faceAt_mem_faces {r : Record} {g : ℕ} (hg : g < r.faces.length) : faceAt r g ∈ r.faces := by
  unfold faceAt; rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem _

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

theorem visitsOk : V.VisitsOk r := ⟨c.visits_nodup, fun _ hp => c.visits_ok hp, c.hb _ c.kQ_key⟩

theorem nVisits_pos : 0 < V.nVisits r := List.length_pos_iff.mpr c.visitTagged_ne

theorem firstKs_eq : V.firstKs r = some (V.enterIt r 0).ks := by
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil c.visitTagged_ne
  unfold WBVisitKeys.firstKs enterIt WBVisitKeys.visitAt
  rw [c.visitList_eq, hl]; rfl

theorem lastKs_eq : V.lastKs r = some (V.leaveIt r (V.nVisits r - 1)).ks := by
  have hn := c.nVisits_pos
  have hl : V.nVisits r - 1 < (V.visitTagged r).length := by simp only [nVisits] at hn ⊢; omega
  unfold WBVisitKeys.lastKs leaveIt
  rw [c.visitList_eq, List.getLast?_map, List.getLast?_eq_getElem?, visitAt_eq hl,
    List.getElem?_eq_getElem hl]
  rfl

/-- **Every item of a new reading** is old, a cup side, or the entering side of the first visit or the leaving side
of the last. -/
theorem newItem_class {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {it : RItem}
    (hit : it ∈ Record.faceReading (V.faceAfter r f)) :
    it.key < V.b ∨ inCups (V.faceCups r f) it = true ∨ V.firstKs r = some it.ks ∨ V.lastKs r = some it.ks := by
  obtain ⟨hold, hcyc, -⟩ := c.visit_face_facts hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp c.si.facesNodup.1).1 f hf
  rw [faceReading_new_eq hlt hnd hlen hcyc V] at hit
  obtain ⟨E, hE, hitE⟩ := List.mem_flatten.mp hit
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hE)
  exact c.newEntry_class hf hold hcyc hw it hitE

/-- **No item with the key `κQ` is read in a face after the visit.** -/
theorem key_ne_kQ_new {g : ℕ} (hg : g < r.faces.length) {x : RItem} (hx : x ∈ V.faceN r g) : x.key ≠ V.kQ := by
  intro hxk
  have hm := reading_mem_visitBase_items hg hx
  have hlen := c.si.facesNodup.2.2
  have hkb : V.kQ < V.b := c.hb _ c.kQ_key
  rcases List.mem_append.mp ((V.visitBase_allItems_perm r).subset hm) with h | h
  · rcases allKept_mem hlen h with ⟨k, hk⟩ | ⟨-, hne⟩
    · -- an item of a stretch: its tree is a stretch tree, while `κQ` is a key of a vertex tree
      unfold Record.stretchItems at hk
      obtain ⟨u, hu, hit⟩ := List.mem_flatMap.mp hk
      have hkey : V.kQ ∈ u.2.keys := hxk ▸ RTree.visit_key_mem u.2 hit
      have huB : u.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
        cases hl : r.stretches.lookup k with
        | none => rw [hl] at hu; simp at hu
        | some l =>
          rw [hl, Option.getD_some] at hu
          obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.mp hl
          exact List.mem_flatMap.mpr ⟨(k, l),
            (by rw [he]; exact List.mem_append_right _ List.mem_cons_self), List.mem_map_of_mem hu⟩
      obtain ⟨wQ, hwQ, rest, -, hwQt⟩ := c.treeQ
      have hmemQ : V.kQ ∈ wQ.2.keys := by
        rcases hwQt with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.keys, RForest.keys]
      have hnd := c.si.keysNodup
      unfold Record.rtrees at hnd
      rw [List.flatMap_append] at hnd
      exact List.disjoint_of_nodup_append hnd
        (List.mem_flatMap.mpr ⟨wQ.2, List.mem_map_of_mem hwQ, hmemQ⟩)
        (List.mem_flatMap.mpr ⟨u.2, huB, hkey⟩)
    · exact hne hxk
  · have := allNew_key_ge hlen h
    omega

/-- **The far side of `κQ` is read in no face after the visit.** -/
theorem kQfar_not_new {g : ℕ} (hg : g < r.faces.length) :
    (⟨V.kQ, some true, V.PQ⟩ : RItem) ∉ V.faceN r g := fun hx => c.key_ne_kQ_new hg hx rfl

/-- **The far side of `κQ` is read in a face where the leaving side of the last visit is read.** -/
theorem last_face : ∃ Y < r.faces.length, (∃ x ∈ V.faceN r Y, x.ks = (V.leaveIt r (V.nVisits r - 1)).ks) ∧
    (⟨V.kQ, some true, V.PQ⟩ : RItem) ∈ faceO r Y := by
  -- the corner `q` is white, a dart of a face
  have hqL : t.S.right pl.q ∈ pl.L := List.mem_of_getLast? c.vf.last
  have hqw : t.C.faceColour pl.q = false := by
    have h1 := c.vf.hostBlack _ hqL
    rw [t.C.colourAcrossEdge] at h1
    simpa using h1
  obtain ⟨f, hf, hqf⟩ := vac_white_dart_face c.hu c.den hqw
  obtain ⟨Y, hY, rfl⟩ := List.mem_iff_getElem.mp hf
  have hfY : faceAt r Y = r.faces[Y] := by unfold faceAt; rw [List.getD_eq_getElem _ _ hY]
  obtain ⟨hold, hcyc, hwhite⟩ := c.visit_face_facts hf
  have hlt : ∀ i ∈ r.faces[Y].1, i < r.graph.count := c.si.facesNodup.2.1 _ hf
  have hlen : r.faces[Y].2.1.length = r.faces[Y].1.length := c.si.facesNodup.2.2 _ hf
  have hnd : r.faces[Y].1.Nodup := (List.nodup_flatMap.mp c.si.facesNodup.1).1 _ hf
  have hqd : pl.q ∈ dartsOf e r.faces[Y].1 := vac_mem_dartsOf e |>.mpr hqf
  have hold' : (⟨V.kQ, some true, V.PQ⟩ : RItem) ∈ faceO r Y := by
    show _ ∈ Record.faceReading (faceAt r Y)
    rw [hfY, faceReading_old_eq (e := e) hlt hnd hlen]
    refine List.mem_flatten.mpr ⟨faceOld r e r.faces[Y] pl.q,
      List.mem_reverse.mpr (List.mem_map_of_mem hqd), ?_⟩
    rw [c.old_split hf hold hcyc hwhite hqd, if_pos rfl]
    simp
  refine ⟨Y, hY, ?_, hold'⟩
  -- read back, the new reading of the face is the old one up to the start
  obtain ⟨s, hs⟩ := c.back_cyc hf
  have hm : (⟨V.kQ, some true, V.PQ⟩ : RItem) ∈
      (Record.faceReading (V.faceAfter r r.faces[Y])).filterMap (V.visitBack r) := by
    rw [hs, List.mem_rotate]
    have h' : (⟨V.kQ, some true, V.PQ⟩ : RItem) ∈ Record.faceReading (faceAt r Y) := hold'
    rw [hfY] at h'
    exact h'
  obtain ⟨x, hx, hxb⟩ := List.mem_filterMap.mp hm
  refine ⟨x, by show x ∈ Record.faceReading (V.faceAfter r (faceAt r Y)); rw [hfY]; exact hx, ?_⟩
  unfold WBVisitKeys.visitBack at hxb
  split_ifs at hxb with h1 h2 h3
  · cases hxb
    have h' := c.kQfar_not_new hY
    simp only [faceN] at h'
    rw [hfY] at h'
    exact absurd hx h'
  · cases hxb
  · rw [c.lastKs_eq] at h3
    exact (Option.some.inj h3).symm

omit c in
theorem sideIdx_none_of_lt {it : RItem} (hk : it.key < V.b) : V.sideIdx r it = none := by
  cases hs : V.sideIdx r it with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨a, lv⟩ := p
    have h := congrArg Prod.fst (sideIdx_some hs).2
    have hge : V.b ≤ V.visitKey r (V.visitAt r a) := V.visitKey_ge r _
    cases lv
    · simp only [RItem.ks, Bool.false_eq_true, ↓reduceIte, V.enterOf_key] at h; omega
    · simp only [RItem.ks, ↓reduceIte, V.leaveOf_key] at h; omega

omit c in
theorem key_ge_of_sideIdx {it : RItem} (hs : V.sideIdx r it ≠ none) : V.b ≤ it.key := by
  by_contra h
  exact hs (sideIdx_none_of_lt (by omega))

omit c in
theorem old_mem_allItems {g : ℕ} (hg : g < r.faces.length) {x : RItem} (hx : x ∈ faceO r g) : x ∈ r.allItems := by
  refine List.mem_flatMap.mpr ⟨faceAt r g, faceAt_mem_faces hg, ?_⟩
  change x ∈ Record.faceReading (faceAt r g) at hx
  unfold Record.faceReading at hx
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
  exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mp hl, hx⟩

/-- **The two sides of a cup of a face are read in its new reading.** -/
theorem cup_sides_mem {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {cp : RItem × RItem}
    (hcp : cp ∈ V.faceCups r f) :
    (∃ x ∈ Record.faceReading (V.faceAfter r f), x.ks = cp.1.ks) ∧
      (∃ x ∈ Record.faceReading (V.faceAfter r f), x.ks = cp.2.ks) := by
  obtain ⟨hold, hcyc, -⟩ := c.visit_face_facts hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp c.si.facesNodup.1).1 f hf
  obtain ⟨j, hj, h1, h2⟩ := c.cup_adj hf hold hcyc hcp
  have m1 := h1 ▸ List.getElem_mem hj
  have m2 := h2 ▸ List.getElem_mem (Nat.mod_lt (j + 1) (by omega))
  rw [← faceReading_new_eq hlt hnd hlen hcyc V] at m1 m2
  obtain ⟨x, hx, hxk⟩ := List.mem_map.mp m1
  obtain ⟨y, hy, hyk⟩ := List.mem_map.mp m2
  exact ⟨⟨x, hx, hxk⟩, ⟨y, hy, hyk⟩⟩

theorem cupMem_at {i : ℕ} (hi : i + 1 < V.nVisits r) : ∃ cp ∈ V.faceC r (cupFace r V i),
    cp.1.ks = (V.leaveIt r i).ks ∧ cp.2.ks = (V.enterIt r (i + 1)).ks := by
  obtain ⟨hlt, cp, hcp, h1⟩ := c.cupFace_spec hi
  obtain ⟨i', hi', -, h1', h2'⟩ := c.faceCup_index hlt hcp
  have hV := c.visitsOk
  have hii : i' = i := hV.visitAt_inj (by omega) (by omega)
    (V.leaveOf_inj r (hV.ok_at (by omega)) (hV.ok_at (by omega)) (h1'.symm.trans h1))
  subst hii
  exact ⟨cp, hcp, h1, h2'⟩

/-- **The facts of the faces of the visit**, with the face `cupFace r V i` of the cup `i`. -/
theorem visitGeom : V.VisitGeom r (cupFace r V) where
  vok := c.visitsOk
  npos := c.nVisits_pos
  spot := fun _ hg => c.readingSpot' hg
  nodupN := fun _ hg => c.newReading_ks_nodup_ctx (faceAt_mem_faces hg)
  cf_lt := fun _ hi => (c.cupFace_spec hi).1
  cupMem := fun _ hi => c.cupMem_at hi
  cupClass := fun _ hg _ hcp => c.faceCup_index hg hcp
  sideMem := fun i hi => by
    obtain ⟨cp, hcp, h1, -⟩ := c.cupMem_at hi
    obtain ⟨⟨x, hx, hxk⟩, -⟩ := c.cup_sides_mem (faceAt_mem_faces (c.cupFace_spec hi).1) hcp
    exact ⟨x, hx, hxk.trans h1⟩
  newClass := fun g hg x hx => by
    rcases c.newItem_class (faceAt_mem_faces hg) hx with hk | hc | hf | hl
    · exact .inl ⟨sideIdx_none_of_lt hk, hk, fun h => c.kQfar_not_new hg (h ▸ hx)⟩
    · obtain ⟨cp, hcp, hks⟩ := List.any_eq_true.mp hc
      obtain ⟨i, hi, hcf, h1, h2⟩ := c.faceCup_index hg hcp
      simp only [Bool.or_eq_true, beq_iff_eq] at hks
      exact .inr (.inr (.inr ⟨i, hi, hcf, hks.imp (fun h => h.symm.trans h1) (fun h => h.symm.trans h2)⟩))
    · rw [c.firstKs_eq] at hf
      exact .inr (.inl (Option.some.inj hf).symm)
    · rw [c.lastKs_eq] at hl
      exact .inr (.inr (.inl (Option.some.inj hl).symm))
  sideLen := fun g hg x hx hs => by
    rw [new_of_key_ge c.visitSpot c.si (reading_mem_visitBase_items hg hx) (key_ge_of_sideIdx hs)]
  last := c.last_face
  oldClass := fun g hg x hx => by
    have hm := old_mem_allItems hg hx
    exact ⟨c.baseFacts.itemKey x hm, fun h => c.kQ_item (c.si.itemsOfTrees x hm) h⟩
  first := c.firstKs_eq
  final := c.lastKs_eq
  nodeLt := fun _ hg _ hx => newReading_node_lt c.si c.visitSpot hg hx
  oldNodeLt := fun _ hg _ hx => vac_item_node_lt c.si (old_mem_allItems hg hx)

end VisitCtx

end SymPlGH.Paper.Section14Record
