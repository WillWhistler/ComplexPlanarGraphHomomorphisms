module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitGeom
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitRecTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitFinal

/-!
# The crossings after the visit (Theorem 14.10, `The diagram`)

In the context of the visit of the unshaded bigon (`VisitCtx`) the new crossings of the record after the visit are
those of the visits, one for each, by the node `PQ` (`VisitCtx.newCross_iff`): the crossing above a visited root,
the crossing on the leg of a visited corner leaf, and the crossing at the root of a visited hanging tree. Its passage
is exchanged exactly when the entering side of the visit is a far side, at a corner leaf. With the crossing `κQ`
dropped, the crossings, passages and readout leaves of the record after the visit are those of the record before it
with the crossings of the visits added (`VisitCtx.cross_iff`, `VisitCtx.invs_iff`, `VisitCtx.reads_eq`).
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

theorem exists_index_of_mem {r : Record} {V : WBVisitKeys} {p : ℕ × Visit} (hp : p ∈ V.visitTagged r) :
    ∃ a < V.nVisits r, V.visitAt r a = p.2 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hp
  exact ⟨a, ha, visitAt_eq ha⟩

theorem visitAt_mem {r : Record} {V : WBVisitKeys} {a : ℕ} (ha : a < V.nVisits r) :
    ∃ p ∈ V.visitTagged r, V.visitAt r a = p.2 :=
  ⟨_, List.getElem_mem ha, visitAt_eq ha⟩

/-- **The transposition of the keys** of `κQ` and of the first visit. -/
def visitKeyPerm (r : Record) (V : WBVisitKeys) (κ : ℕ) : ℕ := Equiv.swap V.kQ (V.visitKey r (V.visitAt r 0)) κ

theorem visitKeyPerm_invol (r : Record) (V : WBVisitKeys) (κ : ℕ) : visitKeyPerm r V (visitKeyPerm r V κ) = κ := by
  unfold visitKeyPerm; exact Equiv.swap_apply_self _ _ _

/-- The passage of the crossing of a visit: exchanged when its entering side is a far side. -/
abbrev visitInv (r : Record) (V : WBVisitKeys) (a : ℕ) : Bool := (V.enterIt r a).side == some true

/-- **The keys of the visits whose passage is exchanged**: those of the visited corner leaves. -/
def visitFlipKeys (r : Record) (V : WBVisitKeys) : List ℕ :=
  (List.range (V.nVisits r)).filterMap fun a => if visitInv r V a then some (V.visitKey r (V.visitAt r a)) else none

theorem mem_visitFlipKeys {r : Record} {V : WBVisitKeys} {κ : ℕ} :
    κ ∈ visitFlipKeys r V ↔ ∃ a < V.nVisits r, visitInv r V a = true ∧ κ = V.visitKey r (V.visitAt r a) := by
  unfold visitFlipKeys
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, h⟩
    split at h
    · next hv => exact ⟨a, ha, hv, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨a, ha, hv, rfl⟩
    exact ⟨a, ha, by rw [if_pos hv]⟩

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **The new crossings of the record after the visit are those of the visits**, with their passages. -/
theorem newCross_iff (κ : ℕ) (v : Bool) :
    (((∃ w ∈ r.vertexTrees, V.visited r w.1 = true ∧ κ = V.cornerKey w.1) ∧ v = false) ∨
      ((∃ w ∈ r.vertexTrees, ∃ cn ∈ w.2.cornerNames, V.leafKey r cn = some κ) ∧ v = true) ∨
      ((∃ s ∈ r.stretches, s.1 ∈ V.host r ∧ ∃ j < s.2.length, κ = V.fringeKey r s.1 j) ∧ v = false)) ↔
    ∃ a < V.nVisits r, κ = V.visitKey r (V.visitAt r a) ∧ v = visitInv r V a := by
  have hs := c.visitSpot
  -- a visited corner is a visit
  have corner : ∀ x < r.graph.count, V.visited r x = true → ∃ a < V.nVisits r, V.visitAt r a = .corner x := by
    intro x hx hv
    have hx' : (e (e.symm ⟨x, hx⟩)).val = x := by simp
    have hcsd := (c.visited_iff' (e.symm ⟨x, hx⟩)).mp (by rw [hx']; exact hv)
    obtain ⟨a, ha, hva⟩ := exists_index_of_mem (c.mem_VT_corner hcsd)
    exact ⟨a, ha, by rw [hva, hx']⟩
  constructor
  · rintro (⟨⟨w, hw, hvis, rfl⟩, rfl⟩ | ⟨⟨w, hw, cn, hcn, hk⟩, rfl⟩ | ⟨⟨s, hsm, hsh, j, hj, rfl⟩, rfl⟩)
    · obtain ⟨a, ha, hva⟩ := corner w.1 (c.roots_lt w hw) hvis
      have hroot : isRoot r w.1 = true := List.any_eq_true.mpr ⟨w, hw, by simp⟩
      refine ⟨a, ha, by rw [hva]; rfl, ?_⟩
      simp [visitInv, enterIt, hva, enterOf, enterItem, hroot]
    · obtain ⟨x, hx, rfl, hvis, hroot, -⟩ := leafKey_spec r V hk
      obtain ⟨a, ha, hva⟩ := corner x hx hvis
      refine ⟨a, ha, by rw [hva]; rfl, ?_⟩
      simp [visitInv, enterIt, hva, enterOf, enterItem, hroot]
    · obtain ⟨y, hy, hys⟩ := List.mem_map.mp (c.host_eq ▸ hsh)
      have hst : stretch r s.1 = s.2 := by
        unfold stretch
        rw [(lookup_eq_some_iff c.si.stretchesKeyed.1).mpr hsm]; rfl
      have hj' : j < (t.fringes y).length := by rw [← c.stretch_len y, hys, hst]; exact hj
      obtain ⟨a, ha, hva⟩ := exists_index_of_mem (c.mem_VT_fringe hy hj')
      exact ⟨a, ha, by rw [hva, ← hys]; rfl, by simp [visitInv, enterIt, hva, enterOf]⟩
  · rintro ⟨a, ha, rfl, rfl⟩
    obtain ⟨p, hp, hva⟩ := visitAt_mem ha
    obtain ⟨hph, (⟨x, hx, hxc, hvis⟩ | ⟨j, hj, hjl⟩)⟩ := visitTagged_spec hs c.si.keysNodup c.si.stretchesKeyed hp
    · rw [hva, hx]
      cases hroot : isRoot r x
      · -- a corner leaf
        right; left
        obtain ⟨w, hw, hcn⟩ := List.mem_flatMap.mp (hs.leaf_visited x hxc hvis hroot)
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
        refine ⟨⟨w', hw', _, hcn, ?_⟩, by simp [visitInv, enterIt, hva, hx, enterOf, enterItem, hroot]⟩
        unfold leafKey
        cases hf : (List.range r.graph.count).find?
            (fun y => V.visited r y && !isRoot r y && r.graph.cornerNames.getD y 0 == r.graph.cornerNames.getD x 0) with
        | none =>
          exfalso
          have := List.find?_eq_none.mp hf x (List.mem_range.mpr hxc)
          simp [hvis, hroot] at this
        | some y =>
          have hpy := List.find?_some hf
          have hy := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpy
          rw [hs.names_inj y hy x hxc hpy.1.1 hvis hpy.1.2 hroot hpy.2]
          rfl
      · -- a root
        left
        obtain ⟨w, hw, hwx⟩ := List.any_eq_true.mp hroot
        have hwx : w.1 = x := by simpa using hwx
        refine ⟨⟨w, hw, by rw [hwx]; exact hvis, by rw [hwx]; rfl⟩,
          by simp [visitInv, enterIt, hva, hx, enterOf, enterItem, hroot]⟩
    · rw [hva, hj]
      right; right
      cases hl : r.stretches.lookup p.1 with
      | none => unfold stretch at hjl; rw [hl] at hjl; simp at hjl
      | some l =>
        have hm := (lookup_eq_some_iff c.si.stretchesKeyed.1).mp hl
        unfold stretch at hjl; rw [hl] at hjl
        exact ⟨⟨(p.1, l), hm, hph, j, by simpa using hjl, rfl⟩,
          by simp [visitInv, enterIt, hva, hj, enterOf]⟩

theorem crossKeys_nodup : ((Record.crossingItems r).map Prod.fst).Nodup := by
  unfold Record.crossingItems
  rw [List.map_flatMap]
  exact c.si.keysNodup.sublist (flatMap_sublist_of_forall fun t _ => RTree.crossingsKN_keys_sub t)

theorem kQ_cross_node {p : ℕ} (h : (V.kQ, p) ∈ Record.crossingItems r) : p = V.PQ := by
  have h1 := (lookup_eq_some_iff c.crossKeys_nodup).mpr h
  have h2 := (lookup_eq_some_iff c.crossKeys_nodup).mpr c.kQ_crossKN
  rw [h1] at h2; exact Option.some.inj h2

/-- The key `κQ` is a key of a vertex tree, so of no hanging tree. -/
theorem kQ_not_stretchKey {T : RTree} (hT : T ∈ r.stretchTrees) : V.kQ ∉ T.keys := by
  intro hk
  obtain ⟨wQ, hwQ, rest, -, hwQt⟩ := c.treeQ
  have hmemQ : V.kQ ∈ wQ.2.keys := by
    rcases hwQt with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.keys, RForest.keys]
  have hnd := c.si.keysNodup
  unfold Record.rtrees at hnd
  rw [List.flatMap_append] at hnd
  exact List.disjoint_of_nodup_append hnd (List.mem_flatMap.mpr ⟨wQ.2, List.mem_map_of_mem hwQ, hmemQ⟩)
    (List.mem_flatMap.mpr ⟨T, hT, hk⟩)

theorem kQ_not_read (p dd : ℕ) : (V.kQ, p, dd) ∉ Record.readoutItems r := by
  intro h
  obtain ⟨T, hT, hx⟩ := List.mem_flatMap.mp h
  have hkT : V.kQ ∈ T.keys := RTree.readoutsKND_keys T _ hx
  obtain ⟨wQ, hwQ, rest, -, hwQt⟩ := c.treeQ
  have hmemQ : V.kQ ∈ wQ.2.keys := by
    rcases hwQt with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.keys, RForest.keys]
  have hTQ : T = wQ.2 := eq_of_nodup_flatMap c.si.keysNodup hT
    (List.mem_append_left _ (List.mem_map_of_mem hwQ)) hkT hmemQ
  subst hTQ
  have hnd := c.keys_nodup_of hwQ
  rcases hwQt with h | ⟨h, -⟩
  · rw [h] at hx hnd
    simp only [RTree.readoutsKND, RForest.readoutsKND, List.nil_append] at hx
    have := RForest.readoutsKND_keys rest _ hx
    simp only [RTree.keys, RForest.keys, List.nil_append, List.cons_append, List.nodup_cons]
      at hnd
    exact hnd.1 (by simp [this])
  · rw [h] at hx
    simp [RTree.readoutsKND] at hx

theorem cross_split (x : ℕ × ℕ) : (x ∈ Record.crossingItems r ∧ x.1 ≠ V.kQ) ↔
    (∃ w ∈ r.vertexTrees, x ∈ w.2.crossingsKN ∧ x.1 ≠ V.kQ) ∨ x ∈ r.stretchTrees.flatMap RTree.crossingsKN := by
  unfold Record.crossingItems
  rw [Record.trees_split, List.flatMap_append, List.mem_append]
  constructor
  · rintro ⟨h | h, hk⟩
    · obtain ⟨T, hT, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hT
      exact .inl ⟨w, hw, hx, hk⟩
    · exact .inr h
  · rintro (⟨w, hw, hx, hk⟩ | h)
    · exact ⟨.inl (List.mem_flatMap.mpr ⟨w.2, List.mem_map_of_mem hw, hx⟩), hk⟩
    · refine ⟨.inr h, fun hk => ?_⟩
      obtain ⟨T, hT, hx⟩ := List.mem_flatMap.mp h
      exact c.kQ_not_stretchKey hT (hk ▸ RTree.crossingsKN_keys T x hx)

theorem invs_split (x : ℕ × Bool) : (x ∈ Record.crossingInvs r ∧ x.1 ≠ V.kQ) ↔
    (∃ w ∈ r.vertexTrees, x ∈ w.2.crossingsKI ∧ x.1 ≠ V.kQ) ∨ x ∈ r.stretchTrees.flatMap RTree.crossingsKI := by
  unfold Record.crossingInvs
  rw [Record.trees_split, List.flatMap_append, List.mem_append]
  constructor
  · rintro ⟨h | h, hk⟩
    · obtain ⟨T, hT, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hT
      exact .inl ⟨w, hw, hx, hk⟩
    · exact .inr h
  · rintro (⟨w, hw, hx, hk⟩ | h)
    · exact ⟨.inl (List.mem_flatMap.mpr ⟨w.2, List.mem_map_of_mem hw, hx⟩), hk⟩
    · refine ⟨.inr h, fun hk => ?_⟩
      obtain ⟨T, hT, hx⟩ := List.mem_flatMap.mp h
      exact c.kQ_not_stretchKey hT (hk ▸ RTree.crossingsKI_keys T x hx)

section Rec

variable {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K' Kt' letters' bank Gen)

/-- **The crossings after the visit**: the old ones but `κQ`, and those of the visits, by `PQ`. -/
theorem cross_iff (x : ℕ × ℕ) : x ∈ Record.crossingItems (V.visitRecord r ops) ↔
    (x ∈ Record.crossingItems r ∧ x.1 ≠ V.kQ) ∨ ∃ a < V.nVisits r, x = (V.visitKey r (V.visitAt r a), V.PQ) := by
  have e1 : Record.crossingItems (V.visitRecord r ops) = Record.crossingItems (V.visitBase r) := by
    unfold Record.crossingItems; rw [V.visitRecord_trees r ops]
  rw [e1, visitBase_cross, c.cross_split]
  obtain ⟨κ, p⟩ := x
  have key : ((∃ v ∈ r.vertexTrees, V.visited r v.1 = true ∧ (κ, p) = (V.cornerKey v.1, V.PQ)) ∨
      (∃ v ∈ r.vertexTrees, ∃ cn ∈ v.2.cornerNames, ∃ k, V.leafKey r cn = some k ∧ (κ, p) = (k, V.PQ)) ∨
      (∃ s ∈ r.stretches, s.1 ∈ V.host r ∧ ∃ j < s.2.length, (κ, p) = (V.fringeKey r s.1 j, V.PQ))) ↔
      ∃ a < V.nVisits r, (κ, p) = (V.visitKey r (V.visitAt r a), V.PQ) := by
    constructor
    · rintro (⟨v, hv, hvis, he⟩ | ⟨v, hv, cn, hcn, k, hk, he⟩ | ⟨s, hs, hsh, j, hj, he⟩) <;>
        simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
      · obtain ⟨a, ha, h1, -⟩ := (c.newCross_iff _ false).mp (.inl ⟨⟨v, hv, hvis, rfl⟩, rfl⟩)
        exact ⟨a, ha, by rw [← h1]⟩
      · obtain ⟨a, ha, h1, -⟩ := (c.newCross_iff _ true).mp (.inr (.inl ⟨⟨v, hv, cn, hcn, hk⟩, rfl⟩))
        exact ⟨a, ha, by rw [← h1]⟩
      · obtain ⟨a, ha, h1, -⟩ := (c.newCross_iff _ false).mp (.inr (.inr ⟨⟨s, hs, hsh, j, hj, rfl⟩, rfl⟩))
        exact ⟨a, ha, by rw [← h1]⟩
    · rintro ⟨a, ha, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases (c.newCross_iff _ _).mpr ⟨a, ha, rfl, rfl⟩ with
        ⟨⟨v, hv, hvis, h⟩, -⟩ | ⟨⟨v, hv, cn, hcn, hk⟩, -⟩ | ⟨⟨s, hs, hsh, j, hj, h⟩, -⟩
      · exact .inl ⟨v, hv, hvis, by rw [h]⟩
      · exact .inr (.inl ⟨v, hv, cn, hcn, _, hk, rfl⟩)
      · exact .inr (.inr ⟨s, hs, hsh, j, hj, by rw [h]⟩)
  rw [← key]
  exact or_assoc.symm

/-- **The passages after the visit**: the old ones but `κQ`, and those of the visits. -/
theorem invs_iff (x : ℕ × Bool) : x ∈ Record.crossingInvs (V.visitRecord r ops) ↔
    (x ∈ Record.crossingInvs r ∧ x.1 ≠ V.kQ) ∨
      ∃ a < V.nVisits r, x = (V.visitKey r (V.visitAt r a), visitInv r V a) := by
  have e1 : Record.crossingInvs (V.visitRecord r ops) = Record.crossingInvs (V.visitBase r) := by
    unfold Record.crossingInvs; rw [V.visitRecord_trees r ops]
  rw [e1, visitBase_invs, c.invs_split]
  obtain ⟨κ, v⟩ := x
  have key : ((∃ w ∈ r.vertexTrees, V.visited r w.1 = true ∧ (κ, v) = (V.cornerKey w.1, false)) ∨
      (∃ w ∈ r.vertexTrees, ∃ cn ∈ w.2.cornerNames, ∃ k, V.leafKey r cn = some k ∧ (κ, v) = (k, true)) ∨
      (∃ s ∈ r.stretches, s.1 ∈ V.host r ∧ ∃ j < s.2.length, (κ, v) = (V.fringeKey r s.1 j, false))) ↔
      ∃ a < V.nVisits r, (κ, v) = (V.visitKey r (V.visitAt r a), visitInv r V a) := by
    simp only [Prod.mk.injEq]
    rw [← c.newCross_iff κ v]
    constructor
    · rintro (⟨w, hw, hvis, rfl, rfl⟩ | ⟨w, hw, cn, hcn, k, hk, rfl, rfl⟩ | ⟨s, hs, hsh, j, hj, rfl, rfl⟩)
      · exact .inl ⟨⟨w, hw, hvis, rfl⟩, rfl⟩
      · exact .inr (.inl ⟨⟨w, hw, cn, hcn, hk⟩, rfl⟩)
      · exact .inr (.inr ⟨⟨s, hs, hsh, j, hj, rfl⟩, rfl⟩)
    · rintro (⟨⟨w, hw, hvis, rfl⟩, rfl⟩ | ⟨⟨w, hw, cn, hcn, hk⟩, rfl⟩ | ⟨⟨s, hs, hsh, j, hj, rfl⟩, rfl⟩)
      · exact .inl ⟨w, hw, hvis, rfl, rfl⟩
      · exact .inr (.inl ⟨w, hw, cn, hcn, κ, hk, rfl, rfl⟩)
      · exact .inr (.inr ⟨s, hs, hsh, j, hj, rfl, rfl⟩)
  rw [← key]
  exact or_assoc.symm

omit c in
theorem reads_eq : Record.readoutItems (V.visitRecord r ops) = Record.readoutItems r := by
  have e1 : Record.readoutItems (V.visitRecord r ops) = Record.readoutItems (V.visitBase r) := by
    unfold Record.readoutItems; rw [V.visitRecord_trees r ops]
  rw [e1, visitBase_reads]

end Rec

theorem vkey_inj {a a' : ℕ} (ha : a < V.nVisits r) (ha' : a' < V.nVisits r)
    (h : V.visitKey r (V.visitAt r a) = V.visitKey r (V.visitAt r a')) : a = a' :=
  c.visitsOk.visitAt_inj ha ha' (V.visitKey_inj r (c.visitsOk.ok_at ha) (c.visitsOk.ok_at ha') h)

omit c in
theorem tokKey_succ (j : ℕ) : V.tokKey r (j + 1) = V.visitKey r (V.visitAt r (j + 1)) := by
  unfold tokKey; rw [if_neg (by omega)]

theorem kQ_lt_b : V.kQ < V.b := c.hb _ c.kQ_key

section Facts

variable {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K' Kt' letters' bank Gen) {cf : ℕ → ℕ} (G : V.VisitGeom r cf)
include G

omit [Fintype Dt] [DecidableEq Dt] c in
theorem mem_cupsAll {j : ℕ} : j ∈ V.cupsBefore r cf r.faces.length ↔ j + 1 < V.nVisits r := by
  rw [mem_cupsBefore]
  exact ⟨fun h => h.1, fun h => ⟨h, G.cf_lt j h⟩⟩

omit [Fintype Dt] [DecidableEq Dt] c in
/-- A key other than `κQ` and that of the first visit is the key of a visit exactly when it is the key of the block
after a cup. -/
theorem visit_key_cases {κ : ℕ} (hκ : κ ≠ V.kQ) (hκ0 : κ ≠ V.visitKey r (V.visitAt r 0)) :
    (∃ a < V.nVisits r, κ = V.visitKey r (V.visitAt r a)) ↔ ∃ j ∈ V.cupsBefore r cf r.faces.length,
      κ = V.tokKey r (j + 1) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain _ | j := a
    · exact absurd rfl hκ0
    · exact ⟨j, (VisitCtx.mem_cupsAll G).mpr ha, by rw [tokKey_succ]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, (VisitCtx.mem_cupsAll G).mp hj, tokKey_succ j⟩

theorem runs_cross (κ p : ℕ) :
    (visitKeyPerm r V κ, p) ∈ Record.crossingItems (V.visitRecord r ops) ↔
      (κ, p) ∈ Record.crossingItems r ∨
        ∃ j ∈ V.cupsBefore r cf r.faces.length, (κ, p) = (V.tokKey r (j + 1), V.PQ) := by
  have B := c.baseFacts
  have hn := c.nVisits_pos
  have hkQ := c.kQ_lt_b
  have hk0 := V.visitKey_ge r (V.visitAt r 0)
  rw [c.cross_iff ops]
  unfold visitKeyPerm
  by_cases h1 : κ = V.kQ
  · subst h1
    rw [Equiv.swap_apply_left]
    constructor
    · rintro (⟨h, -⟩ | ⟨a, ha, he⟩)
      · exact absurd (B.crossKey _ _ h) (by omega)
      · simp only [Prod.mk.injEq] at he
        exact .inl (he.2 ▸ c.kQ_crossKN)
    · rintro (h | ⟨j, -, he⟩)
      · exact .inr ⟨0, hn, by rw [c.kQ_cross_node h]⟩
      · simp only [Prod.mk.injEq] at he
        have := V.visitKey_ge r (V.visitAt r (j + 1)); rw [tokKey_succ] at he; omega
  · by_cases h2 : κ = V.visitKey r (V.visitAt r 0)
    · subst h2
      rw [Equiv.swap_apply_right]
      constructor
      · rintro (⟨-, h⟩ | ⟨a, ha, he⟩)
        · exact absurd rfl h
        · simp only [Prod.mk.injEq] at he
          have := V.visitKey_ge r (V.visitAt r a); omega
      · rintro (h | ⟨j, hj, he⟩)
        · exact absurd (B.crossKey _ _ h) (by omega)
        · simp only [Prod.mk.injEq] at he
          rw [tokKey_succ] at he
          have := c.vkey_inj hn ((VisitCtx.mem_cupsAll G).mp hj) he.1
          omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      constructor
      · rintro (⟨h, -⟩ | ⟨a, ha, he⟩)
        · exact .inl h
        · simp only [Prod.mk.injEq] at he
          obtain ⟨j, hj, hje⟩ := (visit_key_cases G h1 h2).mp ⟨a, ha, he.1⟩
          exact .inr ⟨j, hj, by rw [← hje, he.2]⟩
      · rintro (h | ⟨j, hj, he⟩)
        · exact .inl ⟨h, h1⟩
        · simp only [Prod.mk.injEq] at he
          obtain ⟨a, ha, hae⟩ := (visit_key_cases G h1 h2).mpr ⟨j, hj, he.1⟩
          exact .inr ⟨a, ha, by rw [← hae, he.2]⟩

omit G in
theorem runs_read (κ p dd : ℕ) :
    (visitKeyPerm r V κ, p, dd) ∈ Record.readoutItems (V.visitRecord r ops) ↔ (κ, p, dd) ∈ Record.readoutItems r := by
  have B := c.baseFacts
  have hkQ := c.kQ_lt_b
  have hk0 := V.visitKey_ge r (V.visitAt r 0)
  rw [reads_eq ops]
  unfold visitKeyPerm
  by_cases h1 : κ = V.kQ
  · subst h1
    rw [Equiv.swap_apply_left]
    exact ⟨fun h => absurd (B.readKey _ _ _ h) (by omega), fun h => absurd h (c.kQ_not_read p dd)⟩
  · by_cases h2 : κ = V.visitKey r (V.visitAt r 0)
    · subst h2
      rw [Equiv.swap_apply_right]
      exact ⟨fun h => absurd h (c.kQ_not_read p dd), fun h => absurd (B.readKey _ _ _ h) (by omega)⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

omit G in
theorem runs_node (κ p : ℕ)
    (h : (κ, p) ∈ Record.crossingItems (V.visitRecord r ops)) (hS : κ ∈ visitFlipKeys r V) : p = V.PQ := by
  obtain ⟨a, ha, -, rfl⟩ := mem_visitFlipKeys.mp hS
  rcases (c.cross_iff ops _).mp h with ⟨h', -⟩ | ⟨a', -, he⟩
  · have := c.baseFacts.crossKey _ _ h'
    have := V.visitKey_ge r (V.visitAt r a); omega
  · simp only [Prod.mk.injEq] at he; exact he.2

omit G in
theorem runs_inv (hkR : ((V.visitRecord r ops).trees.flatMap RTree.keys).Nodup) :
    ∀ κ ∈ visitFlipKeys r V, (Record.crossingInvs (V.visitRecord r ops)).lookup κ = some true := by
  intro κ hS
  obtain ⟨a, ha, hv, rfl⟩ := mem_visitFlipKeys.mp hS
  refine (lookup_eq_some_iff (crossingInvs_keys_nodup hkR)).mpr ((c.invs_iff ops _).mpr (.inr ⟨a, ha, ?_⟩))
  rw [hv]

theorem runs_look (hkR : ((V.visitRecord r ops).trees.flatMap RTree.keys).Nodup) (κ : ℕ) :
    (if visitKeyPerm r V κ ∈ visitFlipKeys r V then
      ((Record.crossingInvs (V.visitRecord r ops)).lookup (visitKeyPerm r V κ)).map (fun _ => false)
      else (Record.crossingInvs (V.visitRecord r ops)).lookup (visitKeyPerm r V κ)) =
    if ∃ j ∈ V.cupsBefore r cf r.faces.length, κ = V.tokKey r (j + 1) then some false
      else (Record.crossingInvs r).lookup κ := by
  have B := c.baseFacts
  have hn := c.nVisits_pos
  have hkQ := c.kQ_lt_b
  have hk0 := V.visitKey_ge r (V.visitAt r 0)
  have hndR := crossingInvs_keys_nodup hkR
  have hndr : ((Record.crossingInvs r).map Prod.fst).Nodup := crossingInvs_keys_nodup c.si.keysNodup
  -- the lookup at the key of a visit
  have atVisit : ∀ a < V.nVisits r, (if V.visitKey r (V.visitAt r a) ∈ visitFlipKeys r V then
      ((Record.crossingInvs (V.visitRecord r ops)).lookup (V.visitKey r (V.visitAt r a))).map (fun _ => false)
      else (Record.crossingInvs (V.visitRecord r ops)).lookup (V.visitKey r (V.visitAt r a))) = some false := by
    intro a ha
    have hl : (Record.crossingInvs (V.visitRecord r ops)).lookup (V.visitKey r (V.visitAt r a)) =
        some (visitInv r V a) :=
      (lookup_eq_some_iff hndR).mpr ((c.invs_iff ops _).mpr (.inr ⟨a, ha, rfl⟩))
    rw [hl]
    split
    · rfl
    · next hS =>
      cases hv : visitInv r V a
      · rfl
      · exact absurd (mem_visitFlipKeys.mpr ⟨a, ha, hv, rfl⟩) hS
  have notS : ∀ κ' < V.b, κ' ∉ visitFlipKeys r V := fun κ' hκ' hS => by
    obtain ⟨a, -, -, rfl⟩ := mem_visitFlipKeys.mp hS
    have := V.visitKey_ge r (V.visitAt r a); omega
  unfold visitKeyPerm
  by_cases h1 : κ = V.kQ
  · subst h1
    rw [Equiv.swap_apply_left, atVisit 0 hn, if_neg]
    · exact B.kQinv.symm
    · rintro ⟨j, -, he⟩
      have := V.visitKey_ge r (V.visitAt r (j + 1)); rw [tokKey_succ] at he; omega
  · by_cases h2 : κ = V.visitKey r (V.visitAt r 0)
    · subst h2
      rw [Equiv.swap_apply_right, if_neg (notS _ hkQ), if_neg]
      · rw [lookup_eq_none_iff.mpr, lookup_eq_none_iff.mpr]
        · intro v hv
          have := B.invKey _ (List.mem_map_of_mem (f := Prod.fst) hv)
          simp only at this; omega
        · intro v hv
          rcases (c.invs_iff ops _).mp hv with ⟨-, h⟩ | ⟨a, -, he⟩
          · exact h rfl
          · simp only [Prod.mk.injEq] at he
            have := V.visitKey_ge r (V.visitAt r a); omega
      · rintro ⟨j, hj, he⟩
        rw [tokKey_succ] at he
        have := c.vkey_inj hn ((VisitCtx.mem_cupsAll G).mp hj) he
        omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      by_cases hv : ∃ a < V.nVisits r, κ = V.visitKey r (V.visitAt r a)
      · obtain ⟨a, ha, rfl⟩ := hv
        rw [atVisit a ha, if_pos ((visit_key_cases G h1 h2).mp ⟨a, ha, rfl⟩)]
      · rw [if_neg (fun h => hv ((visit_key_cases G h1 h2).mpr h))]
        have hS : κ ∉ visitFlipKeys r V := fun hS => by
          obtain ⟨a, ha, -, he⟩ := mem_visitFlipKeys.mp hS
          exact hv ⟨a, ha, he⟩
        rw [if_neg hS]
        refine lookup_congr hndr hndR fun v => ?_
        rw [c.invs_iff ops]
        constructor
        · rintro (⟨h, -⟩ | ⟨a, ha, he⟩)
          · exact h
          · simp only [Prod.mk.injEq] at he; exact absurd ⟨a, ha, he.1⟩ hv
        · exact fun h => .inl ⟨h, h1⟩

end Facts

section Slots

omit c in
theorem enterOf_side_cases (z : Visit) : (V.enterOf r z).side = some false ∨ (V.enterOf r z).side = some true := by
  cases z with
  | corner x => cases isRoot r x <;> simp [enterOf, enterItem]
  | fringe e j => simp [enterOf]

omit c in
theorem leaveOf_side (z : Visit) : (V.leaveOf r z).side = (V.enterOf r z).side.map (!·) := by
  cases z with
  | corner x => cases isRoot r x <;> simp [enterOf, enterItem, leaveOf, leaveItem]
  | fringe e j => simp [enterOf, leaveOf]

omit c in
theorem enterOf_node (z : Visit) : (V.enterOf r z).node = V.PQ := by cases z <;> rfl

omit c in
theorem leaveOf_node (z : Visit) : (V.leaveOf r z).node = V.PQ := by cases z <;> rfl

variable {cf : ℕ → ℕ} (G : V.VisitGeom r cf)
include G

omit [Fintype Dt] [DecidableEq Dt] c in
theorem blockStart_all {a : ℕ} (ha : a < V.nVisits r) : blockStart (V.cupsBefore r cf r.faces.length) a = a := by
  have h1 := blockStart_le (V.cupsBefore r cf r.faces.length) a
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · omega
  · have h2 := le_blockStart (D := V.cupsBefore r cf r.faces.length) (b := a) (j := a - 1)
      ((VisitCtx.mem_cupsAll G).mpr (by omega)) (by omega)
    omega

/-- **An item of a new reading, with all the cups placed**: it is read, and its passage-direct form is its block
token with the keys transposed. -/
theorem tok_item {g : ℕ} (hg : g < r.faces.length) {x : RItem} (hx : x ∈ V.faceN r g) :
    V.shown r (V.cupsBefore r cf r.faces.length) x = true ∧
      flipItem (visitFlipKeys r V) x = { V.tokOf r (V.cupsBefore r cf r.faces.length) x with
        key := visitKeyPerm r V (V.tokOf r (V.cupsBefore r cf r.faces.length) x).key } := by
  set D := V.cupsBefore r cf r.faces.length with hD
  have hn := c.nVisits_pos
  have hkQ := c.kQ_lt_b
  have hk0 := V.visitKey_ge r (V.visitAt r 0)
  cases hs : V.sideIdx r x with
  | none =>
    have hkb : x.key < V.b := by
      rcases G.newClass g hg x hx with ⟨-, hk, -⟩ | h0 | hl | ⟨i, hi, -, h | h⟩
      · exact hk
      · rw [sideIdx_enter G.vok hn h0] at hs; cases hs
      · rw [sideIdx_leave G.vok (by omega) hl] at hs; cases hs
      · rw [sideIdx_leave G.vok (by omega) h] at hs; cases hs
      · rw [sideIdx_enter G.vok hi h] at hs; cases hs
    have hS : x.key ∉ visitFlipKeys r V := fun hS => by
      obtain ⟨a, -, -, he⟩ := mem_visitFlipKeys.mp hS
      have := V.visitKey_ge r (V.visitAt r a); omega
    refine ⟨by unfold shown; rw [hs], ?_⟩
    unfold tokOf; rw [hs]
    unfold flipItem visitKeyPerm; rw [if_neg hS]
    simp only
    rw [Equiv.swap_apply_of_ne_of_ne (c.key_ne_kQ_new hg hx) (by omega)]
  | some p =>
    obtain ⟨a, lv⟩ := p
    obtain ⟨ha, hks⟩ := sideIdx_some hs
    have hkey : x.key = V.visitKey r (V.visitAt r a) := by
      have := congrArg Prod.fst hks
      cases lv <;> simpa [RItem.ks, V.enterOf_key, V.leaveOf_key] using this
    have hnode : x.node = V.PQ :=
      new_of_key_ge c.visitSpot c.si (reading_mem_visitBase_items hg hx) (by rw [hkey]; exact V.visitKey_ge r _)
    have hside : x.side = if lv then (V.leaveIt r a).side else (V.enterIt r a).side := by
      have := congrArg Prod.snd hks
      cases lv <;> simpa [RItem.ks] using this
    have hSiff : x.key ∈ visitFlipKeys r V ↔ visitInv r V a = true := by
      rw [mem_visitFlipKeys, hkey]
      constructor
      · rintro ⟨a', ha', hv, he⟩
        rw [c.vkey_inj ha ha' he]; exact hv
      · exact fun hv => ⟨a, ha, hv, rfl⟩
    have hperm : visitKeyPerm r V (V.tokKey r a) = V.visitKey r (V.visitAt r a) := by
      unfold visitKeyPerm tokKey
      by_cases h0 : a = 0
      · subst h0; rw [if_pos rfl, Equiv.swap_apply_left]
      · rw [if_neg h0]
        refine Equiv.swap_apply_of_ne_of_ne (by have := V.visitKey_ge r (V.visitAt r a); omega) fun he => ?_
        exact h0 (c.vkey_inj ha hn he)
    have hflip : flipItem (visitFlipKeys r V) x = ⟨V.visitKey r (V.visitAt r a), some lv, V.PQ⟩ := by
      unfold flipItem
      have hsc := enterOf_side_cases (r := r) (V := V) (V.visitAt r a)
      have hl := leaveOf_side (r := r) (V := V) (V.visitAt r a)
      by_cases hS : x.key ∈ visitFlipKeys r V
      · rw [if_pos hS]
        have hv := hSiff.mp hS
        simp only [visitInv, enterIt, beq_iff_eq] at hv
        cases lv <;> simp [hside, hv, hl, hkey, hnode, leaveIt, enterIt]
      · rw [if_neg hS]
        have hv : ¬ (V.enterIt r a).side = some true := fun h => hS (hSiff.mpr (by simp [visitInv, h]))
        have hf : (V.enterOf r (V.visitAt r a)).side = some false := hsc.resolve_right hv
        obtain ⟨k, sd, nd⟩ := x
        simp only at hkey hnode hside
        subst hkey hnode hside
        cases lv <;> simp [hl, hf, leaveIt, enterIt]
    refine ⟨?_, ?_⟩
    · unfold shown; rw [hs]
      cases lv
      · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        rcases Nat.eq_zero_or_pos a with h0 | hpos
        · exact .inl h0
        · exact .inr ((VisitCtx.mem_cupsAll G).mpr (by omega))
      · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        by_cases hl : a + 1 = V.nVisits r
        · exact .inl hl
        · exact .inr ((VisitCtx.mem_cupsAll G).mpr (by omega))
    · rw [hflip]
      unfold tokOf; rw [hs]
      cases lv
      · simp only [hperm]
      · have hb : blockStart D a = a := blockStart_all G ha
        simp only [hb, hperm]

end Slots

section Rows

variable {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K' Kt' letters' bank Gen) {cf : ℕ → ℕ} (G : V.VisitGeom r cf)

omit [Fintype Dt] [DecidableEq Dt] c in
theorem rec_reading {g : ℕ} (hg : g < r.faces.length) :
    Record.faceReading ((V.visitRecord r ops).faces.getD g ([], [], 0)) = V.faceN r g := by
  have hg' : g < (V.visitRecord r ops).faces.length := by rw [visitRecord_faces_length]; exact hg
  rw [List.getD_eq_getElem _ _ hg']
  unfold Record.faceReading
  rw [visitRecord_face_shape ops hg']
  rfl

omit [Fintype Dt] [DecidableEq Dt] c in
theorem unflip_reading (R : Record) (S : List ℕ) (Q g : ℕ) :
    Record.faceReading ((R.unflipAll S Q).faces.getD g ([], [], 0)) =
      (Record.faceReading (R.faces.getD g ([], [], 0))).map (flipItem S) := by
  unfold Record.unflipAll
  simp only
  by_cases hg : g < R.faces.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getD_eq_getElem _ _ hg, List.getElem_map]
    unfold Record.faceReading
    simp [List.map_reverse, List.map_flatten]
  · rw [List.getD_eq_default _ _ (by simpa using hg), List.getD_eq_default _ _ (by omega)]
    rfl

include G

theorem runs_slots {P : PlusData} (Cat : PlusCatalogue P) (f : ℕ) :
    Record.readingSlots Cat ((V.visitRecord r ops).unflipAll (visitFlipKeys r V) V.PQ) f =
      (Record.itemSlots Cat (V.visitRecord r ops)
        (V.trackRd r (V.cupsBefore r cf r.faces.length) r.faces.length f)).map
          fun x => (visitKeyPerm r V x.1, x.2.1, x.2.2) := by
  rw [readingSlots_eq_itemSlots, unflip_reading]
  have hprog : ((V.visitRecord r ops).unflipAll (visitFlipKeys r V) V.PQ).program = (V.visitRecord r ops).program :=
    (unflipTrees_facts V.PQ (visitFlipKeys r V) (V.visitRecord r ops)).1
  by_cases hf : f < r.faces.length
  · rw [rec_reading ops hf]
    unfold trackRd tokRead
    rw [if_pos hf, List.filter_eq_self.mpr (fun x hx => (c.tok_item G hf hx).1)]
    unfold Record.itemSlots
    rw [List.flatMap_map, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun x hx => ?_
    rw [(c.tok_item G hf hx).2]
    unfold Record.itemLen
    rw [hprog]
    simp [RItem.sideCode]
  · have h1 : (V.visitRecord r ops).faces.getD f ([], [], 0) = ([], [], 0) :=
      List.getD_eq_default _ _ (by rw [visitRecord_faces_length]; omega)
    rw [h1]
    unfold trackRd
    rw [if_neg hf]
    have : faceO r f = [] := by
      unfold faceO faceAt; rw [List.getD_eq_default _ _ (by omega)]; rfl
    rw [this]; rfl

theorem tok_node {g : ℕ} (hg : g < r.faces.length) {x : RItem} (hx : x ∈ V.faceN r g) :
    (V.tokOf r (V.cupsBefore r cf r.faces.length) x).node = x.node := by
  have h := congrArg RItem.node (c.tok_item G hg hx).2
  have hf : (flipItem (visitFlipKeys r V) x).node = x.node := by unfold flipItem; split <;> rfl
  rw [hf] at h; exact h.symm

theorem runs_nodes (s : Record)
    (hrd : ∀ g < r.faces.length, Record.faceReading (s.faces.getD g ([], [], 0)) =
      V.trackRd r (V.cupsBefore r cf r.faces.length) r.faces.length g)
    (hlen : s.faces.length = r.faces.length)
    (hcr : ∀ x, x ∈ Record.crossingItems s ↔ x ∈ Record.crossingItems r ∨
      ∃ j ∈ V.cupsBefore r cf r.faces.length, x = (V.tokKey r (j + 1), V.PQ))
    (hrs : Record.readoutItems s = Record.readoutItems r) (q : ℕ) :
    q ∈ Record.itemNodes (V.visitRecord r ops) ↔ q ∈ Record.itemNodes s := by
  have hn := c.nVisits_pos
  have hRl := visitRecord_faces_length (r := r) (V := V) ops
  unfold Record.itemNodes
  simp only [List.mem_append, List.mem_map]
  rw [reads_eq ops, hrs]
  refine or_congr (or_congr ?_ ?_) Iff.rfl
  · constructor
    · rintro ⟨it, hit, rfl⟩
      obtain ⟨g, hg, hit⟩ := mem_allItems_iff.mp hit
      rw [hRl] at hg
      rw [rec_reading ops hg] at hit
      refine ⟨V.tokOf r (V.cupsBefore r cf r.faces.length) it, mem_allItems_iff.mpr ⟨g, by omega, ?_⟩,
        c.tok_node G hg hit⟩
      rw [hrd g hg]
      unfold trackRd tokRead
      rw [if_pos hg]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hit, (c.tok_item G hg hit).1⟩)
    · rintro ⟨it, hit, rfl⟩
      obtain ⟨g, hg, hit⟩ := mem_allItems_iff.mp hit
      rw [hlen] at hg
      rw [hrd g hg] at hit
      unfold trackRd tokRead at hit
      rw [if_pos hg] at hit
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
      have hx := (List.mem_filter.mp hx).1
      refine ⟨x, mem_allItems_iff.mpr ⟨g, by omega, by rw [rec_reading ops hg]; exact hx⟩, ?_⟩
      exact (c.tok_node G hg hx).symm
  · constructor
    · rintro ⟨⟨κ, p⟩, hx, rfl⟩
      rcases (c.cross_iff ops _).mp hx with ⟨h, -⟩ | ⟨a, -, he⟩
      · exact ⟨(κ, p), (hcr _).mpr (.inl h), rfl⟩
      · simp only [Prod.mk.injEq] at he
        exact ⟨(V.kQ, V.PQ), (hcr _).mpr (.inl c.kQ_crossKN), he.2.symm⟩
    · rintro ⟨⟨κ, p⟩, hx, rfl⟩
      rcases (hcr _).mp hx with h | ⟨j, -, he⟩
      · by_cases hk : κ = V.kQ
        · subst hk
          rw [c.kQ_cross_node h]
          exact ⟨(V.visitKey r (V.visitAt r 0), V.PQ), (c.cross_iff ops _).mpr (.inr ⟨0, hn, rfl⟩), rfl⟩
        · exact ⟨(κ, p), (c.cross_iff ops _).mpr (.inl ⟨h, hk⟩), rfl⟩
      · simp only [Prod.mk.injEq] at he
        exact ⟨(V.visitKey r (V.visitAt r 0), V.PQ), (c.cross_iff ops _).mpr (.inr ⟨0, hn, rfl⟩), he.2.symm⟩

end Rows

end VisitCtx

end SymPlGH.Paper.Section14Record
