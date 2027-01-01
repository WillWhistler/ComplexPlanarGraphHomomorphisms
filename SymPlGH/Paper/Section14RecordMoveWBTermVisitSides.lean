module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitContentNames
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpot

/-!
# The unshaded bigon on records: the sides of the visits by names (Theorem 14.10, `The diagram`)

Each visit of the record has the sides that the plan of the state gives it (`sidesOf`); after the visit its entering
side reads the first and its leaving side the second (`VisitCtx.enter_legs`, `VisitCtx.leave_legs`). The tagged
visits of the state are those of the record (`VisitCtx.hostTagged_eq`). The single items of the new reading of a face
read the legs of their names back, renamed by `visitRen` (`VisitCtx.single_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The sides of a visit of the record**, as the plan of the state gives them. -/
def sidesOf (r : Record) (e : Dt ≃ Fin r.graph.count) (pl : VisitPlan Dt) : Visit → List ℕ × List ℕ
  | .corner x => if h : x < r.graph.count then (pl.csd (e.symm ⟨x, h⟩)).getD ([], []) else ([], [])
  | .fringe f j => if h : f < r.graph.count then (pl.fsd (e.symm ⟨f, h⟩)).getD j ([], []) else ([], [])

theorem sidesOf_corner (r : Record) (e : Dt ≃ Fin r.graph.count) (pl : VisitPlan Dt) {x : Dt}
    {xy : List ℕ × List ℕ} (h : pl.csd x = some xy) : sidesOf r e pl (.corner (e x).val) = xy := by
  simp [sidesOf, h]

theorem sidesOf_fringe (r : Record) (e : Dt ≃ Fin r.graph.count) (pl : VisitPlan Dt) (y : Dt) {j : ℕ}
    (hj : j < (pl.fsd y).length) : sidesOf r e pl (.fringe (e y).val j) = (pl.fsd y)[j] := by
  simp [sidesOf, List.getElem?_eq_getElem hj]

/-- The visits of the state in host order, each with its edge. -/
def tagList (t : OState Dt) (r : Record) (e : Dt ≃ Fin r.graph.count) (pl : VisitPlan Dt) : List (Dt × Visit) :=
  pl.L.flatMap fun y => (stateGroup t r e pl.csd y).map fun z => (y, z)

/-- **Renaming the legs `A` to `B`** maps `A` to `B`, when the legs `A ++ A'` are distinct. -/
theorem renameLegs_map_left {A A' B B' : List ℕ} (hnd : (A ++ A').Nodup) (hl : A.length = B.length) :
    A.map (renameLegs (A ++ A') (B ++ B')) = B := by
  apply List.ext_getElem (by simp [hl])
  intro i h₁ h₂
  simp only [List.getElem_map, renameLegs]
  have hi : i < A.length := by simpa using h₁
  have hm : A[i] ∈ A ++ A' := List.mem_append_left _ (List.getElem_mem hi)
  rw [if_pos hm]
  have hidx : (A ++ A').idxOf A[i] = i := by
    have : (A ++ A')[i]'(by simp; omega) = A[i] := List.getElem_append_left hi
    rw [← this, hnd.idxOf_getElem]
  rw [hidx, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]

theorem renameLegs_map_right {A A' B B' : List ℕ} (hnd : (A ++ A').Nodup) (hl : A.length = B.length)
    (hl' : A'.length = B'.length) : A'.map (renameLegs (A ++ A') (B ++ B')) = B' := by
  apply List.ext_getElem (by simp [hl'])
  intro i h₁ h₂
  simp only [List.getElem_map, renameLegs]
  have hi : i < A'.length := by simpa using h₁
  have hm : A'[i] ∈ A ++ A' := List.mem_append_right _ (List.getElem_mem hi)
  rw [if_pos hm]
  have hidx : (A ++ A').idxOf A'[i] = A.length + i := by
    have : (A ++ A')[A.length + i]'(by simp; omega) = A'[i] := by
      rw [List.getElem_append_right (by omega)]; simp
    rw [← this, hnd.idxOf_getElem]
  rw [hidx, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
  simp [hl]

theorem renameLegs_not_mem {A B : List ℕ} {n : ℕ} (h : n ∉ A) : renameLegs A B n = n := by
  simp [renameLegs, h]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

theorem visitTagged_tagList : V.visitTagged r = (tagList t r e pl).map fun p => ((e p.1).val, p.2) := by
  rw [c.visitTagged_eq, tagList, List.map_flatMap]
  refine List.flatMap_congr fun y _ => ?_
  rw [List.map_map]; rfl

theorem fsd_length {y : Dt} (hy : y ∈ pl.L) : (pl.fsd y).length = (t.fringes y).length := c.vf.fsd_len y hy

/-- **The tagged visits of the state** are those of the record, with their sides. -/
theorem hostTagged_eq : hostTagged t.S pl.L pl.fsd pl.csd = (tagList t r e pl).map fun p => (p.1, sidesOf r e pl p.2) := by
  unfold hostTagged tagList
  rw [List.map_flatMap]
  refine List.flatMap_congr fun y hy => ?_
  rw [List.map_map]
  unfold stateGroup
  rw [List.map_append, List.map_append]
  congr 1
  · rw [List.map_map]
    apply List.ext_getElem (by simp [c.fsd_length hy])
    intro j h₁ h₂
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [sidesOf_fringe r e pl y (by simpa using h₁)]
  · cases h : pl.csd (t.S.right y) with
    | none => simp
    | some xy => simp [sidesOf_corner r e pl h]

/-- A visit of the record is of a hanging tree of an edge of `F₁` or of a visited corner. -/
theorem visit_cases {p : ℕ × Visit} (hp : p ∈ V.visitTagged r) :
    (∃ y ∈ pl.L, ∃ j < (t.fringes y).length, p.2 = .fringe (e y).val j) ∨
      (∃ x, (pl.csd x).isSome = true ∧ p.2 = .corner (e x).val) := by
  rw [c.visitTagged_eq] at hp
  obtain ⟨y, hy, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
  unfold stateGroup at hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    exact .inl ⟨y, hy, j, List.mem_range.mp hj, rfl⟩
  · split at hz
    · next hc =>
      rw [List.mem_singleton] at hz
      exact .inr ⟨_, hc, hz⟩
    · simp at hz

/-- **The entering side of a visit reads its first side.** -/
theorem enter_legs {p : ℕ × Visit} (hp : p ∈ V.visitTagged r) :
    (V.enterOf r p.2).legs r.program (visitNm r e nm pl V) = (sidesOf r e pl p.2).1 := by
  have hW := c.hW
  rcases c.visit_cases hp with ⟨y, hy, j, hj, he⟩ | ⟨x, hx, he⟩
  · rw [he]
    have hj' : j < (pl.fsd y).length := by rw [c.fsd_length hy]; exact hj
    rw [sidesOf_fringe r e pl y hj']
    have hl := (fsd_len' c.vf hy (List.getElem_mem hj')).1
    have := (visitNm_fringe (r := r) (e := e) nm pl V y hj').1
    simp only [WBVisitKeys.enterOf, RItem.legs, RItem.sideCode]
    rw [hW, ← hl]; exact this
  · rw [he]
    obtain ⟨xy, hxy⟩ := Option.isSome_iff_exists.mp hx
    rw [sidesOf_corner r e pl hxy]
    have hl := (csd_len c.vf hxy).1
    simp only [WBVisitKeys.enterOf, WBVisitKeys.enterItem, RItem.legs, RItem.sideCode]
    cases hr : WBVisitKeys.isRoot r (e x).val
    · have := (visitNm_leaf (r := r) (e := e) nm pl V hxy hr).2
      simp only [Bool.not_false]
      rw [hW, ← hl]; exact this
    · have := (visitNm_root (r := r) (e := e) nm pl V hxy hr).1
      simp only [Bool.not_true]
      rw [hW, ← hl]; exact this

/-- **The leaving side of a visit reads its second side.** -/
theorem leave_legs {p : ℕ × Visit} (hp : p ∈ V.visitTagged r) :
    (V.leaveOf r p.2).legs r.program (visitNm r e nm pl V) = (sidesOf r e pl p.2).2 := by
  have hW := c.hW
  rcases c.visit_cases hp with ⟨y, hy, j, hj, he⟩ | ⟨x, hx, he⟩
  · rw [he]
    have hj' : j < (pl.fsd y).length := by rw [c.fsd_length hy]; exact hj
    rw [sidesOf_fringe r e pl y hj']
    have hl := (fsd_len' c.vf hy (List.getElem_mem hj')).2
    have := (visitNm_fringe (r := r) (e := e) nm pl V y hj').2
    simp only [WBVisitKeys.leaveOf, RItem.legs, RItem.sideCode]
    rw [hW, ← hl]; exact this
  · rw [he]
    obtain ⟨xy, hxy⟩ := Option.isSome_iff_exists.mp hx
    rw [sidesOf_corner r e pl hxy]
    have hl := (csd_len c.vf hxy).2
    simp only [WBVisitKeys.leaveOf, WBVisitKeys.leaveItem, RItem.legs, RItem.sideCode]
    cases hr : WBVisitKeys.isRoot r (e x).val
    · have := (visitNm_leaf (r := r) (e := e) nm pl V hxy hr).1
      rw [hW, ← hl]; exact this
    · have := (visitNm_root (r := r) (e := e) nm pl V hxy hr).2
      rw [hW, ← hl]; exact this

/-- The items of the hanging trees do not have the key `κQ`. -/
theorem stretch_key_ne {k : ℕ} {g : Bool × RTree} (hg : g ∈ (r.stretches.lookup k).getD []) {it : RItem}
    (hit : it ∈ g.2.ritems) : it.key ≠ V.kQ := by
  intro hk
  obtain ⟨w, hw, rest, -, hw2⟩ := c.treeQ
  have hkw : V.kQ ∈ w.2.keys := by
    rcases hw2 with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.keys, RForest.keys]
  have hB : g.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
    cases hl : r.stretches.lookup k with
    | none => rw [hl] at hg; simp at hg
    | some l =>
      rw [hl, Option.getD_some] at hg
      obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.mp hl
      exact List.mem_flatMap.mpr ⟨(k, l), (by rw [he]; exact List.mem_append_right _ List.mem_cons_self),
        List.mem_map_of_mem hg⟩
  have hnd := c.si.keysNodup
  unfold Record.rtrees at hnd
  rw [List.flatMap_append] at hnd
  have hd := List.disjoint_of_nodup_append hnd
  exact hd (List.mem_flatMap.mpr ⟨w.2, List.mem_map_of_mem hw, hkw⟩)
    (List.mem_flatMap.mpr ⟨g.2, hB, hk ▸ RTree.visit_key_mem g.2 hit⟩)

/-- **Every item of an entry after the visit** is an old item without the key `κQ`, or a side of a visit. -/
theorem newEntry_vis {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {w : Dt} (hw : w ∈ dartsOf e f.1) :
    ∀ it ∈ faceNew t r e V f w, (it ∈ r.rtrees.flatMap RTree.ritems ∧ it.key ≠ V.kQ) ∨
      ∃ p ∈ V.visitTagged r, it = V.enterOf r p.2 ∨ it = V.leaveOf r p.2 := by
  intro it hit
  unfold faceNew at hit
  rw [c.visit_entry_split] at hit
  simp only [List.mem_append] at hit
  rcases hit with ((hit | hit) | hit) | hit
  · by_cases hy : t.S.right w ∈ pl.L
    · rw [stretchItemsAfter_eq_blocks r V (c.host_mem hy)] at hit
      have key : ∀ (gs : List (Bool × RTree)) (k₀ : ℕ), (∀ j, k₀ ≤ j → j < k₀ + gs.length →
          j < (t.fringes (t.S.right w)).length) → (∀ g ∈ gs, g ∈ (r.stretches.lookup (e (t.S.right w)).val).getD []) →
          ∀ it ∈ fringeBlocks (V.fringeKey r (e (t.S.right w)).val) V.PQ k₀ gs,
            (it ∈ r.rtrees.flatMap RTree.ritems ∧ it.key ≠ V.kQ) ∨
              ∃ p ∈ V.visitTagged r, it = V.enterOf r p.2 ∨ it = V.leaveOf r p.2 := by
        intro gs
        induction gs with
        | nil => intro _ _ _ it hit; simp [fringeBlocks] at hit
        | cons g gs ih =>
          intro k₀ hj hgs it hit
          simp only [fringeBlocks, fringeBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
          have hjk : k₀ < (t.fringes (t.S.right w)).length := hj k₀ le_rfl (by simp)
          have hmem := c.mem_VT_fringe hy hjk
          rcases hit with (rfl | hit | rfl) | hit
          · exact .inr ⟨_, hmem, .inl rfl⟩
          · have hg := hgs g List.mem_cons_self
            exact .inl ⟨List.mem_flatMap.mpr ⟨g.2, stretch_mem_rtrees hg, hit⟩, c.stretch_key_ne hg hit⟩
          · exact .inr ⟨_, hmem, .inr rfl⟩
          · exact ih (k₀ + 1) (fun j h₁ h₂ => hj j (by omega) (by simp; omega))
              (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) it hit
      exact key _ 0 (fun j _ h₂ => by
        have := c.stretch_len (t.S.right w); unfold WBVisitKeys.stretch at this; omega) (fun g hg => hg) it hit
    · have hh : (e (t.S.right w)).val ∉ V.host r := fun h => hy ((c.host_iff _).mp h)
      unfold WBVisitKeys.stretchItemsAfter at hit
      rw [if_neg hh] at hit
      obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
      exact .inl ⟨List.mem_flatMap.mpr ⟨g.2, stretch_mem_rtrees hg, hitg⟩, c.stretch_key_ne hg hitg⟩
  · split at hit
    · next hcs =>
      simp only [List.mem_singleton] at hit
      subst hit
      exact .inr ⟨_, c.mem_VT_corner hcs, .inl rfl⟩
    · simp at hit
  · obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hit
    refine .inl ⟨(c.faceOld_spec hf hold hcyc hw).2.2 it (List.mem_of_mem_drop h₁), ?_⟩
    simpa using h₂
  · split at hit
    · next hcs =>
      simp only [List.mem_singleton] at hit
      subst hit
      exact .inr ⟨_, c.mem_VT_corner hcs, .inr rfl⟩
    · simp at hit

theorem stack_nodup : (stackFirst pl.ps ++ stackSecond pl.ps).Nodup := by
  have hnd := c.visit_items_legs_nodup
  unfold readingLegs at hnd
  have h₁ := c.kQ_near_mem
  have h₂ := c.kQ_far_mem
  rw [← c.kQ_near_legs, ← c.kQ_far_legs]
  refine List.nodup_append.mpr ⟨(List.nodup_flatMap.mp hnd).1 _ h₁, (List.nodup_flatMap.mp hnd).1 _ h₂,
    fun a ha b hb hab => ?_⟩
  subst hab
  have := eq_of_nodup_flatMap hnd h₁ h₂ ha hb
  simp at this

/-- The first visit of the record is the first tagged visit of the state, with its sides. -/
theorem firstSide_eq {p₀ : ℕ × Visit} (h : (V.visitTagged r).head? = some p₀) :
    firstSide (hostTagged t.S pl.L pl.fsd pl.csd) = (sidesOf r e pl p₀.2).1 := by
  rw [c.visitTagged_tagList, List.head?_map] at h
  unfold firstSide
  rw [c.hostTagged_eq, List.head?_map]
  cases hh : (tagList t r e pl).head? with
  | none => rw [hh] at h; cases h
  | some q => rw [hh] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl

theorem lastSide_eq {p₁ : ℕ × Visit} (h : (V.visitTagged r).getLast? = some p₁) :
    lastSide (hostTagged t.S pl.L pl.fsd pl.csd) = (sidesOf r e pl p₁.2).2 := by
  rw [c.visitTagged_tagList, List.getLast?_map] at h
  unfold lastSide
  rw [c.hostTagged_eq, List.getLast?_map]
  cases hh : (tagList t r e pl).getLast? with
  | none => rw [hh] at h; cases h
  | some q => rw [hh] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl

theorem old_legs_nm {it : RItem} (hit : it ∈ r.rtrees.flatMap RTree.ritems) :
    it.legs r.program (visitNm r e nm pl V) = it.legs r.program nm := by
  unfold RItem.legs names
  rw [visitNm_old nm pl V (c.item_key_lt hit)]

/-- **The single items of the new reading of a face read the legs of their names back**, renamed by `visitRen`. -/
theorem single_legs {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ∀ a ∈ Record.faceReading (V.faceAfter r f), WBVisitKeys.inCups (V.faceCups r f) a = false →
      a.legs r.program (visitNm r e nm pl V) =
        ((V.unrename r a).legs r.program nm).map (visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd)) := by
  obtain ⟨hold, hcyc, -⟩ := c.visit_face_facts hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp c.si.facesNodup.1).1 f hf
  intro a ha hnc
  rw [faceReading_new_eq hlt hnd hlen hcyc V] at ha
  obtain ⟨E, hE, haE⟩ := List.mem_flatten.mp ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hE)
  have hcl := c.newEntry_class hf hold hcyc hw a haE
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, (V.visitTagged r).head? = some p₀ := by
    cases h : (V.visitTagged r).head? with
    | none => exact absurd (List.head?_eq_none_iff.mp h) c.visitTagged_ne
    | some p => exact ⟨p, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, (V.visitTagged r).getLast? = some p₁ := by
    cases h : (V.visitTagged r).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) c.visitTagged_ne
    | some p => exact ⟨p, rfl⟩
  have hf₀ : V.firstKs r = some (V.enterOf r p₀.2).ks := by
    unfold WBVisitKeys.firstKs; rw [c.visitList_eq, List.head?_map, hp₀]; rfl
  have hl₁ : V.lastKs r = some (V.leaveOf r p₁.2).ks := by
    unfold WBVisitKeys.lastKs; rw [c.visitList_eq, List.getLast?_map, hp₁]; rfl
  have hok₀ := c.visits_ok (List.mem_of_mem_head? hp₀)
  have hok₁ := c.visits_ok (List.mem_of_getLast? hp₁)
  have hends := c.vf.ends
  set tg := hostTagged t.S pl.L pl.fsd pl.csd with htg
  rcases c.newEntry_vis hf hold hcyc hw a haE with ⟨hold', hkq⟩ | ⟨p, hp, ha' | ha'⟩
  · -- an old item
    have hk := c.item_key_lt hold'
    have hnf : V.firstKs r ≠ some a.ks := fun h => by have := (c.first_not_cup (f := f) h).2; omega
    have hnl : V.lastKs r ≠ some a.ks := fun h => by have := (c.last_not_cup (f := f) h).2.1; omega
    rw [WBVisitKeys.unrename_eq, if_neg hnf, if_neg hnl, c.old_legs_nm hold']
    have hcls := c.item_class hold'
    rcases hcls with ⟨h, -⟩ | ⟨-, hout⟩
    · exact absurd h hkq
    · symm
      refine (List.map_congr_left fun n hn => ?_).trans (List.map_id _)
      exact renameLegs_not_mem (hout n hn)
  · -- an entering side: of the first visit
    subst ha'
    have hpok := c.visits_ok hp
    rcases hcl with hk | hc | hfk | hlk
    · have := V.visitKey_ge r p.2; rw [WBVisitKeys.enterOf_key] at hk; omega
    · rw [hc] at hnc; cases hnc
    · rw [hf₀] at hfk
      have hz := V.enterOf_inj r hok₀ hpok (Option.some.inj hfk)
      rw [WBVisitKeys.unrename_eq, if_pos (by rw [hf₀, hz]), c.kQ_near_legs, c.enter_legs hp, ← hz,
        ← c.firstSide_eq hp₀]
      exact (renameLegs_map_left c.stack_nodup (by rw [hends.2.2.1])).symm
    · rw [hl₁] at hlk
      exact absurd (Option.some.inj hlk).symm (V.enterOf_ne_leaveOf r hpok hok₁)
  · -- a leaving side: of the last visit
    subst ha'
    have hpok := c.visits_ok hp
    rcases hcl with hk | hc | hfk | hlk
    · have := V.visitKey_ge r p.2; rw [WBVisitKeys.leaveOf_key] at hk; omega
    · rw [hc] at hnc; cases hnc
    · rw [hf₀] at hfk
      exact absurd (Option.some.inj hfk) (V.enterOf_ne_leaveOf r hok₀ hpok)
    · rw [hl₁] at hlk
      have hz := V.leaveOf_inj r hok₁ hpok (Option.some.inj hlk)
      have hnf : V.firstKs r ≠ some (V.leaveOf r p.2).ks := fun h => by
        rw [hf₀] at h; exact V.enterOf_ne_leaveOf r hok₀ hpok (Option.some.inj h)
      rw [WBVisitKeys.unrename_eq, if_neg hnf, if_pos (by rw [hl₁, hz]), c.kQ_far_legs, c.leave_legs hp, ← hz,
        ← c.lastSide_eq hp₁]
      exact (renameLegs_map_right c.stack_nodup (by rw [hends.2.2.1]) (by rw [hends.2.2.2])).symm

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
