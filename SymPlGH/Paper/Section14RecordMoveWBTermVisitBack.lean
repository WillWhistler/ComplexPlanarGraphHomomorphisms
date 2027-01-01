module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitMove
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitPsi

/-!
# The unshaded bigon on records: an entry after the visit read back (Theorem 14.10, `The diagram`)

The first visit is that of the first hanging tree on the edge of `right d`, or of the corner `d` when that edge has
none (`VisitCtx.first_eq`); the last visit is that of the last hanging tree on the edge of `right q`, or the last
visit of an earlier edge followed only by edges without visits (`VisitCtx.last_cases`). Read back through
`visitBack`, the entry of a dart after the visit is its old entry with the two sides of `κQ` read where the first
and last visits are (`VisitCtx.back_entry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

theorem filterMap_eq_self_of {α : Type} (φ : α → Option α) : ∀ {l : List α}, (∀ x ∈ l, φ x = some x) →
    l.filterMap φ = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, h x List.mem_cons_self,
      filterMap_eq_self_of φ (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **The blocks of the hanging trees of an edge read back**: the entering side of the first block and the leaving
side of the last may be read, the other sides are not, the items of the trees are kept. -/
theorem blocks_filterMap (φ : RItem → Option RItem) (κ : ℕ → ℕ) (P : ℕ) (fe fl : ℕ → Bool) (a z : RItem) (n : ℕ)
    (henter : ∀ j, φ ⟨κ j, some false, P⟩ = if fe j = true then some a else none)
    (hleave : ∀ j, φ ⟨κ j, some true, P⟩ = if fl j = true then some z else none)
    (hfe : ∀ j, fe j = true → j = 0) (hfl : ∀ j, fl j = true → j + 1 = n) :
    ∀ (gs : List (Bool × RTree)) (k : ℕ), k + gs.length = n → (∀ g ∈ gs, ∀ it ∈ g.2.ritems, φ it = some it) →
      (fringeBlocks κ P k gs).filterMap φ =
        (if 0 < gs.length ∧ fe k = true then [a] else []) ++ gs.flatMap (fun g => g.2.ritems) ++
          (if 0 < gs.length ∧ fl (n - 1) = true then [z] else [])
  | [], _, _, _ => by simp [fringeBlocks]
  | g :: gs, k, hk, hit => by
    have ih := blocks_filterMap φ κ P fe fl a z n henter hleave hfe hfl gs (k + 1)
      (by simp at hk; omega) (fun g' hg' => hit g' (List.mem_cons_of_mem _ hg'))
    have hfe1 : fe (k + 1) = false := by
      cases h : fe (k + 1)
      · rfl
      · exact absurd (hfe _ h) (by omega)
    rw [fringeBlocks, fringeBlock, List.filterMap_append, ih, List.filterMap_cons, List.filterMap_append,
      filterMap_eq_self_of φ (hit g List.mem_cons_self), List.filterMap_cons, henter, hleave]
    simp only [hfe1, Bool.false_eq_true, and_false, ↓reduceIte, List.nil_append, List.filterMap_nil,
      List.flatMap_cons, List.length_cons]
    rcases gs with _ | ⟨g', gs'⟩
    · simp only [List.length_nil, List.length_cons] at hk
      have hkn : k = n - 1 := by omega
      subst hkn
      cases fe (n - 1) <;> cases fl (n - 1) <;> simp
    · have hflk : fl k = false := by
        cases h : fl k
        · rfl
        · have := hfl _ h; simp at hk; omega
      simp only [hflk]
      cases fe k <;> cases fl (n - 1) <;> simp

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The first visit**: of the first hanging tree on the edge of `right d`, or of the corner `d`. -/
def firstVisit (t : OState Dt) (r : Record) (e : Dt ≃ Fin r.graph.count) (d : Dt) : Visit :=
  if 0 < (t.fringes (t.S.right d)).length then .fringe (e (t.S.right d)).val 0 else .corner (e d).val

/-- The last visit of a list of groups is the last of a group followed only by empty groups. -/
theorem flatMap_getLast_cases {α β : Type} (g : α → List β) : ∀ (xs : List α) {z : β},
    (xs.flatMap g).getLast? = some z →
      ∃ pre a post, xs = pre ++ a :: post ∧ (∀ x ∈ post, g x = []) ∧ (g a).getLast? = some z
  | [], _, h => by simp at h
  | x :: xs, z, h => by
    rw [List.flatMap_cons, List.getLast?_append] at h
    cases hl : (xs.flatMap g).getLast? with
    | some z' =>
      rw [hl] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      obtain ⟨pre, a, post, rfl, hp, ha⟩ := flatMap_getLast_cases g xs hl
      exact ⟨x :: pre, a, post, rfl, hp, ha⟩
    | none =>
      rw [hl] at h
      simp only [Option.none_or] at h
      have hnil : xs.flatMap g = [] := List.getLast?_eq_none_iff.mp hl
      refine ⟨[], x, xs, rfl, fun y hy => ?_, h⟩
      exact List.flatMap_eq_nil_iff.mp hnil y hy

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

theorem L_cons : ∃ L', pl.L = t.S.right d :: L' := by
  have h0 := c.L_head
  cases hL : pl.L with
  | nil => exact absurd hL c.vf.hostCycle.ne_nil
  | cons y L' =>
    refine ⟨L', ?_⟩
    have : pl.L[0]'c.vf.hostCycle.length_pos = y := by simp [hL]
    rw [← this, h0]

theorem csd_q_none : pl.csd pl.q = none := by
  cases h : pl.csd pl.q with
  | none => rfl
  | some _ =>
    have := ((c.vf.csd_some pl.q).mp (by rw [h]; rfl)).2.1
    exact absurd rfl this

/-- **The first visit** is that of the first hanging tree on the edge of `right d`, or of the corner `d`. -/
theorem first_eq : V.firstKs r = some (V.enterOf r (firstVisit t r e d)).ks := by
  obtain ⟨L', hL⟩ := c.L_cons
  unfold WBVisitKeys.firstKs
  rw [c.visitList_eq, c.visitTagged_eq, hL, List.flatMap_cons, List.map_append, List.head?_append,
    List.map_map, List.head?_map, stateGroup_head?, t.C.pairInvolutive]
  unfold firstVisit
  by_cases hn : 0 < (t.fringes (t.S.right d)).length
  · simp [hn]
  · simp [hn, c.dvis]

omit c in
theorem firstVisit_ok : WBVisitKeys.visitOk r (firstVisit t r e d) := by
  unfold firstVisit
  split
  · exact (e (t.S.right d)).isLt
  · exact (e d).isLt

omit c in
theorem firstVisit_fringe {y : Dt} {j : ℕ} (h : firstVisit t r e d = .fringe (e y).val j) : j = 0 := by
  unfold firstVisit at h
  split at h
  · exact (Visit.fringe.inj h).2.symm
  · exact Visit.noConfusion h

theorem visitTagged_ne : V.visitTagged r ≠ [] := by
  intro h
  have := c.first_eq
  unfold WBVisitKeys.firstKs at this
  rw [c.visitList_eq, h] at this
  cases this

/-- **The last visit**: of the last hanging tree on the edge of `right q`, or the last visit of an earlier edge
followed only by edges without visits, up to `right q`. -/
theorem last_cases :
    (0 < (t.fringes (t.S.right pl.q)).length ∧ V.lastKs r = some (V.leaveOf r
      (.fringe (e (t.S.right pl.q)).val ((t.fringes (t.S.right pl.q)).length - 1))).ks) ∨
    ((t.fringes (t.S.right pl.q)).length = 0 ∧ ∃ (pre mid : List Dt) (ya : Dt) (zl : Visit),
      pl.L = pre ++ ya :: mid ++ [t.S.right pl.q] ∧ (∀ x ∈ mid, stateGroup t r e pl.csd x = []) ∧
      (stateGroup t r e pl.csd ya).getLast? = some zl ∧ V.lastKs r = some (V.leaveOf r zl).ks) := by
  obtain ⟨p, hp⟩ : ∃ p, (V.visitTagged r).getLast? = some p := by
    cases h : (V.visitTagged r).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) c.visitTagged_ne
    | some p => exact ⟨p, rfl⟩
  have hp' := hp
  rw [c.visitTagged_eq] at hp'
  obtain ⟨pre, a, post, hL, hpost, ha⟩ := flatMap_getLast_cases _ pl.L hp'
  rw [List.getLast?_map] at ha
  obtain ⟨zl, hzl, rfl⟩ : ∃ zl, (stateGroup t r e pl.csd a).getLast? = some zl ∧ ((e a).val, zl) = p := by
    cases h : (stateGroup t r e pl.csd a).getLast? with
    | none => rw [h] at ha; cases ha
    | some zl => rw [h] at ha; exact ⟨zl, rfl, Option.some.inj ha⟩
  have hlast : V.lastKs r = some (V.leaveOf r zl).ks := by
    unfold WBVisitKeys.lastKs
    rw [c.visitList_eq, List.getLast?_map, hp]; rfl
  have hgq : ∀ (hq : stateGroup t r e pl.csd (t.S.right pl.q) = []), (t.fringes (t.S.right pl.q)).length = 0 := by
    intro hq
    have := congrArg List.length hq
    unfold stateGroup at this
    simp only [List.length_append, List.length_map, List.length_range, List.length_nil] at this
    omega
  have hlastL := c.vf.last
  rcases List.eq_nil_or_concat post with hpn | ⟨mid, yb, hpc⟩
  · subst hpn
    have hay : a = t.S.right pl.q := by
      rw [hL, List.getLast?_append] at hlastL
      simpa using hlastL
    subst hay
    rw [stateGroup_getLast?, t.C.pairInvolutive, c.csd_q_none] at hzl
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hzl
    split at hzl
    · next hn =>
      left
      refine ⟨hn, ?_⟩
      rw [hlast, ← Option.some.inj hzl]
    · cases hzl
  · rw [List.concat_eq_append] at hpc
    subst hpc
    have hyb : yb = t.S.right pl.q := by
      rw [hL, show pre ++ a :: (mid ++ [yb]) = (pre ++ a :: mid) ++ [yb] by simp, List.getLast?_append] at hlastL
      simpa using hlastL
    subst hyb
    right
    refine ⟨hgq (List.map_eq_nil_iff.mp (hpost _ (by simp))), pre, mid, a, zl, by rw [hL]; simp,
      fun x hx => List.map_eq_nil_iff.mp (hpost x (by simp [hx])),
      hzl, hlast⟩

/-! ## Reading back the sides of the visits -/

variable {z0 zl : Visit} (h0 : V.firstKs r = some (V.enterOf r z0).ks) (hl : V.lastKs r = some (V.leaveOf r zl).ks)
  (ok0 : WBVisitKeys.visitOk r z0) (okl : WBVisitKeys.visitOk r zl)

omit c in
open Classical in
include h0 hl ok0 okl in
theorem back_enter {z : Visit} (hz : WBVisitKeys.visitOk r z) :
    V.visitBack r (V.enterOf r z) = if z0 = z then some ⟨V.kQ, some false, V.PQ⟩ else none := by
  unfold WBVisitKeys.visitBack
  have hk : ¬ (V.enterOf r z).key < V.b := by
    rw [WBVisitKeys.enterOf_key]; have := V.visitKey_ge r z; omega
  rw [if_neg hk, h0]
  by_cases hzz : z0 = z
  · subst hzz; simp
  · rw [if_neg (fun h => hzz (V.enterOf_inj r ok0 hz (Option.some.inj h))), if_neg hzz, hl,
      if_neg (fun h => V.enterOf_ne_leaveOf r hz okl (Option.some.inj h).symm)]

omit c in
open Classical in
include h0 hl ok0 okl in
theorem back_leave {z : Visit} (hz : WBVisitKeys.visitOk r z) :
    V.visitBack r (V.leaveOf r z) = if zl = z then some ⟨V.kQ, some true, V.PQ⟩ else none := by
  unfold WBVisitKeys.visitBack
  have hk : ¬ (V.leaveOf r z).key < V.b := by
    rw [WBVisitKeys.leaveOf_key]; have := V.visitKey_ge r z; omega
  rw [if_neg hk, h0, if_neg (fun h => V.enterOf_ne_leaveOf r ok0 hz (Option.some.inj h)), hl]
  by_cases hzz : zl = z
  · subst hzz; simp
  · rw [if_neg (fun h => hzz (V.leaveOf_inj r okl hz (Option.some.inj h))), if_neg hzz]

theorem back_old {it : RItem} (h : it ∈ r.rtrees.flatMap RTree.ritems) : V.visitBack r it = some it := by
  unfold WBVisitKeys.visitBack
  rw [if_pos (c.item_key_lt h)]

theorem host_iff (y : Dt) : (e y).val ∈ V.host r ↔ y ∈ pl.L := by
  rw [host_eq_map c.den_L c.den_R c.vf.hostCycle c.vf.last c.hq V c.hi]
  constructor
  · intro hm
    obtain ⟨y', hy', hye⟩ := List.mem_map.mp hm
    rw [← e.injective (Fin.ext hye)]; exact hy'
  · intro hy; exact List.mem_map_of_mem hy

open Classical in
include h0 hl ok0 okl in
/-- **An entry after the visit read back**: the near side of `κQ` where the first visit enters, the stretch of the
edge, the far side of `κQ` where the last visit leaves a hanging tree, the near side where the first visit is of
the corner, the old items without `κQ`, and the far side where the last visit is of the corner two steps back. -/
theorem back_entry {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1))
    (hz0 : ∀ (y : Dt) (j : ℕ), z0 = .fringe (e y).val j → j = 0)
    (hzl : ∀ y ∈ pl.L, ∀ j, zl = .fringe (e y).val j → j + 1 = (t.fringes y).length)
    {w : Dt} (hw : w ∈ dartsOf e f.1) :
    (faceNew t r e V f w).filterMap (V.visitBack r) =
      (if t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
          z0 = .fringe (e (t.S.right w)).val 0 then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) ++
        r.stretchItems (e (t.S.right w)).val ++
        (if t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
          zl = .fringe (e (t.S.right w)).val ((t.fringes (t.S.right w)).length - 1) then
            [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) ++
        (if (pl.csd w).isSome = true ∧ z0 = .corner (e w).val then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) ++
        ((faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length).filter (fun it => it.key != V.kQ) ++
        (if (pl.csd (t.S.left⁻¹ (t.S.left⁻¹ w))).isSome = true ∧
          zl = .corner (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val then [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) := by
  unfold faceNew
  rw [c.visit_entry_split]
  simp only [List.filterMap_append]
  have hK : ((((faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length).filter
      (fun it => it.key != V.kQ)).filterMap (V.visitBack r)) =
      ((faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length).filter (fun it => it.key != V.kQ) :=
    filterMap_eq_self_of _ fun it hit => c.back_old
      ((c.faceOld_spec hf hold hcyc hw).2.2 it (List.mem_of_mem_drop (List.mem_filter.mp hit).1))
  have hX : ((if (pl.csd w).isSome then [V.enterItem r (e w).val] else []).filterMap (V.visitBack r)) =
      (if (pl.csd w).isSome = true ∧ z0 = .corner (e w).val then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) := by
    by_cases hc : (pl.csd w).isSome = true
    · rw [if_pos hc]
      have := back_enter h0 hl ok0 okl (z := .corner (e w).val) (e w).isLt
      simp only [WBVisitKeys.enterOf] at this
      by_cases hzz : z0 = .corner (e w).val
      · rw [if_pos ⟨hc, hzz⟩, List.filterMap_cons_some (by rw [this, if_pos hzz])]; rfl
      · rw [if_neg (fun h => hzz h.2), List.filterMap_cons_none (by rw [this, if_neg hzz])]; rfl
    · rw [if_neg hc, if_neg (fun h => hc h.1)]; rfl
  have hY : ((if (pl.csd (t.S.left⁻¹ (t.S.left⁻¹ w))).isSome then
      [V.leaveItem r (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val] else []).filterMap (V.visitBack r)) =
      (if (pl.csd (t.S.left⁻¹ (t.S.left⁻¹ w))).isSome = true ∧
          zl = .corner (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val then [(⟨V.kQ, some true, V.PQ⟩ : RItem)] else []) := by
    by_cases hc : (pl.csd (t.S.left⁻¹ (t.S.left⁻¹ w))).isSome = true
    · rw [if_pos hc]
      have := back_leave h0 hl ok0 okl (z := .corner (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val)
        (e (t.S.left⁻¹ (t.S.left⁻¹ w))).isLt
      simp only [WBVisitKeys.leaveOf] at this
      by_cases hzz : zl = .corner (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val
      · rw [if_pos ⟨hc, hzz⟩, List.filterMap_cons_some (by rw [this, if_pos hzz])]; rfl
      · rw [if_neg (fun h => hzz h.2), List.filterMap_cons_none (by rw [this, if_neg hzz])]; rfl
    · rw [if_neg hc, if_neg (fun h => hc h.1)]; rfl
  rw [hK, hX, hY]
  -- the stretch
  congr 3
  set y := t.S.right w with hy
  by_cases hyL : y ∈ pl.L
  · rw [stretchItemsAfter_eq_blocks r V (c.host_mem hyL)]
    have hsl := c.stretch_len y
    rw [blocks_filterMap (V.visitBack r) (V.fringeKey r (e y).val) V.PQ
      (fun j => decide (z0 = .fringe (e y).val j)) (fun j => decide (zl = .fringe (e y).val j))
      ⟨V.kQ, some false, V.PQ⟩ ⟨V.kQ, some true, V.PQ⟩ (t.fringes y).length
      (fun j => by
        have := back_enter h0 hl ok0 okl (z := .fringe (e y).val j) (e y).isLt
        simp only [WBVisitKeys.enterOf] at this
        rw [this]; simp)
      (fun j => by
        have := back_leave h0 hl ok0 okl (z := .fringe (e y).val j) (e y).isLt
        simp only [WBVisitKeys.leaveOf] at this
        rw [this]; simp)
      (fun j h => hz0 y j (of_decide_eq_true h)) (fun j h => hzl y hyL j (of_decide_eq_true h))
      (WBVisitKeys.stretch r (e y).val) 0 (by rw [hsl]; omega)
      (fun g hg it hit => c.back_old (List.mem_flatMap.mpr ⟨g.2, stretch_mem_rtrees hg, hit⟩))]
    rw [hsl]
    have hSI : (WBVisitKeys.stretch r (e y).val).flatMap (fun g => g.2.ritems) = r.stretchItems (e y).val := rfl
    rw [hSI]
    simp only [hyL, true_and, decide_eq_true_eq]
  · have hh : (e y).val ∉ V.host r := fun h => hyL ((c.host_iff y).mp h)
    unfold WBVisitKeys.stretchItemsAfter
    rw [if_neg hh, filterMap_eq_self_of _ fun it hit => by
      obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
      exact c.back_old (List.mem_flatMap.mpr ⟨g.2, stretch_mem_rtrees hg, hitg⟩)]
    simp [hyL]

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
