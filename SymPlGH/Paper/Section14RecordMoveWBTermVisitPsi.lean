module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitClass

/-!
# The unshaded bigon on records: a face without its cups, named back (Theorem 14.10, `The diagram`)

The entering side of the first visit and the leaving side of the last are no cup sides (`VisitCtx.first_not_cup`,
`VisitCtx.last_not_cup`), and are named back as the two sides of `κQ`. On a list of items each of which is old, a cup
side, or one of these two, leaving out the cup sides and naming back reads every item through `visitBack`
(`filter_map_unrename`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The key and side of the entering side of the first visit. -/
def firstKs : Option (ℕ × Option Bool) := (V.visitList r).head?.map fun z => (V.enterOf r z).ks

/-- The key and side of the leaving side of the last visit. -/
def lastKs : Option (ℕ × Option Bool) := (V.visitList r).getLast?.map fun z => (V.leaveOf r z).ks

/-- **An item read back**: an old item as itself, the entering side of the first visit as the near side of `κQ`, the
leaving side of the last as its far side, a cup side as nothing. -/
def visitBack (it : RItem) : Option RItem :=
  if it.key < V.b then some it
  else if V.firstKs r = some it.ks then some ⟨V.kQ, some false, V.PQ⟩
  else if V.lastKs r = some it.ks then some ⟨V.kQ, some true, V.PQ⟩
  else none

theorem unrename_eq (it : RItem) : V.unrename r it =
    if V.firstKs r = some it.ks then ⟨V.kQ, some false, V.PQ⟩
    else if V.lastKs r = some it.ks then ⟨V.kQ, some true, V.PQ⟩ else it := by
  unfold unrename firstKs lastKs
  rfl

end WBVisitKeys

/-- **Leaving out the cup sides and naming back** reads every item through `visitBack`, when every item is old, a cup
side, or the entering side of the first visit or the leaving side of the last; the cup sides and these two have keys
above the base, and these two are no cup sides and differ. -/
theorem filter_map_unrename (r : Record) (V : WBVisitKeys) (C : List (RItem × RItem))
    (hC : ∀ it, WBVisitKeys.inCups C it = true → V.b ≤ it.key)
    (hF : ∀ it, V.firstKs r = some it.ks → WBVisitKeys.inCups C it = false ∧ V.b ≤ it.key)
    (hL : ∀ it, V.lastKs r = some it.ks → WBVisitKeys.inCups C it = false ∧ V.b ≤ it.key ∧
      V.firstKs r ≠ some it.ks) :
    ∀ E : List RItem, (∀ it ∈ E, it.key < V.b ∨ WBVisitKeys.inCups C it = true ∨ V.firstKs r = some it.ks ∨
        V.lastKs r = some it.ks) →
      (E.filter fun it => !WBVisitKeys.inCups C it).map (V.unrename r) = E.filterMap (V.visitBack r)
  | [], _ => rfl
  | it :: E, h => by
    have ih := filter_map_unrename r V C hC hF hL E fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons, List.filterMap_cons]
    rcases h it List.mem_cons_self with hk | hc | hf | hl
    · have hnc : WBVisitKeys.inCups C it = false := by
        cases h' : WBVisitKeys.inCups C it
        · rfl
        · exact absurd (hC it h') (by omega)
      have hnf : V.firstKs r ≠ some it.ks := fun e' => absurd (hF it e').2 (by omega)
      have hnl : V.lastKs r ≠ some it.ks := fun e' => absurd (hL it e').2.1 (by omega)
      simp only [hnc, Bool.not_false, ↓reduceIte, List.map_cons, WBVisitKeys.visitBack, hk, ih]
      rw [WBVisitKeys.unrename_eq, if_neg hnf, if_neg hnl]
    · have hk : ¬ it.key < V.b := by have := hC it hc; omega
      have hnf : V.firstKs r ≠ some it.ks := fun e' => by rw [(hF it e').1] at hc; cases hc
      have hnl : V.lastKs r ≠ some it.ks := fun e' => by rw [(hL it e').1] at hc; cases hc
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, WBVisitKeys.visitBack, hk, hnf, hnl, ih]
    · obtain ⟨hnc, hb⟩ := hF it hf
      have hk : ¬ it.key < V.b := by omega
      simp only [hnc, Bool.not_false, ↓reduceIte, List.map_cons, WBVisitKeys.visitBack, hk, hf, ih]
      rw [WBVisitKeys.unrename_eq, if_pos hf]
    · obtain ⟨hnc, hb, hnf⟩ := hL it hl
      have hk : ¬ it.key < V.b := by omega
      simp only [hnc, Bool.not_false, ↓reduceIte, List.map_cons, WBVisitKeys.visitBack, hk, hnf, hl, ih]
      rw [WBVisitKeys.unrename_eq, if_neg hnf, if_pos hl]

theorem idx_eq_of_nodup {α : Type} {l : List α} (h : l.Nodup) {i j : ℕ} {x : α} (hi : l[i]? = some x)
    (hj : l[j]? = some x) : i = j := by
  obtain ⟨hi', hx⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hy⟩ := List.getElem?_eq_some_iff.mp hj
  exact (h.getElem_inj_iff (hi := hi') (hj := hj')).mp (hx.trans hy.symm)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- A cup of a face is the leaving side of a visit and the entering side of the next. -/
theorem faceCup_shape {f : List ℕ × List (List RItem) × ℕ} {cp : RItem × RItem} (hcp : cp ∈ V.faceCups r f) :
    ∃ k a b, (V.visitTagged r)[k]? = some a ∧ (V.visitTagged r)[k + 1]? = some b ∧
      cp = (V.leaveOf r a.2, V.enterOf r b.2) := by
  unfold WBVisitKeys.faceCups at hcp
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcp
  obtain ⟨k, a, b, ha, hb, rfl⟩ := tagCups_mem_index r V _ (List.mem_filter.mp hp).1
  exact ⟨k, a, b, ha, hb, rfl⟩

theorem ok_of_index {k : ℕ} {a : ℕ × Visit} (h : (V.visitTagged r)[k]? = some a) :
    WBVisitKeys.visitOk r a.2 :=
  c.visits_ok (List.mem_of_getElem? h)

theorem cup_key_ge {f : List ℕ × List (List RItem) × ℕ} {it : RItem}
    (h : WBVisitKeys.inCups (V.faceCups r f) it = true) : V.b ≤ it.key := by
  obtain ⟨cp, hcp, hks⟩ := List.any_eq_true.mp h
  obtain ⟨k, a, b, -, -, rfl⟩ := c.faceCup_shape hcp
  simp only [Bool.or_eq_true, beq_iff_eq] at hks
  rcases hks with hks | hks
  · have := congrArg Prod.fst hks
    simp only [RItem.ks] at this
    rw [← this, WBVisitKeys.leaveOf_key]; exact V.visitKey_ge r _
  · have := congrArg Prod.fst hks
    simp only [RItem.ks] at this
    rw [← this, WBVisitKeys.enterOf_key]; exact V.visitKey_ge r _

theorem visitList_eq : V.visitList r = (V.visitTagged r).map Prod.snd := rfl

theorem first_not_cup {f : List ℕ × List (List RItem) × ℕ} {it : RItem} (h : V.firstKs r = some it.ks) :
    WBVisitKeys.inCups (V.faceCups r f) it = false ∧ V.b ≤ it.key := by
  unfold WBVisitKeys.firstKs at h
  rw [c.visitList_eq, List.head?_map] at h
  obtain ⟨a₀, ha₀, hks₀⟩ : ∃ a₀, (V.visitTagged r).head? = some a₀ ∧ (V.enterOf r a₀.2).ks = it.ks := by
    cases ha : (V.visitTagged r).head? with
    | none => rw [ha] at h; cases h
    | some a₀ => rw [ha] at h; exact ⟨a₀, rfl, Option.some.inj h⟩
  have h0 : (V.visitTagged r)[0]? = some a₀ := by rw [← List.head?_eq_getElem?]; exact ha₀
  have hok₀ := c.ok_of_index h0
  refine ⟨?_, ?_⟩
  · cases hin : WBVisitKeys.inCups (V.faceCups r f) it with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨cp, hcp, hks⟩ := List.any_eq_true.mp hin
      obtain ⟨k, a, b, ha, hb, rfl⟩ := c.faceCup_shape hcp
      simp only [Bool.or_eq_true, beq_iff_eq] at hks
      rcases hks with hks | hks
      · exact V.enterOf_ne_leaveOf r hok₀ (c.ok_of_index ha) (by rw [hks₀, hks])
      · have hz := V.enterOf_inj r (c.ok_of_index hb) hok₀ (by rw [hks, hks₀])
        have h1 : ((V.visitTagged r).map Prod.snd)[k + 1]? = some a₀.2 := by
          rw [List.getElem?_map, hb]; simp [hz]
        have h2 : ((V.visitTagged r).map Prod.snd)[0]? = some a₀.2 := by rw [List.getElem?_map, h0]; rfl
        have := idx_eq_of_nodup c.visits_nodup h1 h2
        omega
  · have := congrArg Prod.fst hks₀
    simp only [RItem.ks] at this
    rw [← this, WBVisitKeys.enterOf_key]; exact V.visitKey_ge r _

theorem last_not_cup {f : List ℕ × List (List RItem) × ℕ} {it : RItem} (h : V.lastKs r = some it.ks) :
    WBVisitKeys.inCups (V.faceCups r f) it = false ∧ V.b ≤ it.key ∧ V.firstKs r ≠ some it.ks := by
  unfold WBVisitKeys.lastKs at h
  rw [c.visitList_eq, List.getLast?_map] at h
  obtain ⟨al, hal, hksl⟩ : ∃ al, (V.visitTagged r).getLast? = some al ∧ (V.leaveOf r al.2).ks = it.ks := by
    cases ha : (V.visitTagged r).getLast? with
    | none => rw [ha] at h; cases h
    | some al => rw [ha] at h; exact ⟨al, rfl, Option.some.inj h⟩
  have hn : (V.visitTagged r) ≠ [] := by intro h'; rw [h'] at hal; cases hal
  have hl : (V.visitTagged r)[(V.visitTagged r).length - 1]? = some al := by
    rw [← List.getLast?_eq_getElem?]; exact hal
  have hokl := c.ok_of_index hl
  refine ⟨?_, ?_, ?_⟩
  · cases hin : WBVisitKeys.inCups (V.faceCups r f) it with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨cp, hcp, hks⟩ := List.any_eq_true.mp hin
      obtain ⟨k, a, b, ha, hb, rfl⟩ := c.faceCup_shape hcp
      simp only [Bool.or_eq_true, beq_iff_eq] at hks
      rcases hks with hks | hks
      · have hz := V.leaveOf_inj r (c.ok_of_index ha) hokl (by rw [hks, hksl])
        have h1 : ((V.visitTagged r).map Prod.snd)[k]? = some al.2 := by
          rw [List.getElem?_map, ha]; simp [hz]
        have h2 : ((V.visitTagged r).map Prod.snd)[(V.visitTagged r).length - 1]? = some al.2 := by
          rw [List.getElem?_map, hl]; rfl
        have := idx_eq_of_nodup c.visits_nodup h1 h2
        have hb' : k + 1 < (V.visitTagged r).length := by
          by_contra hh; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
        omega
      · exact V.enterOf_ne_leaveOf r (c.ok_of_index hb) hokl (by rw [hks, hksl])
  · have := congrArg Prod.fst hksl
    simp only [RItem.ks] at this
    rw [← this, WBVisitKeys.leaveOf_key]; exact V.visitKey_ge r _
  · intro hf
    unfold WBVisitKeys.firstKs at hf
    rw [c.visitList_eq, List.head?_map] at hf
    obtain ⟨a₀, ha₀, hks₀⟩ : ∃ a₀, (V.visitTagged r).head? = some a₀ ∧ (V.enterOf r a₀.2).ks = it.ks := by
      cases ha : (V.visitTagged r).head? with
      | none => rw [ha] at hf; cases hf
      | some a₀ => rw [ha] at hf; exact ⟨a₀, rfl, Option.some.inj hf⟩
    have h0 : (V.visitTagged r)[0]? = some a₀ := by rw [← List.head?_eq_getElem?]; exact ha₀
    exact V.enterOf_ne_leaveOf r (c.ok_of_index h0) hokl (by rw [hks₀, hksl])

theorem mem_VT_fringe {y : Dt} (hy : y ∈ pl.L) {j : ℕ} (hj : j < (t.fringes y).length) :
    ((e y).val, Visit.fringe (e y).val j) ∈ V.visitTagged r := by
  rw [c.visitTagged_eq]
  refine List.mem_flatMap.mpr ⟨y, hy, List.mem_map.mpr ⟨Visit.fringe (e y).val j, ?_, rfl⟩⟩
  unfold stateGroup
  exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

theorem right_mem_L {x : Dt} (hx : (pl.csd x).isSome = true) : t.S.right x ∈ pl.L := by
  have hL : t.S.left x ∈ pl.L := ((c.vf.csd_some x).mp hx).1
  have hf : (facePerm t.S) (t.S.right x) = t.S.left x := by
    show t.S.left (t.S.right (t.S.right x)) = _
    rw [t.C.pairInvolutive]
  have := c.vf.hostCycle.inv_apply_mem hL
  rw [← hf] at this
  simpa using this

theorem mem_VT_corner {x : Dt} (hx : (pl.csd x).isSome = true) :
    ((e (t.S.right x)).val, Visit.corner (e x).val) ∈ V.visitTagged r := by
  rw [c.visitTagged_eq]
  refine List.mem_flatMap.mpr ⟨t.S.right x, c.right_mem_L hx, List.mem_map.mpr ⟨Visit.corner (e x).val, ?_, rfl⟩⟩
  unfold stateGroup
  refine List.mem_append_right _ ?_
  rw [t.C.pairInvolutive, if_pos hx]
  exact List.mem_singleton_self _

theorem first_or_enter {f : List ℕ × List (List RItem) × ℕ} {p : ℕ × Visit} (hp : p ∈ V.visitTagged r)
    {y : Dt} (hy : p.1 = (e y).val) (hyD : t.S.right y ∈ dartsOf e f.1) :
    WBVisitKeys.inCups (V.faceCups r f) (V.enterOf r p.2) = true ∨ V.firstKs r = some (V.enterOf r p.2).ks := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · right
    unfold WBVisitKeys.firstKs
    rw [c.visitList_eq, List.head?_map, List.head?_eq_getElem?, hk]; rfl
  · left
    have hk' : (V.visitTagged r)[k]? = some ((e y).val, p.2) := by rw [hk, ← hy]
    exact c.enter_class hk' hk1 hyD

theorem last_or_leave_cases {p : ℕ × Visit} (hp : p ∈ V.visitTagged r) :
    ∃ k, (V.visitTagged r)[k]? = some p ∧ (k + 1 < (V.visitTagged r).length ∨
      V.lastKs r = some (V.leaveOf r p.2).ks) := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  refine ⟨k, hk, ?_⟩
  have hlt : k < (V.visitTagged r).length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
  by_cases h : k + 1 < (V.visitTagged r).length
  · exact .inl h
  · right
    have hkl : k = (V.visitTagged r).length - 1 := by omega
    unfold WBVisitKeys.lastKs
    rw [c.visitList_eq, List.getLast?_map, List.getLast?_eq_getElem?, ← hkl, hk]; rfl

/-- **Every item of an entry after the visit** is old, a cup side, or the entering side of the first visit or the
leaving side of the last. -/
theorem newEntry_class {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {w : Dt} (hw : w ∈ dartsOf e f.1) :
    ∀ it ∈ faceNew t r e V f w, it.key < V.b ∨ WBVisitKeys.inCups (V.faceCups r f) it = true ∨
      V.firstKs r = some it.ks ∨ V.lastKs r = some it.ks := by
  intro it hit
  unfold faceNew at hit
  rw [c.visit_entry_split] at hit
  simp only [List.mem_append] at hit
  rcases hit with ((hit | hit) | hit) | hit
  · -- the stretch after the visit
    by_cases hy : t.S.right w ∈ pl.L
    · rw [stretchItemsAfter_eq_blocks r V (c.host_mem hy)] at hit
      -- an item of the blocks
      have key : ∀ (gs : List (Bool × RTree)) (k₀ : ℕ), (∀ j, k₀ ≤ j → j < k₀ + gs.length →
          j < (t.fringes (t.S.right w)).length) → (∀ g ∈ gs, ∀ it ∈ g.2.ritems, it.key < V.b) →
          ∀ it ∈ fringeBlocks (V.fringeKey r (e (t.S.right w)).val) V.PQ k₀ gs,
            it.key < V.b ∨ WBVisitKeys.inCups (V.faceCups r f) it = true ∨
              V.firstKs r = some it.ks ∨ V.lastKs r = some it.ks := by
        intro gs
        induction gs with
        | nil => intro _ _ _ it hit; simp [fringeBlocks] at hit
        | cons g gs ih =>
          intro k₀ hj hold' it hit
          simp only [fringeBlocks, fringeBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
          have hjk : k₀ < (t.fringes (t.S.right w)).length := hj k₀ le_rfl (by simp)
          have hmem := c.mem_VT_fringe hy hjk
          have hwD : t.S.right (t.S.right w) ∈ dartsOf e f.1 := by rw [t.C.pairInvolutive]; exact hw
          rcases hit with (rfl | hit | rfl) | hit
          · rcases c.first_or_enter hmem rfl hwD with h | h
            · exact .inr (.inl h)
            · exact .inr (.inr (.inl h))
          · exact .inl (hold' g List.mem_cons_self it hit)
          · obtain ⟨k, hk, hcase⟩ := c.last_or_leave_cases hmem
            rcases hcase with hlt | hlast
            · exact .inr (.inl (c.leave_class_fringe hcyc hk hlt hwD))
            · exact .inr (.inr (.inr hlast))
          · exact ih (k₀ + 1) (fun j h₁ h₂ => hj j (by omega) (by simp; omega))
              (fun g' hg' => hold' g' (List.mem_cons_of_mem _ hg')) it hit
      refine key _ 0 (fun j _ h₂ => by rw [c.stretch_len] at h₂; omega) (fun g hg it hit => ?_) it hit
      exact c.item_key_lt (List.mem_flatMap.mpr ⟨g.2, stretch_mem_rtrees hg, hit⟩)
    · have hh : (e (t.S.right w)).val ∉ V.host r := by
        rw [host_eq_map c.den_L c.den_R c.vf.hostCycle c.vf.last c.hq V c.hi]
        intro hm
        obtain ⟨y, hy', hye⟩ := List.mem_map.mp hm
        exact hy (by rw [← e.injective (Fin.ext hye)]; exact hy')
      unfold WBVisitKeys.stretchItemsAfter at hit
      rw [if_neg hh] at hit
      obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
      exact .inl (c.item_key_lt (List.mem_flatMap.mpr ⟨g.2, stretch_mem_rtrees hg, hitg⟩))
  · -- the entering side of the corner at the dart
    split at hit
    · next hcs =>
      simp only [List.mem_singleton] at hit
      subst hit
      have hwD : t.S.right (t.S.right w) ∈ dartsOf e f.1 := by rw [t.C.pairInvolutive]; exact hw
      rcases c.first_or_enter (c.mem_VT_corner hcs) rfl hwD with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · simp at hit
  · -- the old items
    have := (List.mem_filter.mp hit).1
    exact .inl (c.item_key_lt ((c.faceOld_spec hf hold hcyc hw).2.2 it (List.mem_of_mem_drop this)))
  · -- the leaving side of the corner two steps back
    split at hit
    · next hcs =>
      simp only [List.mem_singleton] at hit
      subst hit
      obtain ⟨k, hk, hcase⟩ := c.last_or_leave_cases (c.mem_VT_corner hcs)
      rcases hcase with hlt | hlast
      · have hwD : t.S.left (t.S.left (t.S.left⁻¹ (t.S.left⁻¹ w))) ∈ dartsOf e f.1 := by simpa using hw
        exact .inr (.inl (c.leave_class_corner hcyc hk hlt hwD))
      · exact .inr (.inr (.inr hlast))
    · simp at hit

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
