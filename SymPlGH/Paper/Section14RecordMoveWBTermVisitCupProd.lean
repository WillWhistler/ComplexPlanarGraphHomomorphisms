module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSides

/-!
# The unshaded bigon on records: the cups of a face are the gap cups of the state (Theorem 14.10, `The diagram`)

The cups read as blocks of the new reading of a face are its cups (`VisitCtx.cupsOfBlocks_perm`), and with the legs
of the naming after the visit their joins are those of the gap cups of the face in the state
(`VisitCtx.cups_joins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-- Consecutive pairs of a list. -/
def consecPairs {α : Type} : List α → List (α × α)
  | a :: b :: l => (a, b) :: consecPairs (b :: l)
  | _ => []

theorem tagCups_map (r : Record) (V : WBVisitKeys) {α : Type} (g : α → ℕ × Visit) : ∀ l : List α,
    V.tagCups r (l.map g) = (consecPairs l).map fun p => ((g p.2).1, (V.leaveOf r (g p.1).2, V.enterOf r (g p.2).2))
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [List.map_cons, WBVisitKeys.tagCups, consecPairs]
    rw [← List.map_cons, tagCups_map r V g (b :: l)]

theorem visitGapCups_map {D α : Type} (g : α → D × (List ℕ × List ℕ)) : ∀ l : List α,
    visitGapCups (l.map g) = (consecPairs l).map fun p => ((g p.2).1, ((g p.1).2.2, (g p.2).2.1.reverse))
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [List.map_cons, visitGapCups, consecPairs]
    rw [← List.map_cons, visitGapCups_map g (b :: l)]

theorem mem_consecPairs {α : Type} : ∀ {l : List α} {p : α × α}, p ∈ consecPairs l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, h => by simp [consecPairs] at h
  | [_], _, h => by simp [consecPairs] at h
  | a :: b :: l, p, h => by
    simp only [consecPairs, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h₁, h₂⟩ := mem_consecPairs h
      exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩

/-- A first side of a cup in a reading of single items and cups starts a block. -/
theorem mem_cupsOfBlocks_first {C : List (RItem × RItem)} (hd : ∀ c ∈ C, ∀ c' ∈ C, c.2.ks ≠ c'.1.ks) :
    ∀ {L : List RItem}, CupBlocks C L → ∀ {a : RItem}, a ∈ L → ∀ {c : RItem × RItem}, c ∈ C → a.ks = c.1.ks →
      ∃ b c', (a, b) ∈ cupsOfBlocks C L ∧ c' ∈ C ∧ a.ks = c'.1.ks ∧ b.ks = c'.2.ks := by
  intro L hL
  induction hL with
  | nil => intro a ha; simp at ha
  | one x rest hx hrest ih =>
    intro a ha c hc hac
    rcases List.mem_cons.mp ha with rfl | ha
    · have : WBVisitKeys.inCups C a = true := List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
      rw [this] at hx; cases hx
    · obtain ⟨b, c', h₁, h₂⟩ := ih ha hc hac
      refine ⟨b, c', ?_, h₂⟩
      cases rest with
      | nil => simp at ha
      | cons y rest' => simp only [cupsOfBlocks, hx, Bool.false_eq_true, ↓reduceIte]; exact h₁
  | cup x y rest c₀ hc₀ hx hy hrest ih =>
    intro a ha c hc hac
    have hxC : WBVisitKeys.inCups C x = true := List.any_eq_true.mpr ⟨c₀, hc₀, by simp [hx]⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, c₀, by simp [cupsOfBlocks, hxC], hc₀, hx, hy⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact absurd (hy.symm.trans hac) (hd c₀ hc₀ c hc)
      · obtain ⟨b, c', h₁, h₂⟩ := ih ha hc hac
        exact ⟨b, c', by simp only [cupsOfBlocks, hxC, ↓reduceIte]; exact List.mem_cons_of_mem _ h₁, h₂⟩

/-- Each block is a cup of the list, by keys and sides. -/
theorem mem_cupsOfBlocks_cup {C : List (RItem × RItem)} :
    ∀ {L : List RItem}, CupBlocks C L → ∀ {x : RItem × RItem}, x ∈ cupsOfBlocks C L →
      x.1 ∈ L ∧ x.2 ∈ L ∧ ∃ c ∈ C, x.1.ks = c.1.ks ∧ x.2.ks = c.2.ks := by
  intro L hL
  induction hL with
  | nil => intro x hx; simp [cupsOfBlocks] at hx
  | one a rest ha hrest ih =>
    intro x hx
    cases rest with
    | nil => simp [cupsOfBlocks] at hx
    | cons b rest' =>
      simp only [cupsOfBlocks, ha, Bool.false_eq_true, ↓reduceIte] at hx
      obtain ⟨h₁, h₂, h₃⟩ := ih hx
      exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂, h₃⟩
  | cup a b rest c hc hac hbc hrest ih =>
    intro x hx
    have haC : WBVisitKeys.inCups C a = true := List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
    simp only [cupsOfBlocks, haC, ↓reduceIte, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, c, hc, hac, hbc⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih hx
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₁),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₂), h₃⟩

/-- The first sides of the blocks have distinct keys and sides when the reading does. -/
theorem cupsOfBlocks_nodup {C : List (RItem × RItem)} :
    ∀ {L : List RItem}, CupBlocks C L → (L.map RItem.ks).Nodup → ((cupsOfBlocks C L).map fun x => x.1.ks).Nodup := by
  intro L hL
  induction hL with
  | nil => intro _; simp [cupsOfBlocks]
  | one a rest ha hrest ih =>
    intro hnd
    cases rest with
    | nil => simp [cupsOfBlocks]
    | cons b rest' =>
      simp only [cupsOfBlocks, ha, Bool.false_eq_true, ↓reduceIte]
      exact ih (List.nodup_cons.mp (by simpa using hnd)).2
  | cup a b rest c hc hac hbc hrest ih =>
    intro hnd
    have haC : WBVisitKeys.inCups C a = true := List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
    simp only [cupsOfBlocks, haC, ↓reduceIte, List.map_cons]
    have h1 := List.nodup_cons.mp (by simpa using hnd : (a.ks :: b.ks :: rest.map RItem.ks).Nodup)
    have h2 := List.nodup_cons.mp h1.2
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h2.2⟩
    obtain ⟨x, hx, hxa⟩ := List.mem_map.mp hm
    exact h1.1 (List.mem_cons_of_mem _ (by rw [← hxa]; exact List.mem_map_of_mem (mem_cupsOfBlocks_cup hrest hx).1))

theorem map_nodup_of_pairs {α β : Type} (g h : α → β) : ∀ (l : List α),
    (l.flatMap fun x => [g x, h x]).Nodup → (l.map g).Nodup
  | [], _ => List.nodup_nil
  | x :: l, hnd => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      not_or] at hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, map_nodup_of_pairs g h l hnd.2.2⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact hnd.1.2 (List.mem_flatMap.mpr ⟨y, hy, by simp [hyx]⟩)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- An item of a new reading with the key and side of the leaving side of a visit is that side. -/
theorem eq_leave_of_ks {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {a : RItem}
    (ha : a ∈ Record.faceReading (V.faceAfter r f)) {q : ℕ × Visit} (hq : q ∈ V.visitTagged r)
    (hks : a.ks = (V.leaveOf r q.2).ks) : a = V.leaveOf r q.2 := by
  obtain ⟨hold, hcyc, -⟩ := c.visit_face_facts hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp c.si.facesNodup.1).1 f hf
  rw [faceReading_new_eq hlt hnd hlen hcyc V] at ha
  obtain ⟨E, hE, haE⟩ := List.mem_flatten.mp ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hE)
  have hqok := c.visits_ok hq
  rcases c.newEntry_vis hf hold hcyc hw a haE with ⟨hold', -⟩ | ⟨p, hp, rfl | rfl⟩
  · exfalso
    have h1 := c.item_key_lt hold'
    have h2 : a.key = (V.leaveOf r q.2).key := congrArg Prod.fst hks
    rw [WBVisitKeys.leaveOf_key] at h2
    have := V.visitKey_ge r q.2
    omega
  · exact absurd hks (V.enterOf_ne_leaveOf r (c.visits_ok hp) hqok)
  · rw [V.leaveOf_inj r (c.visits_ok hp) hqok hks]

theorem eq_enter_of_ks {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {a : RItem}
    (ha : a ∈ Record.faceReading (V.faceAfter r f)) {q : ℕ × Visit} (hq : q ∈ V.visitTagged r)
    (hks : a.ks = (V.enterOf r q.2).ks) : a = V.enterOf r q.2 := by
  obtain ⟨hold, hcyc, -⟩ := c.visit_face_facts hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp c.si.facesNodup.1).1 f hf
  rw [faceReading_new_eq hlt hnd hlen hcyc V] at ha
  obtain ⟨E, hE, haE⟩ := List.mem_flatten.mp ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hE)
  have hqok := c.visits_ok hq
  rcases c.newEntry_vis hf hold hcyc hw a haE with ⟨hold', -⟩ | ⟨p, hp, rfl | rfl⟩
  · exfalso
    have h1 := c.item_key_lt hold'
    have h2 : a.key = (V.enterOf r q.2).key := congrArg Prod.fst hks
    rw [WBVisitKeys.enterOf_key] at h2
    have := V.visitKey_ge r q.2
    omega
  · rw [V.enterOf_inj r (c.visits_ok hp) hqok hks]
  · exact absurd hks.symm (V.enterOf_ne_leaveOf r hqok (c.visits_ok hp))

/-- **The blocks of the new reading are the cups of the face.** -/
theorem cupsOfBlocks_perm {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    (cupsOfBlocks (V.faceCups r f) (WBVisitKeys.startReading (V.faceCups r f)
      (Record.faceReading (V.faceAfter r f)))).Perm (V.faceCups r f) := by
  set C := V.faceCups r f with hC
  set N := Record.faceReading (V.faceAfter r f) with hN
  set N' := WBVisitKeys.startReading C N with hN'
  have hB : CupBlocks C N' := c.reading_cupBlocks hf (c.newReading_ks_nodup_ctx hf)
  have hmemN : ∀ a ∈ N', a ∈ N := by
    intro a ha; rw [hN'] at ha; unfold WBVisitKeys.startReading at ha
    split at ha
    · exact (List.mem_rotate).mp ha
    · exact ha
  have hmemN' : ∀ a ∈ N, a ∈ N' := by
    intro a ha; rw [hN']; unfold WBVisitKeys.startReading
    split
    · exact (List.mem_rotate).mpr ha
    · exact ha
  have hndN' : (N'.map RItem.ks).Nodup := by
    rw [hN']; unfold WBVisitKeys.startReading
    split
    · rw [List.map_rotate]; exact List.nodup_rotate.mpr (c.newReading_ks_nodup_ctx hf)
    · exact c.newReading_ks_nodup_ctx hf
  have hsides := c.faceCups_sides_nodup f
  have hd : ∀ x ∈ C, ∀ x' ∈ C, x.2.ks ≠ x'.1.ks := by
    intro x hx x' hx' h
    have := eq_of_nodup_flatMap hsides hx hx' (x := x.2.ks) (by simp) (by simp [h])
    subst this
    obtain ⟨k, a, b, ha, hb, rfl⟩ := c.faceCup_shape hx
    exact V.enterOf_ne_leaveOf r (c.ok_of_index hb) (c.ok_of_index ha) h
  have hCnd : C.Nodup := (map_nodup_of_pairs (fun x : RItem × RItem => x.1.ks) (fun x => x.2.ks) C hsides).of_map _
  refine (List.perm_ext_iff_of_nodup ((cupsOfBlocks_nodup hB hndN').of_map _) hCnd).mpr fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨h₁, h₂, cp, hcp, e₁, e₂⟩ := mem_cupsOfBlocks_cup hB hx
    obtain ⟨k, a, b, ha, hb, rfl⟩ := c.faceCup_shape hcp
    have hx1 := c.eq_leave_of_ks hf (hmemN _ h₁) (List.mem_of_getElem? ha) e₁
    have hx2 := c.eq_enter_of_ks hf (hmemN _ h₂) (List.mem_of_getElem? hb) e₂
    rw [show x = (x.1, x.2) from rfl, hx1, hx2]
    exact hcp
  · obtain ⟨k, a, b, ha, hb, rfl⟩ := c.faceCup_shape hx
    have hadj := c.cup_adj hf (c.visit_face_facts hf).1 (c.visit_face_facts hf).2.1 hx
    obtain ⟨j, hj, hj₁, -⟩ := hadj
    have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
    have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
    have hnd : f.1.Nodup := (List.nodup_flatMap.mp c.si.facesNodup.1).1 f hf
    have hNeq := faceReading_new_eq hlt hnd hlen (c.visit_face_facts hf).2.1 V
    set Nl := ((dartsOf e f.1).map (faceNew t r e V f)).reverse.flatten with hNl
    have hjN : j < Nl.length := by simpa using hj
    have hks0 : (Nl[j]).ks = (V.leaveOf r a.2).ks := by
      have := hj₁; rw [List.getElem_map] at this; exact this
    have hmem0 : Nl[j] ∈ N := by rw [hN, hNeq]; exact List.getElem_mem hjN
    have hy₁ := c.eq_leave_of_ks hf hmem0 (List.mem_of_getElem? ha) hks0
    have hj₁' : (Nl[j]).ks = (V.leaveOf r a.2, V.enterOf r b.2).1.ks := hks0
    obtain ⟨b', c', hbl, hc', e₁, e₂⟩ := mem_cupsOfBlocks_first hd hB (hmemN' _ hmem0) hx hj₁'
    have hcc : c' = (V.leaveOf r a.2, V.enterOf r b.2) :=
      eq_of_nodup_flatMap hsides hc' hx (x := c'.1.ks) (by simp) (by simp [← e₁, hks0])
    subst hcc
    obtain ⟨-, hb'N, -⟩ := mem_cupsOfBlocks_cup hB hbl
    have hy₂ : b' = V.enterOf r b.2 := c.eq_enter_of_ks hf (hmemN _ hb'N) (List.mem_of_getElem? hb) e₂
    try rw [hy₁] at hbl
    rw [hy₂] at hbl
    exact hbl

/-- **The joins of the cups of a face** are those of its gap cups in the state. -/
theorem cups_joins {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {ds : List Dt}
    (hds : ∀ w, w ∈ ds ↔ w ∈ dartsOf e f.1) (ℓ : ℕ → ℕ) :
    ((cupsOfBlocks (V.faceCups r f) (WBVisitKeys.startReading (V.faceCups r f)
      (Record.faceReading (V.faceAfter r f)))).map fun x =>
        joinVal (x.1.legs r.program (visitNm r e nm pl V)) (x.2.legs r.program (visitNm r e nm pl V)).reverse ℓ).prod =
      joinsVal (faceGapCups t.S (hostTagged t.S pl.L pl.fsd pl.csd) ds) ℓ := by
  rw [((c.cupsOfBlocks_perm hf).map _).prod_eq]
  unfold WBVisitKeys.faceCups joinsVal faceGapCups
  rw [c.visitTagged_tagList, tagCups_map, c.hostTagged_eq, visitGapCups_map, List.filter_map, List.filter_map,
    List.map_map, List.map_map, List.map_map, List.map_map]
  have hfil : (consecPairs (tagList t r e pl)).filter
      ((fun c => f.1.any fun w => r.graph.R w == c.1) ∘ fun p : (Dt × Visit) × (Dt × Visit) =>
        (((fun p : Dt × Visit => ((e p.1).val, p.2)) p.2).1, (V.leaveOf r ((fun p : Dt × Visit => ((e p.1).val, p.2)) p.1).2,
          V.enterOf r ((fun p : Dt × Visit => ((e p.1).val, p.2)) p.2).2))) =
      (consecPairs (tagList t r e pl)).filter
      ((fun c => ds.any fun w => decide (t.S.right w = c.1)) ∘ fun p : (Dt × Visit) × (Dt × Visit) =>
        (((fun p : Dt × Visit => (p.1, sidesOf r e pl p.2)) p.2).1,
          (((fun p : Dt × Visit => (p.1, sidesOf r e pl p.2)) p.1).2.2,
            ((fun p : Dt × Visit => (p.1, sidesOf r e pl p.2)) p.2).2.1.reverse))) := by
    refine List.filter_congr fun p _ => ?_
    simp only [Function.comp_apply]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨i, hi, hR⟩
      have hic : i < r.graph.count := c.si.facesNodup.2.1 f hf i hi
      refine ⟨e.symm ⟨i, hic⟩, (hds _).mpr ((visit_mem_dartsOf e f.1 _).mpr (by simpa using hi)), ?_⟩
      have h1 := c.R_enum' (e.symm ⟨i, hic⟩)
      simp only [Equiv.apply_symm_apply] at h1
      rw [beq_iff_eq, h1] at hR
      exact decide_eq_true (c.val_inj hR)
    · rintro ⟨w, hw, hR⟩
      refine ⟨(e w).val, (visit_mem_dartsOf e f.1 w).mp ((hds w).mp hw), ?_⟩
      rw [beq_iff_eq, c.R_enum', of_decide_eq_true hR]
  rw [hfil]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hp' := mem_consecPairs (List.mem_of_mem_filter hp)
  have hm₁ : ((e p.1.1).val, p.1.2) ∈ V.visitTagged r := by
    rw [c.visitTagged_tagList]; exact List.mem_map_of_mem (f := fun p : Dt × Visit => ((e p.1).val, p.2)) hp'.1
  have hm₂ : ((e p.2.1).val, p.2.2) ∈ V.visitTagged r := by
    rw [c.visitTagged_tagList]; exact List.mem_map_of_mem (f := fun p : Dt × Visit => ((e p.1).val, p.2)) hp'.2
  simp only [Function.comp_apply]
  rw [c.leave_legs hm₁, c.enter_legs hm₂]

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
