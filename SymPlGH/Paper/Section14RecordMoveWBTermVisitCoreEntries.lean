module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCoreSeg

/-!
# The unshaded bigon on records: the entries of the darts after the visit (Theorem 14.10, `The diagram`)

In the context of the visit, the entry of a dart of a white face after the visit (`WBVisitKeys.entry`) names the legs
of the entry of the state after the visit (`VisitCtx.entry_new`): along an edge of `F₁` the hanging trees carry the
strips of their visits (`stretch_legs_after`); in the white corner the entering side of the visit of the corner before
it, the old legs without the sides of the stack, and the leaving side of the visit of the corner after it
(`VisitCtx.sector_new`). The old legs without the sides of the stack are those of the old items without the key `κQ`
(`VisitCtx.core_legs`): the items with that key are the sides of `κQ`, whose legs are the sides of the stack, and
those sides are read only in the white corners next to the corner `q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The legs of the hanging trees -/

/-- The legs of the items of matching hanging trees are the legs of the fringes. -/
theorem stretch_legs_old {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ (fs : List (Bool × CTree)) (gs : List (Bool × RTree)),
    List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) fs gs → (∀ g ∈ gs, g.2.ReadoutsFit ws) →
    readingLegs ws nm (gs.flatMap fun g => g.2.ritems) = fs.flatMap fun f => f.2.legs
  | [], [], _, _ => rfl
  | f :: fs, g :: gs, .cons hfg hr, hfit => by
    simp only [List.flatMap_cons, readingLegs_cat]
    rw [RTree.readingLegs_ritems_fit ws nm g.2 (hfit g List.mem_cons_self), ← hfg.2.1.legs,
      stretch_legs_old fs gs hr (fun g' hg' => hfit g' (List.mem_cons_of_mem _ hg'))]
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h

/-- **The legs of the items of the hanging trees after the visit are the legs of the replayed fringes.** -/
theorem stretch_legs_after {Kt : OpenKit} {ws : WordProgram} {nm nm' : Naming} {P : ℕ} (κ : ℕ → ℕ) :
    ∀ (fs : List (Bool × CTree)) (gs : List (Bool × RTree)) (xys : List (List ℕ × List ℕ)),
    List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) fs gs → xys.length = fs.length →
    (∀ g ∈ gs, ∀ k ∈ g.2.keys, nm' k = nm k) → (∀ g ∈ gs, g.2.ReadoutsFit ws) →
    (∀ j (h : j < xys.length), names nm' (κ j) nearSide 0 (ws.word P).length = xys[j].1 ∧
      names nm' (κ j) farSide 0 (ws.word P).length = xys[j].2) →
    readingLegs ws nm' ((gs.mapIdx fun j t =>
      (⟨κ j, some false, P⟩ :: (t.2.ritems ++ [⟨κ j, some true, P⟩]) : List RItem)).flatten) =
      (replayFringes (ws.word P) fs xys).flatMap fun f => f.2.legs
  | [], [], [], _, _, _, _, _ => by simp [replayFringes, readingLegs]
  | f :: fs, g :: gs, xy :: xys, .cons hfg hr, hl, hk, hfit, hn => by
    simp only [List.mapIdx_cons, List.flatten_cons, replayFringes, List.flatMap_cons, readingLegs_cat, CTree.legs]
    have h₀ := hn 0 (by simp)
    have ih := stretch_legs_after (fun j => κ (j + 1)) fs gs xys hr (by simpa using hl)
      (fun g' hg' => hk g' (List.mem_cons_of_mem _ hg')) (fun g' hg' => hfit g' (List.mem_cons_of_mem _ hg'))
      (fun j h => hn (j + 1) (by simp; omega))
    rw [ih]
    have hg : readingLegs ws nm' g.2.ritems = f.2.legs := by
      rw [RTree.readingLegs_ritems_fit ws nm' g.2 (hfit g List.mem_cons_self),
        RTree.toCTree_congr ws nm nm' g.2 (hk g List.mem_cons_self), ← hfg.2.1.legs]
    simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append] at hg ⊢
    rw [hg]
    simp only [RItem.legs, RItem.sideCode, List.getElem_cons_zero] at h₀ ⊢
    rw [h₀.1, h₀.2]
  | [], _ :: _, _, h, _, _, _, _ => by cases h
  | _ :: _, [], _, h, _, _, _, _ => by cases h
  | [], [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hl, _, _, _ => by simp at hl

/-! ## Lists of legs -/

theorem visit_itemLegs_inl (L : List ℕ) : itemLegs (L.map Sum.inl) = L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, itemLegs, List.filterMap_cons, Sum.getLeft?_inl] at ih ⊢; rw [ih]

theorem visit_itemLegs_append (a b : List SymPlGH.Decision.Even.Open.Item) : itemLegs (a ++ b) = itemLegs a ++ itemLegs b := by
  simp [itemLegs, List.filterMap_append]

theorem visit_inl_itemLegs : ∀ {l : List SymPlGH.Decision.Even.Open.Item}, (∀ x ∈ l, ∃ n, x = Sum.inl n) → (itemLegs l).map Sum.inl = l
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨n, rfl⟩ := h x List.mem_cons_self
    have ih := visit_inl_itemLegs (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl, List.map_cons] at ih ⊢
    rw [ih]

/-- The legs of items with the same names under two namings. -/
theorem readingLegs_congr_keys (ws : WordProgram) {nm nm' : Naming} {its : List RItem}
    (h : ∀ it ∈ its, nm' it.key = nm it.key) : readingLegs ws nm' its = readingLegs ws nm its := by
  unfold readingLegs
  refine List.flatMap_congr fun it hit => ?_
  simp only [RItem.legs, names, h it hit]

/-- **The legs of the items without the key `κ`**, when each item has all its legs in `K` or none. -/
theorem readingLegs_filter_key (ws : WordProgram) (nm : Naming) (κ : ℕ) (K : List ℕ) :
    ∀ its : List RItem, (∀ it ∈ its, (it.key = κ ∧ ∀ n ∈ it.legs ws nm, n ∈ K) ∨
      (it.key ≠ κ ∧ ∀ n ∈ it.legs ws nm, n ∉ K)) →
    readingLegs ws nm (its.filter fun it => it.key != κ) = (readingLegs ws nm its).filter fun n => decide (n ∉ K)
  | [], _ => rfl
  | it :: its, h => by
    have ih := readingLegs_filter_key ws nm κ K its fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons, readingLegs, List.flatMap_cons, List.filter_append] at ih ⊢
    rcases h it List.mem_cons_self with ⟨hk, hK⟩ | ⟨hk, hK⟩
    · have hf : (it.legs ws nm).filter (fun n => decide (n ∉ K)) = [] :=
        List.filter_eq_nil_iff.mpr fun n hn => by simpa using hK n hn
      simp only [hk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hf, List.nil_append]
      exact ih
    · have hf : (it.legs ws nm).filter (fun n => decide (n ∉ K)) = it.legs ws nm :=
        List.filter_eq_self.mpr fun n hn => by simpa using hK n hn
      have hb : (it.key != κ) = true := by simpa using hk
      simp only [hb, ↓reduceIte, List.flatMap_cons, hf]
      rw [ih]

/-! ## The entries in the context of the visit -/

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

/-- The colours of the corners alternate around a vertex. -/
theorem visit_black_left (st : OState Dt) (x : Dt) : st.black (st.S.left x) = !st.black x := by
  unfold OState.black
  have h₁ : st.C.faceColour (st.S.left (st.S.left x)) = st.C.faceColour (st.S.right (st.S.left x)) := by
    have := st.C.colourAtFace (st.S.right (st.S.left x))
    simp only [Equiv.Perm.mul_apply] at this
    rwa [st.C.pairInvolutive] at this
  rw [h₁, st.C.colourAcrossEdge]

/-- A hanging tree of a stretch of the record is a tree of the record. -/
theorem stretch_mem_rtrees {k : ℕ} {g : Bool × RTree} (hg : g ∈ (r.stretches.lookup k).getD []) :
    g.2 ∈ r.rtrees := by
  cases hl : r.stretches.lookup k with
  | none => rw [hl] at hg; simp at hg
  | some l =>
    rw [hl, Option.getD_some] at hg
    obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.mp hl
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(k, l),
      (by rw [he]; exact List.mem_append_right _ List.mem_cons_self), List.mem_map_of_mem hg⟩)

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **The legs of the stretch items before the visit** are those of the fringes. -/
theorem fringeLegs_old (x : Dt) : readingLegs r.program nm (r.stretchItems (e x).val) = t.deco.fringeLegs x :=
  stretch_legs_old (t.fringes x) _ (c.den_fringes x) fun g hg => c.si.fit g.2 (stretch_mem_rtrees hg)

/-- **The legs of the stretch items after the visit** are those of the fringes after the visit. -/
theorem fringeLegs_new (x : Dt) :
    readingLegs r.program (visitNm r e nm pl V) (V.stretchItemsAfter r (e x).val) = t'.deco.fringeLegs x := by
  have hkeys : ∀ g ∈ (r.stretches.lookup (e x).val).getD [], ∀ κ ∈ g.2.keys, visitNm r e nm pl V κ = nm κ :=
    fun g hg κ hκ => visitNm_old nm pl V (c.hb κ (List.mem_flatMap.mpr ⟨g.2, stretch_mem_rtrees hg, hκ⟩))
  show _ = (t'.fringes x).flatMap fun f => f.2.legs
  rw [c.vf.fringes x]
  unfold WBVisitKeys.stretchItemsAfter
  by_cases hx : x ∈ pl.L
  · have hh : (e x).val ∈ V.host r := by
      rw [host_eq_map c.den_L c.den_R c.vf.hostCycle c.vf.last c.hq V c.hi]
      exact List.mem_map_of_mem hx
    rw [if_pos hh, ← c.hW]
    refine stretch_legs_after (V.fringeKey r (e x).val) (t.fringes x) _ (pl.fsd x) (c.den_fringes x)
      (c.vf.fsd_len x hx) hkeys (fun g hg => c.si.fit g.2 (stretch_mem_rtrees hg)) ?_
    intro j hj
    obtain ⟨h₁, h₂⟩ := fsd_len' c.vf hx (List.getElem_mem hj)
    obtain ⟨n₁, n₂⟩ := visitNm_fringe (r := r) (e := e) nm pl V x hj
    rw [c.hW, ← h₁]
    refine ⟨n₁, ?_⟩
    rw [h₁, ← h₂]; exact n₂
  · have hh : (e x).val ∉ V.host r := by
      rw [host_eq_map c.den_L c.den_R c.vf.hostCycle c.vf.last c.hq V c.hi]
      intro hm
      obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
      exact hx (by rw [← e.injective (Fin.ext hye)]; exact hy)
    rw [if_neg hh, c.vf.fsd_off x hx, replayFringes_nil]
    have hc : ∀ it ∈ r.stretchItems (e x).val, visitNm r e nm pl V it.key = nm it.key := by
      intro it hit
      obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
      exact hkeys g hg it.key (RTree.visit_key_mem g.2 hitg)
    rw [readingLegs_congr_keys r.program hc]
    exact c.fringeLegs_old x

theorem kQ_near_mem : (⟨V.kQ, some false, V.PQ⟩ : RItem) ∈ r.rtrees.flatMap RTree.ritems := by
  obtain ⟨wQ, hwQ, rest, -, hwQt⟩ := c.treeQ
  refine List.mem_flatMap.mpr ⟨wQ.2, List.mem_append_left _ (List.mem_map_of_mem hwQ), ?_⟩
  rcases hwQt with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.ritems, RForest.ritems]

theorem kQ_far_mem : (⟨V.kQ, some true, V.PQ⟩ : RItem) ∈ r.rtrees.flatMap RTree.ritems := by
  obtain ⟨wQ, hwQ, rest, -, hwQt⟩ := c.treeQ
  refine List.mem_flatMap.mpr ⟨wQ.2, List.mem_append_left _ (List.mem_map_of_mem hwQ), ?_⟩
  rcases hwQt with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.ritems, RForest.ritems]

theorem kQ_near_legs : (⟨V.kQ, some false, V.PQ⟩ : RItem).legs r.program nm = stackFirst pl.ps := c.namesQ.1
theorem kQ_far_legs : (⟨V.kQ, some true, V.PQ⟩ : RItem).legs r.program nm = stackSecond pl.ps := c.namesQ.2

/-- **Each item of the trees has all its legs among the sides of the stack, or none**, as its key is `κQ` or not. -/
theorem item_class {it : RItem} (hit : it ∈ r.rtrees.flatMap RTree.ritems) :
    (it.key = V.kQ ∧ ∀ n ∈ it.legs r.program nm, n ∈ stackFirst pl.ps ++ stackSecond pl.ps) ∨
      (it.key ≠ V.kQ ∧ ∀ n ∈ it.legs r.program nm, n ∉ stackFirst pl.ps ++ stackSecond pl.ps) := by
  by_cases hk : it.key = V.kQ
  · refine .inl ⟨hk, fun n hn => ?_⟩
    rcases c.kQ_item hit hk with rfl | rfl
    · rw [c.kQ_near_legs] at hn; exact List.mem_append_left _ hn
    · rw [c.kQ_far_legs] at hn; exact List.mem_append_right _ hn
  · refine .inr ⟨hk, fun n hn hK => ?_⟩
    have hnd : (r.rtrees.flatMap RTree.ritems).flatMap (RItem.legs r.program nm) |>.Nodup := c.visit_items_legs_nodup
    rcases List.mem_append.mp hK with hK | hK
    · rw [← c.kQ_near_legs] at hK
      exact hk (by rw [eq_of_nodup_flatMap hnd hit c.kQ_near_mem hn hK])
    · rw [← c.kQ_far_legs] at hK
      exact hk (by rw [eq_of_nodup_flatMap hnd hit c.kQ_far_mem hn hK])

/-- The legs of a white corner are distinct. -/
theorem seg_nodup' {u : Dt} (hw : t.black u = false) : (itemLegs (t.seg u)).Nodup := by
  obtain ⟨v, hv, huv⟩ := white_mem_ds c.hu hw
  have hnd := (List.nodup_flatMap.mp (tree_legs_nodup c.hu)).1 v hv
  rw [CTree.legs_eq_items, c.hu.items v hv] at hnd
  have e₁ : (v.ds.map t.cornerItems).flatten.filterMap Sum.getLeft? =
      v.ds.flatMap fun x => itemLegs (t.cornerItems x) := by
    simp [List.filterMap_flatten, itemLegs, List.flatMap_def]; rfl
  rw [e₁] at hnd
  have := (List.nodup_flatMap.mp hnd).1 u huv
  simpa [OState.cornerItems, hw] using this

/-- **The legs of the old items of a white corner without the key `κQ`** are the middle of the corner. -/
theorem core_legs {u : Dt} (hw : t.black u = false) {rest : List RItem}
    (hrest : itemLegs (t.seg u) = readingLegs r.program nm rest)
    (hitems : ∀ it ∈ rest, it ∈ r.rtrees.flatMap RTree.ritems) :
    readingLegs r.program nm (rest.filter fun it => it.key != V.kQ) = itemLegs (t.visCore pl.q pl.ps u) := by
  set K := stackFirst pl.ps ++ stackSecond pl.ps with hK
  rw [readingLegs_filter_key r.program nm V.kQ K rest fun it hit => c.item_class (hitems it hit), ← hrest,
    c.vf.segOld u hw, visit_itemLegs_append, visit_itemLegs_append]
  have hnd := c.seg_nodup' hw
  rw [c.vf.segOld u hw, visit_itemLegs_append, visit_itemLegs_append] at hnd
  set A := itemLegs (t.visX (stackVisit pl.q pl.ps) u)
  set B := itemLegs (t.visCore pl.q pl.ps u)
  set C := itemLegs (t.visY (stackVisit pl.q pl.ps) u)
  have hA : ∀ n ∈ A, n ∈ K := by
    intro n hn
    simp only [A, OState.visX, stackVisit, visit_itemLegs_inl] at hn
    split at hn
    · exact List.mem_append_right _ (by simpa using hn)
    · simp at hn
  have hC : ∀ n ∈ C, n ∈ K := by
    intro n hn
    simp only [C, OState.visY, stackVisit, visit_itemLegs_inl] at hn
    split at hn
    · exact List.mem_append_left _ (by simpa using hn)
    · simp at hn
  have hBu : ∀ n ∈ B, n ∈ itemLegs (t.seg u) := by
    intro n hn; rw [c.vf.segOld u hw, visit_itemLegs_append, visit_itemLegs_append]
    exact List.mem_append_left _ (List.mem_append_right _ hn)
  have hB : ∀ n ∈ B, n ∉ K := by
    intro n hn hnK
    rcases List.mem_append.mp hnK with h1 | h2
    · -- a first side of the stack: read at the end of the white corner after `q`
      set u₂ := t.S.left pl.q
      have hw₂ : t.black u₂ = false := by rw [visit_black_left, c.vf.blackQ]; rfl
      have hq₂ : t.S.left⁻¹ u₂ = pl.q := by simp [u₂]
      have hn₂ : n ∈ itemLegs (t.seg u₂) := by
        rw [c.vf.segOld u₂ hw₂, visit_itemLegs_append, visit_itemLegs_append]
        simp only [OState.visY, stackVisit, hq₂, ite_true, Option.map_some, Option.getD_some, visit_itemLegs_inl]
        simp [h1]
      have huu : u = u₂ := by
        by_contra hne
        exact seg_disjoint c.hu hw hw₂ hne (hBu n hn) hn₂
      have hCn : n ∈ C := by
        simp only [C, OState.visY, stackVisit, huu, hq₂, ite_true, Option.map_some, Option.getD_some,
          visit_itemLegs_inl]
        exact h1
      have := (List.nodup_append.mp hnd).2.2
      exact this n (List.mem_append_right _ hn) n hCn rfl
    · set u₁ := t.S.left⁻¹ pl.q
      have hw₁ : t.black u₁ = false := by
        have := visit_black_left t u₁
        have hl : t.S.left u₁ = pl.q := by simp [u₁]
        rw [hl, c.vf.blackQ] at this
        cases h : t.black u₁ <;> simp_all
      have hq₁ : t.S.left u₁ = pl.q := by simp [u₁]
      have hn₁ : n ∈ itemLegs (t.seg u₁) := by
        rw [c.vf.segOld u₁ hw₁, visit_itemLegs_append, visit_itemLegs_append]
        simp only [OState.visX, stackVisit, hq₁, ite_true, Option.map_some, Option.getD_some, visit_itemLegs_inl]
        simp [h2]
      have huu : u = u₁ := by
        by_contra hne
        exact seg_disjoint c.hu hw hw₁ hne (hBu n hn) hn₁
      have hAn : n ∈ A := by
        simp only [A, OState.visX, stackVisit, huu, hq₁, ite_true, Option.map_some, Option.getD_some,
          visit_itemLegs_inl]
        exact h2
      have := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
      exact this n hAn n hn rfl
  have hAf : A.filter (fun n => decide (n ∉ K)) = [] :=
    List.filter_eq_nil_iff.mpr (fun n hn => by simpa using hA n hn)
  have hCf : C.filter (fun n => decide (n ∉ K)) = [] :=
    List.filter_eq_nil_iff.mpr (fun n hn => by simpa using hC n hn)
  have hBf : B.filter (fun n => decide (n ∉ K)) = B :=
    List.filter_eq_self.mpr (fun n hn => by simpa using hB n hn)
  simp only [List.filter_append, hAf, hBf, hCf, List.nil_append, List.append_nil]

/-- The keys of the items of the trees lie below the base. -/
theorem item_key_lt {it : RItem} (hit : it ∈ r.rtrees.flatMap RTree.ritems) : it.key < V.b := by
  obtain ⟨T, hT, hitT⟩ := List.mem_flatMap.mp hit
  exact c.hb _ (List.mem_flatMap.mpr ⟨T, hT, RTree.visit_key_mem T hitT⟩)

theorem L_enum (x : Dt) : r.graph.L (e x).val = (e (t.S.left x)).val := (c.den_L x).symm
theorem R_enum (x : Dt) : r.graph.R (e x).val = (e (t.S.right x)).val := (c.den_R x).symm
theorem vLinv_enum (x : Dt) : r.graph.Linv (e x).val = (e (t.S.left⁻¹ x)).val := DartCode.Linv_enum e c.den_L x

/-- **The entering side read at the start of a white corner after the visit.** -/
theorem sectorX_legs (u : Dt) :
    (readingLegs r.program (visitNm r e nm pl V) (V.sectorX r (e u).val)).map Sum.inl = t.visX pl.csd u := by
  unfold WBVisitKeys.sectorX OState.visX
  rw [c.L_enum]
  cases hcs : pl.csd (t.S.left u) with
  | none =>
    have : V.visited r (e (t.S.left u)).val = false := by
      cases h : V.visited r (e (t.S.left u)).val
      · rfl
      · have := (c.visited_iff' _).mp h; rw [hcs] at this; cases this
    simp only [this, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]; rfl
  | some xy =>
    have hv : V.visited r (e (t.S.left u)).val = true := (c.visited_iff' _).mpr (by rw [hcs]; rfl)
    simp only [hv, ↓reduceIte, Option.map_some, Option.getD_some]
    simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.legs,
      WBVisitKeys.enterItem, RItem.sideCode]
    cases hr : WBVisitKeys.isRoot r (e (t.S.left u)).val
    · simp only [Bool.not_false]
      rw [(c.names_leaf _ xy hcs hr).1]
    · simp only [Bool.not_true]
      rw [← (c.names_root _ xy hcs hr).1]

/-- **The leaving side read at the end of a white corner after the visit.** -/
theorem sectorY_legs (u : Dt) :
    (readingLegs r.program (visitNm r e nm pl V) (V.sectorY r (e u).val)).map Sum.inl = t.visY pl.csd u := by
  unfold WBVisitKeys.sectorY OState.visY
  rw [c.vLinv_enum]
  cases hcs : pl.csd (t.S.left⁻¹ u) with
  | none =>
    have : V.visited r (e (t.S.left⁻¹ u)).val = false := by
      cases h : V.visited r (e (t.S.left⁻¹ u)).val
      · rfl
      · have := (c.visited_iff' _).mp h; rw [hcs] at this; cases this
    simp only [this, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]; rfl
  | some xy =>
    have hv : V.visited r (e (t.S.left⁻¹ u)).val = true := (c.visited_iff' _).mpr (by rw [hcs]; rfl)
    simp only [hv, ↓reduceIte, Option.map_some, Option.getD_some]
    simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.legs,
      WBVisitKeys.leaveItem, RItem.sideCode]
    cases hr : WBVisitKeys.isRoot r (e (t.S.left⁻¹ u)).val
    · rw [(c.names_leaf _ xy hcs hr).2]
    · rw [← (c.names_root _ xy hcs hr).2]

/-- **A white corner after the visit**: the entering side, the old items without `κQ`, the leaving side. -/
theorem sector_new {u : Dt} (hw : t.black u = false) {rest : List RItem}
    (hrest : itemLegs (t.seg u) = readingLegs r.program nm rest)
    (hitems : ∀ it ∈ rest, it ∈ r.rtrees.flatMap RTree.ritems) :
    t'.seg u = (readingLegs r.program (visitNm r e nm pl V)
      (V.sectorX r (e u).val ++ rest.filter (fun it => it.key != V.kQ) ++ V.sectorY r (e u).val)).map Sum.inl := by
  rw [c.vf.seg u hw, OState.visSeg, readingLegs_cat, readingLegs_cat, List.map_append, List.map_append,
    c.sectorX_legs, c.sectorY_legs]
  congr 2
  have hc : ∀ it ∈ rest.filter (fun it => it.key != V.kQ), visitNm r e nm pl V it.key = nm it.key :=
    fun it hit => visitNm_old nm pl V (c.item_key_lt (hitems it (List.mem_filter.mp hit).1))
  rw [readingLegs_congr_keys r.program hc, c.core_legs hw hrest hitems]
  refine (visit_inl_itemLegs fun x hx => ?_).symm
  have hx' : x ∈ t.seg u := by
    rw [c.vf.segOld u hw]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  exact c.hu.seg_legs u hw x hx'

/-- **The entry of a dart of a white face after the visit** names the legs of the entry of the state after it. -/
theorem entry_new {w w' : Dt} (hw : t.black (t.S.right w') = false) {its : List RItem}
    (hold : t.deco.entry w w' = (readingLegs r.program nm its).map Sum.inl)
    (hstart : r.stretchItems (e (t.S.right w)).val <+: its)
    (hitems : ∀ it ∈ its, it ∈ r.rtrees.flatMap RTree.ritems) :
    t'.deco.entry w w' =
      (readingLegs r.program (visitNm r e nm pl V) (V.entry r (e w).val (e w').val its)).map Sum.inl := by
  have hS : t'.S = t.S := OState.S_of_base c.vf.base
  obtain ⟨rest, hrest⟩ := hstart
  have hseg : itemLegs (t.seg (t.S.right w')) = readingLegs r.program nm rest := by
    unfold Deco.entry at hold
    rw [← hrest, readingLegs_cat, List.map_append] at hold
    have hf : (t.deco.fringeLegs (t.deco.right w)).map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item) =
        (readingLegs r.program nm (r.stretchItems (e (t.S.right w)).val)).map
          (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item) := by
      rw [c.fringeLegs_old]; rfl
    rw [hf] at hold
    have := List.append_cancel_left hold
    show itemLegs (t.deco.seg (t.deco.right w')) = _
    rw [this, visit_itemLegs_inl]
  have hdrop : its.drop (r.stretchItems (r.graph.R (e w).val)).length = rest := by
    rw [c.R_enum, ← hrest, List.drop_left]
  unfold WBVisitKeys.entry
  rw [hdrop, c.R_enum, c.R_enum, readingLegs_cat, readingLegs_cat, readingLegs_cat]
  unfold Deco.entry
  show (t'.deco.fringeLegs (t'.S.right w)).map Sum.inl ++ t'.seg (t'.S.right w') = _
  rw [hS, c.fringeLegs_new, c.sector_new hw hseg (fun it hit => hitems it (by rw [← hrest]; simp [hit]))]
  simp [readingLegs_cat, List.append_assoc]

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
