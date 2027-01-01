module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCanonRootPlain
public import SymPlGH.Paper.Section14RecordMoveClearVertexMarkTrees

/-!
# The state cleared at a vertex rooted at its corner, its marks in its tree (proof of Theorem 14.10, `Clearing`)

A marked state whose vertex `⟨x, ds, T⟩` is rooted at the black corner `x`, its two marks adjacent children of one
COPY vertex of its tree (`MarkPairIn`), the tree otherwise without ghosts: the root tree made bare and its grafts moved
into the host. This file collects the records, the fringes, the white corners and the ghosts of the states on the way
and of their canonical cleaned states; the chains over the marks become the ghosts of the cleared state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **A vertex cleared at its root corner, its two marks adjacent children of one COPY vertex of its tree** (the
hypotheses of the hub-mark case). -/
structure HubClear (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ)
    (X : OState Dt) (x : Dt) (ds : List Dt) (T : CTree) (blk : StripStack → List ℕ → List (List ℕ × List ℕ))
    (gs rest : List CTree) : Prop where
  inv : StateInv Kt letters decs PM X
  mem : (⟨x, ds, T⟩ : VRec Dt) ∈ X.verts
  pair : MarkPairIn T
  restNM : ∀ c ∈ rest.head?, c.isMarkChain = false
  noGhost : T.hasGhost = false
  notGhost : T.isGhost = false
  hfr : ∀ e ∈ X.blacks.flatten, (X.fringes e).any fringeHasGhost = false
  fresh : BlockFresh X.ltr X.rootBareAvoid blk
  parts : (T.pushNF blk [] []).1 = gs ++ rest
  leafless : ∀ g ∈ gs, g.leaves = []
  restHead : ∀ c ∈ rest.head?, c.leaves ≠ []

theorem stackOn_substAt_cv (k : ℕ) (u : CTree) : ∀ (ps : StripStack) (t : CTree),
    (Decision.Even.Open.stackOn ps t).substAt k u = Decision.Even.Open.stackOn ps (t.substAt k u)
  | [], _ => rfl
  | x :: ps, t => by
    simp only [Decision.Even.Open.stackOn, CTree.substAt, stackOn_substAt_cv k u ps t]

theorem stackOn_stripMarks_cv (ps : StripStack) (t : CTree) :
    (Decision.Even.Open.stackOn ps t).stripMarks = Decision.Even.Open.stackOn ps t.stripMarks := by
  unfold CTree.stripMarks
  rw [stackOn_substAt_cv, stackOn_substAt_cv]

theorem stackOn_nil_gclean : ∀ ps : StripStack,
    (Decision.Even.Open.stackOn ps (.copy .nil)).gclean = Decision.Even.Open.stackOn ps (.copy .nil)
  | [] => rfl
  | x :: ps => by simp only [Decision.Even.Open.stackOn, CTree.gclean, stackOn_nil_gclean ps]

theorem stackOn_nil_isGhost : ∀ ps : StripStack, (Decision.Even.Open.stackOn ps (.copy .nil)).isGhost = true
  | [] => rfl
  | x :: ps => by simp only [Decision.Even.Open.stackOn, CTree.isGhost, stackOn_nil_isGhost ps]

theorem stackOn_nil_ghosts : ∀ ps : StripStack, (Decision.Even.Open.stackOn ps (.copy .nil)).ghosts = []
  | [] => rfl
  | x :: ps => by simp only [Decision.Even.Open.stackOn, CTree.ghosts, stackOn_nil_ghosts ps]

theorem noMarks_of_not_markChain {c : CTree} (h : c.isMarkChain = false) : c.NoMarks := by
  simp only [CTree.isMarkChain, List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or] at h
  exact ⟨fun hm => (h _ hm).1 rfl, fun hm => (h _ hm).2 rfl⟩

theorem cleanL_map_strip : ∀ {L : List CTree},
    (∀ c ∈ L, c.isMarkChain = false → c.isGhost = false ∧ c.hasGhost = false ∧ c.NoMarks) →
    (∀ c ∈ L, c.isMarkChain = true →
      ∃ (s : StripStack) (m : ℕ), c = Decision.Even.Open.stackOn s (.leaf m) ∧ (m = markOne ∨ m = markTwo)) →
    cleanL (L.map CTree.stripMarks) = L.filter (fun c => !c.isMarkChain) ∧
      ghostL (L.map CTree.stripMarks) = (L.filter CTree.isMarkChain).map CTree.stripMarks
  | [], _, _ => ⟨rfl, rfl⟩
  | c :: L, h₁, h₂ => by
    obtain ⟨ih₁, ih₂⟩ := cleanL_map_strip (L := L) (fun c' hc' => h₁ c' (List.mem_cons_of_mem _ hc'))
      (fun c' hc' => h₂ c' (List.mem_cons_of_mem _ hc'))
    cases hm : c.isMarkChain with
    | false =>
      obtain ⟨hg, hh, hn⟩ := h₁ c List.mem_cons_self hm
      have hs : c.stripMarks = c := hn.stripMarks
      have hc := CTree.gclean_of_noGhost hh
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, cleanL, List.filterMap_cons, hs, hc.1, hg, Bool.false_eq_true, ↓reduceIte,
          List.filter_cons, hm, Bool.not_false]
        exact congrArg _ ih₁
      · simp only [List.map_cons, ghostL, List.flatMap_cons, hs, hc.1, hc.2, hg, Bool.false_eq_true, ↓reduceIte,
          List.append_nil, List.nil_append, List.filter_cons, hm]
        exact ih₂
    | true =>
      obtain ⟨ps, m, rfl, hm'⟩ := h₂ c List.mem_cons_self hm
      have hs : (Decision.Even.Open.stackOn ps (.leaf m)).stripMarks = Decision.Even.Open.stackOn ps (.copy .nil) := by
        rw [stackOn_stripMarks_cv, CTree.stripMarks_leaf_mark hm']
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, cleanL, List.filterMap_cons, hs, stackOn_nil_gclean, stackOn_nil_isGhost,
          ↓reduceIte, List.filter_cons, hm, Bool.not_true, Bool.false_eq_true]
        exact ih₁
      · simp only [List.map_cons, ghostL, List.flatMap_cons, hs, stackOn_nil_gclean, stackOn_nil_isGhost,
          stackOn_nil_ghosts, ↓reduceIte, List.nil_append, List.filter_cons, hm, List.map_cons, List.cons_append]
        exact congrArg _ ih₂

namespace HubClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : HubClear Kt letters decs PM X x ds T blk gs rest)
include P

abbrev pre (_P : HubClear Kt letters decs PM X x ds T blk gs rest) : List (VRec Dt) :=
  (listSplit X.verts ⟨x, ds, T⟩).1

abbrev post (_P : HubClear Kt letters decs PM X x ds T blk gs rest) : List (VRec Dt) :=
  (listSplit X.verts ⟨x, ds, T⟩).2

theorem verts : X.verts = P.pre ++ ⟨x, ds, T⟩ :: P.post := listSplit_spec P.mem

theorem data : Pushes [] T (T.pushNF blk [] []).1 (T.pushNF blk [] []).2 ∧ CupsLetters X.ltr (T.pushNF blk [] []).2 ∧
    VertCupsData Kt letters decs X P.pre P.post x ds T (.copy (CForest.ofList (T.pushNF blk [] []).1))
      (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).1
      (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).2
      (cupPairs (T.pushNF blk [] []).2) ∧
    ∀ e, ∀ n ∈ intervalLegs (X.fringes e), n ∉ cupLegs (T.pushNF blk [] []).2 :=
  P.inv.rootBareNext_data P.fresh P.verts

theorem invY : StateInv Kt letters decs PM (X.bigonRootNext x ds T blk) := by
  rw [bigonRootNext_eq]; exact P.inv.vertCups P.data.2.2.1

theorem vertsY : (X.bigonRootNext x ds T blk).verts =
    P.pre ++ ⟨x, ds, .copy (CForest.ofList (gs ++ rest))⟩ :: P.post := by
  rw [bigonRootNext_eq, (vertCups_fields _ _ _ _ _ _ _ _).2.2.1, P.parts]

theorem split_y : listSplit (X.bigonRootNext x ds T blk).verts ⟨x, ds, .copy (CForest.ofList (gs ++ rest))⟩ =
    (P.pre, P.post) :=
  listSplit_eq (StateInv.verts_nodup' P.invY) P.vertsY

theorem graftData : GraftData (X.bigonRootNext x ds T blk) P.pre P.post x ds gs rest := ⟨P.vertsY, P.leafless⟩

theorem graftEq : (X.bigonRootNext x ds T blk).graftOutNext x ds gs rest =
    (X.bigonRootNext x ds T blk).graftOut P.pre P.post x ds gs rest := by
  rw [graftOutNext_eq, P.split_y]

theorem invZ : StateInv Kt letters decs PM ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest) := by
  rw [P.graftEq]; exact P.invY.graftOut P.graftData

theorem vertsZ : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).verts =
    P.pre ++ ⟨x, ds, .copy (CForest.ofList rest)⟩ :: P.post := by
  rw [P.graftEq]; rfl

theorem noNil : T.NoNil := CTree.noNil_of P.noGhost P.notGhost

theorem chains_noGhost : ∀ c ∈ gs ++ rest, c.isGhost = false ∧ c.hasGhost = false := by
  rw [← P.parts]; exact CTree.pushNF_noGhost blk [] [] P.noNil

theorem chains_leaves : ∀ c ∈ gs ++ rest, ∀ k ∈ c.leaves, k ∈ T.leaves := by
  intro c hc k hk
  have hl := VertCupsData.leaves P.inv P.data.2.2.1
  simp only [CTree.leaves, CForest.leaves_ofList, P.parts] at hl
  rw [← hl]
  exact List.mem_flatMap.mpr ⟨c, hc, hk⟩

theorem rest_noGhost : (CTree.copy (CForest.ofList rest)).hasGhost = false :=
  PlainClear.hasGhost_ofList rest fun c hc => P.chains_noGhost c (List.mem_append_right _ hc)

theorem fringesY : (X.bigonRootNext x ds T blk).fringes = X.fringes := by
  rw [bigonRootNext_eq]; rfl

theorem blacksZ : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).blacks = X.blacks := by
  rw [P.graftEq]; rw [bigonRootNext_eq]; rfl

theorem fringesZ : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).fringes =
    Function.update X.fringes (X.S.right x) (X.fringes (X.S.right x) ++ gs.map fun g => (X.C.shore x, g)) := by
  rw [P.graftEq]; rw [bigonRootNext_eq]; rfl

theorem hfrZ : ∀ e ∈ ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).blacks.flatten,
    (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).fringes e).any fringeHasGhost = false := by
  intro e he
  rw [P.blacksZ] at he
  rw [P.fringesZ]
  by_cases h : e = X.S.right x
  · subst h
    rw [Function.update_self]
    refine any_fringeHasGhost_append (P.hfr _ he) ?_
    rw [List.any_eq_false]
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨h₁, h₂⟩ := P.chains_noGhost g (List.mem_append_left _ hg)
    simp [fringeHasGhost, h₁, h₂]
  · rw [Function.update_of_ne h]; exact P.hfr e he

theorem canonX_fringes : (X.canon Kt).fringes = X.fringes := canon_fringes_of_noGhost P.hfr

theorem canonZ_fringes : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).fringes =
    Function.update X.fringes (X.S.right x) (X.fringes (X.S.right x) ++ gs.map fun g => (X.C.shore x, g)) := by
  rw [canon_fringes_of_noGhost P.hfrZ, P.fringesZ]

theorem canonX_seg (u : Dt) : (X.canon Kt).seg u = keepFilter X.strip.ghostLegsAll (X.seg u) := rfl

theorem segZ : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).seg =
    Function.update (fun e => if X.black e then X.seg e else
      (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).1 e)
      (X.S.left⁻¹ x) (((fun e => if X.black e then X.seg e else
      (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).1 e)
        (X.S.left⁻¹ x)).drop (gs.flatMap CTree.legs).length) := by
  rw [P.graftEq]; rw [bigonRootNext_eq]; rfl

theorem black_x : X.black x = true :=
  P.inv.records.rootBlack (x, ds) (List.mem_map.mpr ⟨_, P.mem, rfl⟩)

theorem cycle : IsCycleList X.S.left⁻¹ (x :: ds) :=
  P.inv.records.vertCycle (x, ds) (List.mem_map.mpr ⟨_, P.mem, rfl⟩)

theorem treeLegs_nodup : (X.verts.flatMap fun v => v.tree.legs).Nodup := by
  have h := P.inv.legs_obj.nodup_iff.mpr P.inv.legs_nodup
  unfold OState.objLegs at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).1

theorem ghost_not_cups {n : ℕ} (hg : n ∈ X.strip.ghostLegsAll) : n ∉ cupNames (cupPairs (T.pushNF blk [] []).2) :=
  P.data.2.2.1.fresh n (ghostLegs_legs P.inv P.hfr hg)

abbrev ci (_P : HubClear Kt letters decs PM X x ds T blk gs rest) : Dt → List Decision.Even.Open.Item :=
  (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).1

theorem ci_black {y : Dt} (hb : X.black y = true) : P.ci y = [Sum.inr (X.cname y)] := by
  show (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).1 y = _
  rw [(P.data.2.2.1.corners_off y (Or.inr hb)).1]
  simp [OState.cornerItems, hb]

theorem ci_off {y : Dt} (hy : y ∉ ds) : P.ci y = X.cornerItems y := (P.data.2.2.1.corners_off y (Or.inl hy)).1

theorem chains_wf : ∀ c ∈ gs ++ rest, c.WF (Kt.strand (X.C.shore x)) letters := by
  have h := P.data.2.2.1.tree_ok.1
  rw [P.parts] at h
  exact ofList_wf _ letters _ h

theorem chains_word : ∀ c ∈ gs ++ rest, c.word (Kt.strand (X.C.shore x)) = c.legs.map X.ltr := by
  have h := P.data.2.2.1.tree_ok.2.1
  rw [P.parts] at h
  exact ofList_split _ X.ltr _ (fun c hc => LegsOneEach.of_WF _ letters _ (P.chains_wf c hc)) h

theorem chains_good : ∀ c ∈ gs ++ rest, c.Good := by
  intro c hc
  refine CTree.good_of _ letters c (P.chains_wf c hc) ?_
  rw [← P.parts] at hc
  exact CTree.EndsLive.noNil (CTree.pushNF_ends blk T [] [] P.noNil c hc)

theorem pieces_canonZ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).pieces = X.pieces := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).pieces = _
  rw [P.graftEq, bigonRootNext_eq]; rfl

theorem base_canonZ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).base = (X.canon Kt).base := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).base = X.base
  rw [P.graftEq, bigonRootNext_eq]; rfl

theorem cname_canonZ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).cname = (X.canon Kt).cname := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).cname = X.cname
  rw [P.graftEq, bigonRootNext_eq]; rfl

theorem ltr_canonZ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).ltr = (X.canon Kt).ltr := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).ltr = X.ltr
  rw [P.graftEq, bigonRootNext_eq]; rfl

theorem corners_canonZ :
    (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).corners = (X.canon Kt).corners := by
  show ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).corners = X.corners
  rw [P.graftEq, bigonRootNext_eq]; rfl

theorem whites_canonX : (X.canon Kt).whites = X.whites.map fun w => ⟨w.ds, ghostCapMap (fun n => Kt.dim (X.ltr n).1)
    X.strip.ghostList (itemLegs (X.strip.deco.reading w.ds)) (itemLegs (X.strip.canonBase.deco.reading w.ds)) w.R⟩ :=
  rfl

theorem readingZ {L : List Dt} (hL : IsCycleList (facePerm X.S) L) :
    ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).deco.reading L =
      (X.bigonRootNext x ds T blk).deco.reading L := by
  rw [P.graftEq]
  exact P.graftData.reading P.invY (by rw [bigonRootNext_eq]; exact hL)

/-! ## The chains over the marks -/

theorem T_canon : T.stripMarks.gclean = T.dropMarks := (P.pair.stripMarks_gclean P.noGhost).1

theorem T_ghosts : ∀ g ∈ T.stripMarks.ghosts, g.legs = [] := (P.pair.stripMarks_gclean P.noGhost).2

theorem chains_mark : ∀ c ∈ gs ++ rest, c.isMarkChain = true →
    ∃ (s : StripStack) (m : ℕ), c = Decision.Even.Open.stackOn s (.leaf m) ∧ (m = markOne ∨ m = markTwo) := by
  intro c hc hm
  rw [← P.parts] at hc
  rcases P.data.1.chain_shape c hc with ⟨k, hk, hl⟩ | hl
  · refine ⟨c.chainStack, k, hk.eq_chainStack, ?_⟩
    simp only [CTree.isMarkChain, hl, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hm
    exact hm
  · simp [CTree.isMarkChain, hl] at hm

theorem gs_nonmark : ∀ g ∈ gs, g.isMarkChain = false := fun g hg => by
  simp [CTree.isMarkChain, P.leafless g hg]

theorem stripMarks_markChain {c : CTree} (hc : c ∈ gs ++ rest) (hm : c.isMarkChain = true) :
    ∃ s : StripStack, c = Decision.Even.Open.stackOn s (.leaf markOne) ∨ c = Decision.Even.Open.stackOn s (.leaf markTwo) := by
  obtain ⟨s, m, rfl, hm'⟩ := P.chains_mark c hc hm
  rcases hm' with rfl | rfl
  · exact ⟨s, .inl rfl⟩
  · exact ⟨s, .inr rfl⟩

theorem rest_strip : cleanL (rest.map CTree.stripMarks) = rest.filter (fun c => !c.isMarkChain) ∧
    ghostL (rest.map CTree.stripMarks) = (rest.filter CTree.isMarkChain).map CTree.stripMarks :=
  cleanL_map_strip (fun c hc hm => ⟨(P.chains_noGhost c (List.mem_append_right _ hc)).1,
      (P.chains_noGhost c (List.mem_append_right _ hc)).2, noMarks_of_not_markChain hm⟩)
    fun c hc hm => P.chains_mark c (List.mem_append_right _ hc) hm

/-- **The tree of the vertex after the clearing, cleaned**: the chains not over the marks; the chains over the marks,
with the marks made trivial, are its ghosts. -/
theorem rest_canon : (CTree.copy (CForest.ofList rest)).stripMarks.gclean =
      .copy (CForest.ofList (rest.filter fun c => !c.isMarkChain)) ∧
    (CTree.copy (CForest.ofList rest)).stripMarks.ghosts = (rest.filter CTree.isMarkChain).map CTree.stripMarks := by
  rw [stripMarks_copy, CForest.stripMarks_ofList]
  refine ⟨?_, ?_⟩
  · simp only [CTree.gclean, CForest.gclean_ofList_cv, P.rest_strip.1]
  · simp only [CTree.ghosts, CForest.ghosts_ofList_cv, P.rest_strip.2]

/-! ## The ghosts -/

/-- The ghosts of the records before the vertex. -/
abbrev gA (_P : HubClear Kt letters decs PM X x ds T blk gs rest) : List CTree :=
  (_P.pre.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).flatMap fun v => v.tree.ghosts

/-- The ghosts of the records after the vertex. -/
abbrev gB (_P : HubClear Kt letters decs PM X x ds T blk gs rest) : List CTree :=
  (_P.post.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).flatMap fun v => v.tree.ghosts

/-- The chains over the marks, the marks made trivial: the new ghosts. -/
abbrev gM (_P : HubClear Kt letters decs PM X x ds T blk gs rest) : List CTree :=
  (rest.filter CTree.isMarkChain).map CTree.stripMarks

theorem ghostList_X : X.strip.ghostList = P.gA ++ (T.stripMarks.ghosts ++ P.gB) := by
  unfold OState.ghostList
  have f₂ : (X.strip.blacks.flatten.flatMap fun e => fringeGhosts (X.strip.fringes e)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (fringeClean_of_none (P.hfr e he)).2
  rw [f₂, List.append_nil]
  show (X.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).flatMap (fun v => v.tree.ghosts) = _
  rw [P.verts]
  simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons]

theorem ghostList_Z : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ghostList =
    P.gA ++ (P.gM ++ P.gB) := by
  unfold OState.ghostList
  have f₁ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.blacks.flatten.flatMap fun e =>
      fringeGhosts (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.fringes e)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (fringeClean_of_none (P.hfrZ e he)).2
  rw [f₁, List.append_nil]
  show ((((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).verts.map
      (fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt))).flatMap (fun v => v.tree.ghosts)) = _
  rw [P.vertsZ]
  simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, P.rest_canon.2]

theorem gM_legs : P.gM.flatMap CTree.legs = ghostLegs (gs ++ rest) := by
  have hgs : gs.filter CTree.isMarkChain = [] := List.filter_eq_nil_iff.mpr fun g hg => by simp [P.gs_nonmark g hg]
  simp only [gM, ghostLegs, List.filter_append, hgs, List.nil_append, List.flatMap_map, CTree.legs_stripMarks]

theorem T_ghostLegs : T.stripMarks.ghosts.flatMap CTree.legs = [] :=
  List.flatMap_eq_nil_iff.mpr fun g hg => P.T_ghosts g hg

theorem ghostLegsAll_X : X.strip.ghostLegsAll = P.gA.flatMap CTree.legs ++ P.gB.flatMap CTree.legs := by
  unfold OState.ghostLegsAll
  rw [P.ghostList_X, List.flatMap_append, List.flatMap_append, P.T_ghostLegs, List.nil_append]

theorem ghostLegsAll_Z : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ghostLegsAll =
    P.gA.flatMap CTree.legs ++ (ghostLegs (gs ++ rest) ++ P.gB.flatMap CTree.legs) := by
  unfold OState.ghostLegsAll
  rw [P.ghostList_Z, List.flatMap_append, List.flatMap_append, P.gM_legs]

theorem ghost_not_T {n : ℕ} (hg : n ∈ X.strip.ghostLegsAll) : n ∉ T.legs := by
  intro hn
  obtain ⟨v, hv, hnv, hng⟩ := ghostLegs_tree P.hfr hg
  have e : v = ⟨x, ds, T⟩ := Decision.Even.Open.eq_of_mem_flatMap_nodup (fun v : VRec Dt => v.tree.legs)
    P.treeLegs_nodup hv P.mem hnv hn
  subst e
  rw [P.T_ghostLegs] at hng
  exact List.not_mem_nil hng

/-! ## The records of the canonical states -/

theorem canonX_verts : (X.canon Kt).verts =
    P.pre.map VRec.canonTree ++ ⟨x, ds, T.dropMarks⟩ :: P.post.map VRec.canonTree := by
  show (X.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).map
    (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec Dt)) = _
  rw [P.verts]
  simp only [List.map_map, List.map_append, List.map_cons, Function.comp_def, P.T_canon]
  rfl

theorem canonZ_verts : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).verts =
    P.pre.map VRec.canonTree ++
      ⟨x, ds, .copy (CForest.ofList (rest.filter fun c => !c.isMarkChain))⟩ :: P.post.map VRec.canonTree := by
  show (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).verts.map
    fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).map
    (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec Dt)) = _
  rw [P.vertsZ]
  simp only [List.map_map, List.map_append, List.map_cons, Function.comp_def, P.rest_canon.1]
  rfl

end HubClear

end SymPlGH.Paper.Section14Record
