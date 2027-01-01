module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCanonChains
public import SymPlGH.Paper.Section14RecordMoveWBClearCanonPassMaps
public import SymPlGH.Paper.Section14RecordMoveWBClearReorder
public import SymPlGH.Paper.Section14RecordMoveWBStagesFields

/-!
# The state cleared at a vertex rooted at its corner, without marks in its tree (proof of Theorem 14.10, `Clearing`)

A marked state whose vertex `⟨x, ds, T⟩` is rooted at the black corner `x`, its tree without marks and ghosts, the
fringes along its black faces without ghosts: the root tree made bare (`OState.bigonRootNext`) and its grafts moved
into the host (`OState.graftOutNext`). This file collects the records, the fringes, the white corners and the ghosts
of the states on the way and of their canonical cleaned states.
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

/-- **A vertex cleared at its root corner, without marks in its tree** (the hypotheses of the plain case). -/
structure PlainClear (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ)
    (X : OState Dt) (x : Dt) (ds : List Dt) (T : CTree) (blk : StripStack → List ℕ → List (List ℕ × List ℕ))
    (gs rest : List CTree) : Prop where
  inv : StateInv Kt letters decs PM X
  mem : (⟨x, ds, T⟩ : VRec Dt) ∈ X.verts
  m₁ : markOne ∉ T.leaves
  m₂ : markTwo ∉ T.leaves
  noGhost : T.hasGhost = false
  notGhost : T.isGhost = false
  hfr : ∀ e ∈ X.blacks.flatten, (X.fringes e).any fringeHasGhost = false
  fresh : BlockFresh X.ltr X.rootBareAvoid blk
  parts : (T.pushNF blk [] []).1 = gs ++ rest
  leafless : ∀ g ∈ gs, g.leaves = []
  restHead : ∀ c ∈ rest.head?, c.leaves ≠ []

namespace PlainClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : PlainClear Kt letters decs PM X x ds T blk gs rest)
include P

/-- The records before the vertex. -/
abbrev pre (_P : PlainClear Kt letters decs PM X x ds T blk gs rest) : List (VRec Dt) :=
  (listSplit X.verts ⟨x, ds, T⟩).1

/-- The records after the vertex. -/
abbrev post (_P : PlainClear Kt letters decs PM X x ds T blk gs rest) : List (VRec Dt) :=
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

omit P in
theorem hasGhost_ofList : ∀ L : List CTree, (∀ c ∈ L, c.isGhost = false ∧ c.hasGhost = false) →
    (CTree.copy (CForest.ofList L)).hasGhost = false
  | [], _ => rfl
  | c :: L, h => by
    have ih := hasGhost_ofList L fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    simp only [CForest.ofList, CTree.hasGhost, CForest.hasGhost] at ih ⊢
    rw [(h c List.mem_cons_self).1, (h c List.mem_cons_self).2, ih]
    rfl

theorem rest_noGhost : (CTree.copy (CForest.ofList rest)).hasGhost = false :=
  hasGhost_ofList rest fun c hc => P.chains_noGhost c (List.mem_append_right _ hc)

theorem rest_stripMarks : (CTree.copy (CForest.ofList rest)).stripMarks = CTree.copy (CForest.ofList rest) := by
  have hsub : ∀ k ∈ (CTree.copy (CForest.ofList rest)).leaves, k ∈ T.leaves := by
    intro k hk
    simp only [CTree.leaves, CForest.leaves_ofList] at hk
    obtain ⟨c, hc, hk⟩ := List.mem_flatMap.mp hk
    exact P.chains_leaves c (List.mem_append_right _ hc) k hk
  exact CTree.stripMarks_of_not (fun h => P.m₁ (hsub _ h)) (fun h => P.m₂ (hsub _ h))

theorem T_stripMarks : T.stripMarks = T := CTree.stripMarks_of_not P.m₁ P.m₂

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

/-- **The ghosts are unchanged by the clearing**: those of the other trees. -/
theorem ghostList_eq : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ghostList =
    X.strip.ghostList := by
  unfold OState.ghostList
  have f₁ : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.blacks.flatten.flatMap fun e =>
      fringeGhosts (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.fringes e)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (fringeClean_of_none (P.hfrZ e he)).2
  have f₂ : (X.strip.blacks.flatten.flatMap fun e => fringeGhosts (X.strip.fringes e)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (fringeClean_of_none (P.hfr e he)).2
  rw [f₁, f₂]
  congr 1
  show ((((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).verts.map
      (fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt))).flatMap (fun v => v.tree.ghosts)) =
    (X.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).flatMap (fun v => v.tree.ghosts)
  rw [P.vertsZ, P.verts]
  simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, P.rest_stripMarks,
    P.T_stripMarks, (CTree.gclean_of_noGhost P.rest_noGhost).2, (CTree.gclean_of_noGhost P.noGhost).2]

theorem ghostLegsAll_eq : ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ghostLegsAll =
    X.strip.ghostLegsAll := by
  unfold OState.ghostLegsAll; rw [P.ghostList_eq]


theorem canonX_verts : (X.canon Kt).verts = P.pre.map VRec.canonTree ++ ⟨x, ds, T⟩ :: P.post.map VRec.canonTree := by
  show (X.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).map
    (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec Dt)) = _
  rw [P.verts]
  simp only [List.map_map, List.map_append, List.map_cons, Function.comp_def, P.T_stripMarks,
    (CTree.gclean_of_noGhost P.noGhost).1]
  rfl

theorem canonZ_verts : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).verts =
    P.pre.map VRec.canonTree ++ ⟨x, ds, .copy (CForest.ofList rest)⟩ :: P.post.map VRec.canonTree := by
  show (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).verts.map
    fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec Dt)).map
    (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec Dt)) = _
  rw [P.vertsZ]
  simp only [List.map_map, List.map_append, List.map_cons, Function.comp_def, P.rest_stripMarks,
    (CTree.gclean_of_noGhost P.rest_noGhost).1]
  rfl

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

theorem canonZ_seg (u : Dt) : (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).seg u =
    keepFilter X.strip.ghostLegsAll (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).seg u) := by
  show keepFilter ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ghostLegsAll _ = _
  rw [P.ghostLegsAll_eq]

end PlainClear

end SymPlGH.Paper.Section14Record
