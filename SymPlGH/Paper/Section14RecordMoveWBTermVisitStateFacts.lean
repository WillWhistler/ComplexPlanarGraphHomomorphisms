module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitStart
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsStage
public import SymPlGH.Paper.Section14RecordMoveClearVertexMarkTrees
public import SymPlGH.Paper.Section14RecordMoveWBClearCanonPassAt
public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFreeStages

/-!
# The unshaded bigon on records: the host visit read by names on the states (Theorem 14.10, `The diagram`)

The roots of the canonical cleaned state before the visit are no ghosts other than the empty COPY vertex
(`canon_roots_of_rootSafe`); the visit skipping the empty roots visits the root corner of `d`
(`visitNext_ne_dropRoots`); so the cleaning after the visit is the host visit, read by names, of the canonical cleaned
state before it (`wbVisitOut_visitFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

mutual
theorem CTree.clean_nil_of_gclean_ghost : ∀ {t : CTree}, t.NoGhostStrip → t.gclean.isGhost = true →
    t.clean = .copy .nil
  | .copy cs, hn, h => by
    have hcs : cs.gclean = .nil := by
      simp only [CTree.gclean] at h
      cases hc : cs.gclean with
      | nil => rfl
      | cons _ _ => rw [hc] at h; simp [CTree.isGhost] at h
    simp only [CTree.clean, CForest.clean_nil_of_gclean_nil hn hcs, CForest.collapse]
  | .strip W a b c, hn, h => by
    simp only [CTree.gclean, CTree.isGhost] at h
    have := CTree.clean_nil_of_gclean_ghost hn.2.2 h
    have h2 : c.clean.isEmptyCopy = false := hn.2.1
    rw [this] at h2
    exact absurd h2 (by simp [CTree.isEmptyCopy])
  | .decoder _ _, _, h => by simp [CTree.gclean, CTree.isGhost] at h
  | .leaf _, _, h => by simp [CTree.gclean, CTree.isGhost] at h

theorem CForest.clean_nil_of_gclean_nil : ∀ {cs : CForest}, cs.NoGhostStripF → cs.gclean = .nil → cs.clean = .nil
  | .nil, _, _ => rfl
  | .cons t rest, hn, h => by
    simp only [CForest.gclean] at h
    split at h
    · rename_i hg
      have ht := CTree.clean_nil_of_gclean_ghost hn.1 hg
      simp only [CForest.clean, ht, CTree.isEmptyCopy, ↓reduceIte]
      exact CForest.clean_nil_of_gclean_nil hn.2 h
    · cases h
end

/-- **A safe root tree with its ghosts removed is a ghost only as the empty COPY vertex.** -/
theorem CTree.gclean_ghost_of_rootSafe {t : CTree} (hs : t.RootSafe) (h : t.gclean.isGhost = true) :
    t.gclean = .copy .nil := by
  rcases hs with hs | hs
  · cases t with
    | copy cs =>
      simp only [CTree.gclean] at h ⊢
      cases hc : cs.gclean with
      | nil => rfl
      | cons _ _ => rw [hc] at h; simp [CTree.isGhost] at h
    | strip W a b c =>
      simp only [CTree.gclean, CTree.isGhost] at h
      have := CTree.clean_nil_of_gclean_ghost hs.2.2 h
      have h2 : c.clean.isEmptyCopy = false := hs.2.1
      rw [this] at h2
      exact absurd h2 (by simp [CTree.isEmptyCopy])
    | decoder _ _ => simp [CTree.gclean, CTree.isGhost] at h
    | leaf _ => simp [CTree.gclean, CTree.isGhost] at h
  · cases t with
    | copy cs =>
      simp only [CTree.gclean] at h ⊢
      cases hc : cs.gclean with
      | nil => rfl
      | cons _ _ => rw [hc] at h; simp [CTree.isGhost] at h
    | strip _ _ _ _ => exact hs.elim
    | decoder _ _ => exact hs.elim
    | leaf _ => exact hs.elim

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The roots of the canonical cleaned state are no ghosts other than the empty COPY vertex**, when the roots of the
strip are safe. -/
theorem canon_roots_of_rootSafe (Kt : OpenKit) {s : OState D} (h : ∀ v ∈ s.strip.verts, v.tree.RootSafe) :
    ∀ v ∈ (s.canon Kt).verts, v.tree.isGhost = true → v.tree = .copy .nil := by
  intro v hv hg
  have hv' : v ∈ s.strip.verts.map fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D) := hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
  exact CTree.gclean_ghost_of_rootSafe (h u hu) hg

section Ne

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {s : OState D} {d : D}

/-- **The visit skipping the empty roots visits the root corner of `d`**, across the edge of `right d`, a dart of
the host. -/
theorem visitNext_csd_dropRoots (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (h : WBAt s d)
    {dsx dsy : List D} {psx psQ : StripStack} {restx resty : List CTree}
    (hx : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈
        s.verts)
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈
        s.verts)
    (hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false) {ds₀ : List D}
    (hp : s.pieces = [.face ds₀]) :
    s.S.right d ∈ (s.wbVisitPlan d dsy psQ resty).L ∧
      ∃ xy, ((s.wbVisitPlan d dsy psQ resty).canon.dropRoots (s.canon Kt)).csd d = some xy := by
  have vfA := OState.visitNext_canonFacts inv hsup h hy hfr hp
  have huc : UInv Kt letters decs PM (s.canon Kt) := uinv_canon (OState.uinv_strip inv hsup hp) hp
  have hS : (s.canon Kt).S = s.S := rfl
  have hhead := vfA.head_eq
  have hq : (s.wbVisitPlan d dsy psQ resty).canon.q = s.S.left⁻¹ (s.S.right d) := rfl
  rw [hq, hS, WBAt.left_left_inv] at hhead
  have hL : (s.wbVisitPlan d dsy psQ resty).canon.L = (s.wbVisitPlan d dsy psQ resty).L := rfl
  have hrd : s.S.right d ∈ (s.wbVisitPlan d dsy psQ resty).L := by
    rw [← hL]; exact List.mem_of_mem_head? hhead
  have hld : s.S.left d ∈ (s.wbVisitPlan d dsy psQ resty).L := by
    have := vfA.hostCycle.apply_mem (by rw [hL]; exact hrd)
    have hf : (facePerm (s.canon Kt).S) (s.S.right d) = s.S.left d := by
      show s.S.left (s.S.right (s.S.right d)) = _
      rw [s.C.pairInvolutive]
    rw [hf] at this
    exact this
  have hdq : d ≠ (s.wbVisitPlan d dsy psQ resty).canon.q := by
    rw [hq]
    intro e
    have := congrArg s.C.shore e
    rw [h.shore_kb, h.shoreL] at this
    exact absurd this (by decide)
  have hcs := (vfA.csd_some d).mpr ⟨by rw [hS, hL]; exact hld, hdq⟩
  -- the root of `d` is not empty
  have hne : (s.canon Kt).emptyRoot d = false := by
    by_contra hc
    rw [Bool.not_eq_false, OState.emptyRoot_iff] at hc
    obtain ⟨v, hv, hvr, hvt⟩ := hc
    have hxc : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, (CTree.stripMarks (.copy (CForest.ofList
        (SymPlGH.Decision.Even.Open.stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx)))).gclean⟩ :
          VRec D) ∈ (s.canon Kt).verts :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hx, rfl⟩, rfl⟩
    have heq := uinv_root_unique huc hv hxc hvr
    have hk := inv.cname_mark _ h.black_kz
    have hleaf : s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)) ∈ (CTree.stripMarks (.copy (CForest.ofList
        (SymPlGH.Decision.Even.Open.stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx)))).leaves := by
      refine CTree.mem_leaves_stripMarks_of_ne hk.1 hk.2 ?_
      simp [CTree.leaves, CForest.ofList, CForest.leaves, SymPlGH.Decision.Even.Open.leaves_stackOn]
    have hg := CTree.isGhost_gclean_of_leaf hleaf
    rw [heq] at hvt
    simp only at hvt
    rw [hvt] at hg
    exact absurd hg (by simp [CTree.isGhost])
  obtain ⟨xy, hxy⟩ := Option.isSome_iff_exists.mp hcs
  refine ⟨hrd, xy, ?_⟩
  show (if (s.canon Kt).emptyRoot d then none else _) = _
  rw [hne]; exact hxy

/-- **The visit skipping the empty roots is not empty.** -/
theorem visitNext_ne_dropRoots (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (h : WBAt s d)
    {dsx dsy : List D} {psx psQ : StripStack} {restx resty : List CTree}
    (hx : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈
        s.verts)
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈
        s.verts)
    (hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false) {ds₀ : List D}
    (hp : s.pieces = [.face ds₀]) :
    (s.canon Kt).visitList (s.wbVisitPlan d dsy psQ resty).L (s.wbVisitPlan d dsy psQ resty).fsd
      ((s.wbVisitPlan d dsy psQ resty).canon.dropRoots (s.canon Kt)).csd ≠ [] := by
  obtain ⟨hrd, xy, hdr⟩ := visitNext_csd_dropRoots inv hsup h hx hy hfr hp
  intro hnil
  have hmem : (HLeaf.corner ((s.canon Kt).cname d) ((s.canon Kt).C.shore d), xy) ∈
      (s.canon Kt).visitList (s.wbVisitPlan d dsy psQ resty).L (s.wbVisitPlan d dsy psQ resty).fsd
        ((s.wbVisitPlan d dsy psQ resty).canon.dropRoots (s.canon Kt)).csd := by
    unfold OState.visitList
    refine List.mem_flatMap.mpr ⟨s.S.right d, hrd, ?_⟩
    unfold OState.visitGroup
    refine List.mem_append_right _ ?_
    show _ ∈ ((((s.wbVisitPlan d dsy psQ resty).canon.dropRoots (s.canon Kt)).csd (s.S.right (s.S.right d))).map
      _).toList
    rw [s.C.pairInvolutive, hdr]
    simp only [Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq, HLeaf.corner.injEq, and_true]
    rw [show (s.canon Kt).S.right (s.S.right d) = d from s.C.pairInvolutive d]
    exact ⟨rfl, rfl⟩
  rw [hnil] at hmem
  exact absurd hmem List.not_mem_nil

end Ne

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The plan of the host visit after the vacuum step of a term**: the cleaned plan of `OState.visitNext`, skipping
the empty roots of the canonical cleaned state. -/
def wbVisitPlanOut (Kt : OpenKit) (vac : Letter → ℕ → ℂ) {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt)
    (c d : Dt) (τ : NFTerm) : VisitPlan Dt :=
  ((wbVacOut Kt vac st c d τ).1.wbVisitPlan d ((st.liftAt c).wbRecY d).1 (wbVacOut Kt vac st c d τ).2.1
    ((st.liftAt c).wbPartsY d).2.2).canon.dropRoots ((wbVacOut Kt vac st c d τ).1.canon Kt)

theorem wbVisitOut_eq {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (c d : Dt) (τ : NFTerm) :
    wbVisitOut Kt vac st c d τ = (wbVacOut Kt vac st c d τ).1.visitNext d ((st.liftAt c).wbRecY d).1
      (wbVacOut Kt vac st c d τ).2.1 ((st.liftAt c).wbPartsY d).2.2 := rfl

/-- **The cleaning after the host visit is the host visit, read by names, of the canonical cleaned state before it**,
with the cleaned plan skipping the empty roots; the cleaning before the visit is similar to that canonical state, both
keep the unmarked invariant, and its roots are no ghosts other than the empty COPY vertex. -/
theorem wbVisitOut_visitFacts (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {ds : List Dt} {c d : Dt} {τ : NFTerm}
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d)
    (hexp : NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ]) :
    VisitFacts Kt.dim ((wbVacOut Kt vac st c d τ).1.canon Kt) ((wbVisitOut Kt vac st c d τ).strip.clean₃ Kt)
        (wbVisitPlanOut Kt vac st c d τ) ∧
      ((wbVacOut Kt vac st c d τ).1.strip.clean₃ Kt).Similar Kt.dim ((wbVacOut Kt vac st c d τ).1.canon Kt) ∧
      UInv Kt letters decs PM ((wbVacOut Kt vac st c d τ).1.canon Kt) ∧
      UInv Kt letters decs PM ((wbVisitOut Kt vac st c d τ).strip.clean₃ Kt) ∧
      (∀ v ∈ ((wbVacOut Kt vac st c d τ).1.canon Kt).verts, v.tree.isGhost = true → v.tree = .copy .nil) ∧
      (wbVacOut Kt vac st c d τ).1.base = (st.liftAt c).base ∧
      (wbVacOut Kt vac st c d τ).1.cname = (st.liftAt c).cname ∧
      ((wbVisitPlanOut Kt vac st c d τ).csd d).isSome = true := by
  obtain ⟨hoS, hbS, hcS, hfS, hblS, hW, hy, hx, -⟩ := wbVacOut_start (K := K) laws wl hu hcl hp spot hoi h hexp
  set s := (wbVacOut Kt vac st c d τ).1 with hsdef
  have hS : s.S = (st.liftAt c).S := OState.S_of_base hbS
  rw [← hS, ← hcS] at hy hx
  obtain ⟨dsc, hpc⟩ := wbClear_pieces Kt (st := st.liftAt c) d (show (st.liftAt c).pieces = [.face ds] from hp)
  have hps : s.pieces = [.face dsc] := (wbVacOut_pieces st c d τ).trans hpc
  have hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false := by
    rw [hblS, hfS]; exact wbClear_fringes_ghostFree hu hp spot hoi h hcl
  have hroot := canon_roots_of_rootSafe Kt (wbVacOut_strip_rootSafe (vac := vac) laws hu hcl hp spot h τ)
  have hne := visitNext_ne_dropRoots hoS.inv hoS.supply hW hx hy hfr hps
  have vf := OState.visitNext_clean₃Facts hoS.inv hoS.supply hW hy hfr hps hroot hne
  have huS : UInv Kt letters decs PM s.strip := OState.uinv_strip hoS.inv hoS.supply hps
  have dat := OState.visitNext_data hoS.inv hoS.supply hW hy
  have hX : UInv Kt letters decs PM (s.visitNext d ((st.liftAt c).wbRecY d).1 (wbVacOut Kt vac st c d τ).2.1
      ((st.liftAt c).wbPartsY d).2.2).strip :=
    OState.uinv_strip ((hoS.inv.hostFrom _).visitHost dat) hoS.supply hps
  refine ⟨vf, wbVacOut_clean₃_similar_canon laws hu hcl hp spot h τ huS hps, uinv_canon huS hps,
    uinv_clean₃' hX hps, hroot, hbS, hcS, ?_⟩
  obtain ⟨-, xy, hxy⟩ := visitNext_csd_dropRoots hoS.inv hoS.supply hW hx hy hfr hps
  show ((((wbVacOut Kt vac st c d τ).1.wbVisitPlan d ((st.liftAt c).wbRecY d).1 (wbVacOut Kt vac st c d τ).2.1
    ((st.liftAt c).wbPartsY d).2.2).canon.dropRoots ((wbVacOut Kt vac st c d τ).1.canon Kt)).csd d).isSome = true
  rw [hxy]; rfl

end SymPlGH.Paper.Section14Record
