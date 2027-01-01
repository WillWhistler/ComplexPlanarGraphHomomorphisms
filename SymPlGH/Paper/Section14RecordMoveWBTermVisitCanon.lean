module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonNames

/-!
# The canonical cleaned state across a host visit (proof of Theorem 14.10, `The diagram`)

A host visit (`OState.visitHost`, after the black faces are listed from the corner of the visit, `OState.hostFrom`) of
a marked state whose fringes hold no ghost: the canonical cleaned states before and after it are related as a host
visit of every corner read by names (`VisitFactsAll`), with the plan cleaned (`VisitPlan.canon`: the records with
their trees cleaned).
The ghosts of the state are ghosts of its trees, untouched by the visit (`visit_ghostList`); the sides of the visits
and of the stack are no ghost legs; so the white corners, the legs and the readings after the visit lose exactly the
ghost legs, and the capping of every region map at the ghosts commutes with the cups of the visit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The plan of a host visit with the trees of its records cleaned.** -/
def VisitPlan.canon (pl : VisitPlan D) : VisitPlan D :=
  { pl with pre := pl.pre.map VRec.canonTree, post := pl.post.map VRec.canonTree, T₀ := pl.T₀.stripMarks.gclean }

section Visit

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {s : OState D} (inv : StateInv Kt letters decs PM s) {x : D} {pl : VisitPlan D}
  (dat : VisitData (s.hostFrom x) pl)
  (hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false)

/-- The darts of the black faces listed from another dart are the darts of the black faces. -/
theorem hostFrom_mem_blacks (e : D) : e ∈ (s.hostFrom x).blacks.flatten ↔ e ∈ s.blacks.flatten := by
  show e ∈ (s.blacks.map fun L => L.rotate (turnTo x L)).flatten ↔ _
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, he⟩; exact ⟨L, hL, List.mem_rotate.mp he⟩
  · rintro ⟨L, hL, he⟩; exact ⟨_, ⟨L, hL, rfl⟩, List.mem_rotate.mpr he⟩

include hfr in
/-- The fringes of the canonical state are those of the state. -/
theorem canon_fringes_of_noGhost : (s.canon Kt).fringes = s.fringes := by
  funext e
  show (if e ∈ s.blacks.flatten then fringeClean (s.fringes e) else s.fringes e) = s.fringes e
  split
  · rename_i he; exact (fringeClean_of_none (hfr e he)).1
  · rfl

include hfr in
/-- The fringes of the canonical state after the visit are the fringes replayed. -/
theorem canon_visit_fringes (e : D) :
    (((s.hostFrom x).visitHost pl).canon Kt).fringes e =
      replayFringes (stackWord pl.ps) (s.fringes e) (pl.fsd e) := by
  show (if e ∈ ((s.hostFrom x).visitHost pl).blacks.flatten then
    fringeClean (replayFringes (stackWord pl.ps) (s.fringes e) (pl.fsd e))
      else replayFringes (stackWord pl.ps) (s.fringes e) (pl.fsd e)) = _
  split
  · rename_i he
    exact (fringeClean_of_none (replayFringes_noGhost _ _ _ (hfr e ((hostFrom_mem_blacks e).mp he)))).1
  · rfl

include inv dat in
/-- The grafts of the visits at the corner leaves are clean, at names other than the marks. -/
theorem VisitData.leafVisits_clean (ds : List D) :
    ∀ p ∈ (s.hostFrom x).leafVisits (stackWord pl.ps) pl.csd ds,
      CleanGraft p.2 ∧ p.1 ≠ markOne ∧ p.1 ≠ markTwo := by
  intro p hp
  obtain ⟨d, -, hd⟩ := List.mem_filterMap.mp hp
  cases hc : pl.csd d with
  | none => rw [hc] at hd; exact absurd hd (by simp)
  | some xy =>
      rw [hc] at hd
      simp only [Option.map_some, Option.some.injEq] at hd
      subst hd
      have hL := (dat.csd_on hc).1
      have hb : s.black d = true :=
        ((inv.hostFrom x).records.blackCycle pl.L dat.host).2 _ hL
      have hk := inv.cname_mark d hb
      exact ⟨visitStrip_clean _ _ _ hk.1 hk.2, hk.1, hk.2⟩

include inv dat hfr in
/-- **The ghosts are unchanged by the visit**: ghosts of the trees only. -/
theorem visit_ghostList : ((s.hostFrom x).visitHost pl).strip.ghostList = s.strip.ghostList := by
  have inv₁ := inv.hostFrom x
  have hq := inv.cname_mark pl.q dat.blackQ
  have hσ := dat.leafVisits_clean inv
  unfold OState.ghostList
  have f₁ : (((s.hostFrom x).visitHost pl).strip.blacks.flatten.flatMap fun e =>
      fringeGhosts (((s.hostFrom x).visitHost pl).strip.fringes e)) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun e he => ?_
    exact (fringeClean_of_none (replayFringes_noGhost _ _ _ (hfr e ((hostFrom_mem_blacks e).mp he)))).2
  have f₂ : (s.strip.blacks.flatten.flatMap fun e => fringeGhosts (s.strip.fringes e)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (fringeClean_of_none (hfr e he)).2
  rw [f₁, f₂]
  congr 1
  show (((pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀⟩ :: pl.post).map fun v =>
      (⟨v.root, v.ds, (s.hostFrom x).visTree (stackWord pl.ps) pl.csd v⟩ : VRec D)).map
      (fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D))).flatMap (fun v => v.tree.ghosts) =
    (s.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).flatMap (fun v => v.tree.ghosts)
  have hv : s.verts = pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀.substAt (s.cname pl.q)
      (stackOn pl.ps (.leaf (s.cname pl.q)))⟩ :: pl.post := dat.verts
  have hvis : ∀ v : VRec D, CTree.ghosts (CTree.stripMarks ((s.hostFrom x).visTree (stackWord pl.ps) pl.csd v)) =
      v.tree.stripMarks.ghosts := fun v => by
    unfold OState.visTree
    rw [rootVisit_stripMarks, rootVisit_ghosts,
      CTree.stripMarks_substMany _ _ (fun p hp => (hσ v.ds p hp).1) (fun p hp => (hσ v.ds p hp).2),
      CTree.ghosts_substMany _ _ (fun p hp => (hσ v.ds p hp).1)]
  rw [hv]
  simp only [List.map_map, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
    List.flatMap_map, Function.comp_def, hvis]
  rw [CTree.canon_ghosts_substAt _ _ hq.1 hq.2 (stackOn_leaf_clean pl.ps hq.1 hq.2)]

include hfr in
/-- **The ghost legs are legs of the trees.** -/
theorem ghostLegs_tree {n : ℕ} (hn : n ∈ s.strip.ghostLegsAll) :
    ∃ v ∈ s.verts, n ∈ v.tree.legs ∧ n ∈ v.tree.stripMarks.ghosts.flatMap CTree.legs := by
  unfold OState.ghostLegsAll OState.ghostList at hn
  have f₂ : (s.strip.blacks.flatten.flatMap fun e => fringeGhosts (s.strip.fringes e)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (fringeClean_of_none (hfr e he)).2
  rw [f₂, List.append_nil] at hn
  obtain ⟨g, hg, hng⟩ := List.mem_flatMap.mp hn
  obtain ⟨v, hv, hgv⟩ := List.mem_flatMap.mp hg
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  have h₁ : n ∈ (CTree.stripMarks u.tree).legs :=
    (ghosts_subperm_legs _).subset (List.mem_flatMap.mpr ⟨g, hgv, hng⟩)
  rw [CTree.legs_stripMarks] at h₁
  exact ⟨u, hu, h₁, List.mem_flatMap.mpr ⟨g, hgv, hng⟩⟩

include inv hfr in
theorem ghostLegs_legs {n : ℕ} (hn : n ∈ s.strip.ghostLegsAll) : n ∈ s.legs := by
  obtain ⟨v, hv, h, -⟩ := ghostLegs_tree hfr hn
  exact inv.tree_legs hv n h

include inv dat hfr in
/-- **The sides of the stack are no ghost legs.** -/
theorem stack_not_ghostLegs {n : ℕ} (hn : n ∈ stackFirst pl.ps ∨ n ∈ stackSecond pl.ps) :
    n ∉ s.strip.ghostLegsAll := by
  have inv₁ := inv.hostFrom x
  intro hg
  obtain ⟨v, hv, hnv, hng⟩ := ghostLegs_tree hfr hg
  have hc := dat.stack_legs_count inv₁ n
  have hmem := dat.mem_rec
  change (⟨pl.vQ, pl.dsQ, pl.T₀.substAt (s.cname pl.q) (stackOn pl.ps (.leaf (s.cname pl.q)))⟩ : VRec D) ∈
    s.verts at hmem
  have hpos : n ∈ (pl.T₀.substAt (s.cname pl.q) (stackOn pl.ps (.leaf (s.cname pl.q)))).legs := by
    refine List.count_pos_iff.mp ?_
    change (pl.T₀.substAt (s.cname pl.q) (stackOn pl.ps (.leaf (s.cname pl.q)))).legs.count n = _ at hc
    rcases hn with hn | hn
    · have := List.count_pos_iff.mpr hn; omega
    · have := List.count_pos_iff.mpr hn; omega
  have e := inv.tree_leg_unique hv hmem hnv hpos
  subst e
  have hq := inv.cname_mark pl.q dat.blackQ
  have hng' : n ∈ pl.T₀.legs := by
    rw [CTree.canon_ghosts_substAt _ _ hq.1 hq.2 (stackOn_leaf_clean pl.ps hq.1 hq.2)] at hng
    have := (ghosts_subperm_legs _).subset hng
    rwa [CTree.legs_stripMarks] at this
  have nd : (pl.T₀.substAt (s.cname pl.q) (stackOn pl.ps (.leaf (s.cname pl.q)))).legs.Nodup := by
    have h := inv.objLegs_nodup
    unfold OState.objLegs at h
    exact (List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp h).1).1).1 _ hmem
  have h1 := List.nodup_iff_count_le_one.mp nd n
  change (pl.T₀.substAt (s.cname pl.q) (stackOn pl.ps (.leaf (s.cname pl.q)))).legs.count n = _ at hc
  have h2 := List.count_pos_iff.mpr hng'
  rcases hn with hn | hn
  · have := List.count_pos_iff.mpr hn; omega
  · have := List.count_pos_iff.mpr hn; omega

include dat in
/-- **The sides of the visits are new names or sides of the stack.** -/
theorem VisitData.sides_new : ∀ h ∈ (s.hostFrom x).visitList pl.L pl.fsd pl.csd, ∀ m, m ∈ h.2.1 ∨ m ∈ h.2.2 →
    m ∈ visitLegs (visitNames ((s.hostFrom x).visitList pl.L pl.fsd pl.csd)) ∨
      m ∈ stackFirst pl.ps ∨ m ∈ stackSecond pl.ps := by
  intro h hh m hm
  rcases hm with hm | hm
  · obtain ⟨h₀, hs', e, hf⟩ := dat.head_first
    rw [e] at hh ⊢
    rcases List.mem_cons.mp hh with rfl | hh'
    · rw [hf] at hm; exact Or.inr (Or.inl hm)
    · exact Or.inl (mem_visitLegs_tail h₀ hs' h hh' m hm)
  · have hsplit := List.dropLast_concat_getLast dat.ne
    rw [← hsplit] at hh
    rcases List.mem_append.mp hh with hh' | hh'
    · exact Or.inl (mem_visitLegs_init _ h hh' m hm)
    · rw [List.mem_singleton.mp hh', dat.last_second] at hm
      exact Or.inr (Or.inr hm)

include inv dat hfr in
/-- **The sides of the visits are no ghost legs.** -/
theorem VisitData.sides_not_ghostLegs {h : HLeaf × (List ℕ × List ℕ)}
    (hh : h ∈ (s.hostFrom x).visitList pl.L pl.fsd pl.csd) {m : ℕ} (hm : m ∈ h.2.1 ∨ m ∈ h.2.2) :
    m ∉ s.strip.ghostLegsAll := by
  rcases dat.sides_new h hh m hm with h' | h'
  · exact fun hg => dat.fresh m h' (ghostLegs_legs inv hfr hg)
  · exact stack_not_ghostLegs inv dat hfr h'

include hfr in
/-- The visits of the host in the canonical state are those of the state. -/
theorem canon_visitList (L : List D) (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ)) :
    (s.canon Kt).visitList L fsd csd = (s.hostFrom x).visitList L fsd csd := by
  unfold OState.visitList OState.visitGroup
  rw [canon_fringes_of_noGhost hfr]
  rfl

include hfr in
/-- The cups of the faces in the canonical state are those of the state. -/
theorem canon_visFaceCups (L : List D) (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ))
    (Lw : List D) : (s.canon Kt).visFaceCups L fsd csd Lw = (s.hostFrom x).visFaceCups L fsd csd Lw := by
  unfold OState.visFaceCups OState.visCupsAt OState.junction
  rw [canon_fringes_of_noGhost hfr]
  rfl

/-- The items kept by the cleaning: no marks, no ghost legs. -/
def keepFilter (gl : List ℕ) (l : List Item) : List Item := (l.filter notMark).filter (ghostKeep gl)

theorem keepFilter_append (gl : List ℕ) (A B : List Item) :
    keepFilter gl (A ++ B) = keepFilter gl A ++ keepFilter gl B := by
  simp [keepFilter, List.filter_append]

theorem keepFilter_inl {gl a : List ℕ} (h : ∀ n ∈ a, n ∉ gl) : keepFilter gl (a.map Sum.inl) = a.map Sum.inl := by
  unfold keepFilter
  rw [filter_notMark_map_inl, ghostKeep_map_inl h]

include inv dat in
/-- A visited corner is visited in the list of the visits of the host. -/
theorem VisitData.corner_mem {d : D} {xy : List ℕ × List ℕ} (hc : pl.csd d = some xy) :
    (HLeaf.corner ((s.hostFrom x).cname d) ((s.hostFrom x).C.shore d), xy) ∈
      (s.hostFrom x).visitList pl.L pl.fsd pl.csd := by
  have hL := (dat.csd_on hc).1
  have hR : (s.hostFrom x).S.right d ∈ pl.L := by
    have := (dat.cycle (inv.hostFrom x)).inv_apply_mem hL
    rwa [show (facePerm (s.hostFrom x).S)⁻¹ ((s.hostFrom x).S.left d) = (s.hostFrom x).S.right d by
      rw [Equiv.Perm.inv_eq_iff_eq]
      show (s.hostFrom x).S.left d = (s.hostFrom x).S.left ((s.hostFrom x).S.right ((s.hostFrom x).S.right d))
      rw [(s.hostFrom x).C.pairInvolutive]] at this
  refine List.mem_flatMap.mpr ⟨_, hR, ?_⟩
  unfold OState.visitGroup
  refine List.mem_append_right _ ?_
  rw [(s.hostFrom x).C.pairInvolutive, hc]
  exact List.mem_singleton_self _

include inv dat hfr in
/-- The entering sides of the visits of the corners are no ghost legs. -/
theorem VisitData.visX_keep (u : D) :
    keepFilter s.strip.ghostLegsAll ((s.hostFrom x).visX pl.csd u) = (s.hostFrom x).visX pl.csd u := by
  unfold OState.visX
  refine keepFilter_inl fun n hn => ?_
  cases hc : pl.csd ((s.hostFrom x).S.left u) with
  | none => rw [hc] at hn; exact absurd hn List.not_mem_nil
  | some xy =>
      rw [hc] at hn
      exact dat.sides_not_ghostLegs inv hfr (dat.corner_mem inv hc) (Or.inl hn)

include inv dat hfr in
/-- The leaving sides of the visits of the corners are no ghost legs. -/
theorem VisitData.visY_keep (u : D) :
    keepFilter s.strip.ghostLegsAll ((s.hostFrom x).visY pl.csd u) = (s.hostFrom x).visY pl.csd u := by
  unfold OState.visY
  refine keepFilter_inl fun n hn => ?_
  cases hc : pl.csd ((s.hostFrom x).S.left⁻¹ u) with
  | none => rw [hc] at hn; exact absurd hn List.not_mem_nil
  | some xy =>
      rw [hc] at hn
      exact dat.sides_not_ghostLegs inv hfr (dat.corner_mem inv hc) (Or.inr hn)

include inv dat hfr in
/-- The sides of the stack in the white corners are no ghost legs. -/
theorem VisitData.stackX_keep (u : D) :
    keepFilter s.strip.ghostLegsAll ((s.hostFrom x).visX (stackVisit pl.q pl.ps) u) =
      (s.hostFrom x).visX (stackVisit pl.q pl.ps) u := by
  unfold OState.visX stackVisit
  refine keepFilter_inl fun n hn => ?_
  split at hn
  · exact stack_not_ghostLegs inv dat hfr (.inr hn)
  · exact absurd hn List.not_mem_nil

include inv dat hfr in
theorem VisitData.stackY_keep (u : D) :
    keepFilter s.strip.ghostLegsAll ((s.hostFrom x).visY (stackVisit pl.q pl.ps) u) =
      (s.hostFrom x).visY (stackVisit pl.q pl.ps) u := by
  unfold OState.visY stackVisit
  refine keepFilter_inl fun n hn => ?_
  split at hn
  · exact stack_not_ghostLegs inv dat hfr (.inl hn)
  · exact absurd hn List.not_mem_nil

include inv dat hfr in
/-- **The middles of the white corners of the canonical state** are the middles of the state, cleaned, and its
white corners read the sides of the stack around them. -/
theorem VisitData.canon_seg (u : D) :
    (s.canon Kt).visCore pl.q pl.ps u = keepFilter s.strip.ghostLegsAll ((s.hostFrom x).visCore pl.q pl.ps u) ∧
    (s.canon Kt).seg u = (s.canon Kt).visX (stackVisit pl.q pl.ps) u ++ (s.canon Kt).visCore pl.q pl.ps u ++
      (s.canon Kt).visY (stackVisit pl.q pl.ps) u := by
  have hold := dat.seg_old (inv.hostFrom x) u
  have hseg : (s.canon Kt).seg u = keepFilter s.strip.ghostLegsAll (s.seg u) := rfl
  have hs : (s.canon Kt).seg u = (s.hostFrom x).visX (stackVisit pl.q pl.ps) u ++
      keepFilter s.strip.ghostLegsAll ((s.hostFrom x).visCore pl.q pl.ps u) ++
      (s.hostFrom x).visY (stackVisit pl.q pl.ps) u := by
    rw [hseg]
    change keepFilter _ ((s.hostFrom x).seg u) = _
    rw [hold, keepFilter_append, keepFilter_append, dat.stackX_keep inv hfr, dat.stackY_keep inv hfr]
  have hC : (s.canon Kt).visCore pl.q pl.ps u =
      keepFilter s.strip.ghostLegsAll ((s.hostFrom x).visCore pl.q pl.ps u) := by
    show List.take (((s.canon Kt).seg u).length - ((s.hostFrom x).visX (stackVisit pl.q pl.ps) u).length -
        ((s.hostFrom x).visY (stackVisit pl.q pl.ps) u).length)
      (List.drop ((s.hostFrom x).visX (stackVisit pl.q pl.ps) u).length ((s.canon Kt).seg u)) = _
    rw [hs, List.append_assoc, List.drop_left]
    have : ((s.hostFrom x).visX (stackVisit pl.q pl.ps) u ++
        (keepFilter s.strip.ghostLegsAll ((s.hostFrom x).visCore pl.q pl.ps u) ++
          (s.hostFrom x).visY (stackVisit pl.q pl.ps) u)).length -
        ((s.hostFrom x).visX (stackVisit pl.q pl.ps) u).length - ((s.hostFrom x).visY (stackVisit pl.q pl.ps) u).length =
        (keepFilter s.strip.ghostLegsAll ((s.hostFrom x).visCore pl.q pl.ps u)).length := by simp
    rw [this, List.take_left]
  refine ⟨hC, ?_⟩
  rw [hC]
  exact hs

include inv dat hfr in
/-- **The white corners of the canonical state after the visit.** -/
theorem VisitData.canon_visit_seg (u : D) :
    (((s.hostFrom x).visitHost pl).canon Kt).seg u = (s.canon Kt).visSeg pl.q pl.ps pl.csd u := by
  have hG : ((s.hostFrom x).visitHost pl).strip.ghostLegsAll = s.strip.ghostLegsAll := by
    unfold OState.ghostLegsAll; rw [visit_ghostList inv dat hfr]
  show keepFilter ((s.hostFrom x).visitHost pl).strip.ghostLegsAll ((s.hostFrom x).visSeg pl.q pl.ps pl.csd u) = _
  rw [hG]
  unfold OState.visSeg
  rw [keepFilter_append, keepFilter_append, dat.visX_keep inv hfr, dat.visY_keep inv hfr,
    (dat.canon_seg inv hfr u).1]
  rfl

/-- The legs of replayed fringes: legs of the fringes, or sides of their visits. -/
theorem mem_replayFringes_legs (W : Word) {n : ℕ} : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    n ∈ (replayFringes W fs xys).flatMap (fun f => f.2.legs) →
      n ∈ fs.flatMap (fun f => f.2.legs) ∨ ∃ p ∈ fs.zip xys, n ∈ p.2.1 ∨ n ∈ p.2.2
  | [], _, h => by cases ‹List (List ℕ × List ℕ)› <;> simp [replayFringes] at h
  | f :: fs, [], h => by rw [replayFringes_nil] at h; exact Or.inl h
  | f :: fs, xy :: xys, h => by
      simp only [replayFringes, List.flatMap_cons, CTree.legs, List.mem_append, or_assoc] at h
      rcases h with h | h | h | h
      · exact Or.inr ⟨(f, xy), by simp, Or.inl h⟩
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨(f, xy), by simp, Or.inr h⟩
      · rcases mem_replayFringes_legs W fs xys h with h' | ⟨p, hp, hp'⟩
        · exact Or.inl (by simp [h'])
        · exact Or.inr ⟨p, by simp [hp], hp'⟩

include inv hfr in
/-- **The names read by a face of the canonical state**: the names read by the face, without the ghost legs. -/
theorem canon_reading_legs {L : List D} (hL : L ∈ s.whites.map (·.ds) ++ facePieces s.pieces) :
    itemLegs ((s.canon Kt).deco.reading L) =
      (itemLegs (s.deco.reading L)).filter fun n => !decide (n ∈ s.strip.ghostLegsAll) := by
  have e₁ : (s.canon Kt).deco.reading L = (s.strip.deco.dropSeg s.strip.ghostLegsAll).reading L :=
    Deco.reading_congr_seg (s.canon Kt).deco (s.strip.deco.dropSeg s.strip.ghostLegsAll) rfl
      (canon_fringes_of_noGhost (Kt := Kt) hfr) fun _ _ => rfl
  have hfl : ∀ w ∈ L, ∀ n ∈ s.strip.deco.fringeLegs (s.strip.deco.right w), n ∉ s.strip.ghostLegsAll := by
    intro w hw n hn hg
    obtain ⟨v, hv, hnv, -⟩ := ghostLegs_tree hfr hg
    exact inv.tree_leg_not_fringe hv hnv (inv.right_mem_blacks hL hw) hn
  rw [e₁, Deco.dropSeg_reading _ hfl, itemLegs_filter_ghostKeep, itemLegs_strip_reading]

include inv dat hfr in
/-- **The names read by a face of the canonical state after the visit**: the names read by the face after the
visit, without the ghost legs. -/
theorem canon_visit_reading_legs {L : List D} (hL : L ∈ s.whites.map (·.ds) ++ facePieces s.pieces) :
    itemLegs ((((s.hostFrom x).visitHost pl).canon Kt).deco.reading L) =
      (itemLegs (((s.hostFrom x).visit₁ pl).deco.reading L)).filter fun n => !decide (n ∈ s.strip.ghostLegsAll) := by
  have hG : ((s.hostFrom x).visitHost pl).strip.ghostLegsAll = s.strip.ghostLegsAll := by
    unfold OState.ghostLegsAll; rw [visit_ghostList inv dat hfr]
  have e₁ : (((s.hostFrom x).visitHost pl).canon Kt).deco.reading L =
      (((s.hostFrom x).visitHost pl).strip.deco.dropSeg ((s.hostFrom x).visitHost pl).strip.ghostLegsAll).reading L :=
    Deco.reading_congr_seg (((s.hostFrom x).visitHost pl).canon Kt).deco
      (((s.hostFrom x).visitHost pl).strip.deco.dropSeg ((s.hostFrom x).visitHost pl).strip.ghostLegsAll) rfl
      (funext fun e => canon_visit_fringes (Kt := Kt) hfr e) fun _ _ => rfl
  have hfl : ∀ w ∈ L, ∀ n ∈ ((s.hostFrom x).visitHost pl).strip.deco.fringeLegs
      (((s.hostFrom x).visitHost pl).strip.deco.right w), n ∉ ((s.hostFrom x).visitHost pl).strip.ghostLegsAll := by
    intro w hw n hn hg
    rw [hG] at hg
    change n ∈ (replayFringes (stackWord pl.ps) (s.fringes (s.S.right w)) (pl.fsd (s.S.right w))).flatMap
      (fun f => f.2.legs) at hn
    rcases mem_replayFringes_legs _ _ _ hn with h | ⟨p, hp, hp'⟩
    · obtain ⟨v, hv, hnv, -⟩ := ghostLegs_tree hfr hg
      exact inv.tree_leg_not_fringe hv hnv (inv.right_mem_blacks hL hw) h
    · by_cases he : s.S.right w ∈ pl.L
      · have hmem : (HLeaf.fringe p.1.1 p.1.2, p.2) ∈ (s.hostFrom x).visitList pl.L pl.fsd pl.csd := by
          refine List.mem_flatMap.mpr ⟨_, he, List.mem_append_left _ ?_⟩
          unfold fringeLeaves
          rw [List.zip_map_left]
          exact List.mem_map.mpr ⟨p, hp, rfl⟩
        exact dat.sides_not_ghostLegs inv hfr hmem hp' hg
      · rw [dat.fsd_off _ he, List.zip_nil_right] at hp
        exact absurd hp List.not_mem_nil
  rw [e₁, Deco.dropSeg_reading _ hfl, itemLegs_filter_ghostKeep, itemLegs_strip_reading, hG]
  rfl

include inv dat in
/-- **The names read by a face after the visit**: the old names and the names of the cups of the face. -/
theorem visit_reading_mem {L : List D} (hL : L ∈ s.whites.map (·.ds) ++ facePieces s.pieces) (n : ℕ) :
    n ∈ itemLegs (((s.hostFrom x).visit₁ pl).deco.reading L) ↔
      n ∈ itemLegs (s.deco.reading L) ∨ n ∈ cupNames ((s.hostFrom x).visFaceCups pl.L pl.fsd pl.csd L) := by
  have cyc : IsCycleList (facePerm (s.hostFrom x).S) L := (inv.white_face hL).1
  obtain ⟨g, Po, So, Pn, Sn, hg, eo, en, -, -, -, hc⟩ := dat.face_runs (inv.hostFrom x) cyc
  have hcs : (s.hostFrom x).visFaceCups pl.L pl.fsd pl.csd L =
      chainCups (fun w _ => (s.hostFrom x).visCupsAt pl.L pl.fsd pl.csd w) g L := by
    unfold OState.visFaceCups; rw [hg]
  have eo' : s.deco.reading L = Po ++ So := eo
  rw [en, eo', hcs]
  have := CupsIn.mem_itemLegs hc n
  simp only [itemLegs_append, List.mem_append] at this ⊢
  tauto

include inv dat hfr in
/-- **The names of the cups are no ghost legs.** -/
theorem cups_not_ghostLegs (Lw : List D) :
    ∀ n ∈ cupNames ((s.hostFrom x).visFaceCups pl.L pl.fsd pl.csd Lw), n ∉ s.strip.ghostLegsAll := by
  intro n hn hg
  obtain ⟨p, hp, hnp⟩ := List.mem_flatMap.mp hn
  have hall : n ∈ cupNames ((s.hostFrom x).visAllCups pl.L pl.fsd pl.csd) :=
    List.mem_flatMap.mpr ⟨p, OState.faceCups_sub _ _ _ _ _ p hp, hnp⟩
  rw [dat.cupNames_all (inv.hostFrom x)] at hall
  exact dat.fresh n hall (ghostLegs_legs inv hfr hg)

include inv dat hfr in
/-- **A white face across the visit**: its capped map after the visit, on the canonical reading, is its capped map
before the visit times the cups of the face. -/
theorem visit_canon_white {w : WRec D} (hw : w ∈ s.whites) (ℓ : ℕ → ℕ) :
    ghostCapMap (fun n => Kt.dim (s.ltr n).1) ((s.hostFrom x).visitHost pl).strip.ghostList
        (itemLegs (((s.hostFrom x).visitHost pl).strip.deco.reading w.ds))
        (itemLegs (((s.hostFrom x).visitHost pl).strip.canonBase.deco.reading w.ds))
        ((s.hostFrom x).visInner pl w.ds w.R)
        ((itemLegs ((((s.hostFrom x).visitHost pl).canon Kt).deco.reading w.ds)).map ℓ) =
      ghostCapMap (fun n => Kt.dim (s.ltr n).1) s.strip.ghostList (itemLegs (s.strip.deco.reading w.ds))
          (itemLegs (s.strip.canonBase.deco.reading w.ds)) w.R
          ((itemLegs ((s.canon Kt).deco.reading w.ds)).map ℓ) *
        joinsVal ((s.canon Kt).visFaceCups pl.L pl.fsd pl.csd w.ds) ℓ := by
  have hL : w.ds ∈ s.whites.map (·.ds) ++ facePieces s.pieces := List.mem_append_left _ (List.mem_map_of_mem hw)
  have hwH : w ∈ (s.hostFrom x).whites := by
    have := List.mem_map_of_mem (f := fun w : WRec D => w.rotate s.deco 0) hw
    rwa [WRec.rotate_zero] at this
  rw [visit_ghostList inv dat hfr, itemLegs_strip_reading, itemLegs_strip_reading, canon_visFaceCups hfr]
  unfold ghostCapMap
  refine ghostCapV_visit _ _ ((s.hostFrom x).visFaceCups pl.L pl.fsd pl.csd w.ds) w.R
    (fun n => visit_reading_mem inv dat hL n) (cups_not_ghostLegs inv dat hfr w.ds) (fun n hn hng => ?_)
    (fun n hn hng => ?_) (fun ℓ' => dat.inner_value (inv.hostFrom x) hwH ℓ' ℓ' fun _ _ => rfl) ℓ
  · show n ∈ itemLegs ((s.canon Kt).deco.reading w.ds)
    rw [canon_reading_legs inv hfr hL]
    exact List.mem_filter.mpr ⟨hn, by have h : n ∉ s.strip.ghostLegsAll := hng; simpa using h⟩
  · show n ∈ itemLegs ((((s.hostFrom x).visitHost pl).canon Kt).deco.reading w.ds)
    rw [canon_visit_reading_legs inv dat hfr hL]
    exact List.mem_filter.mpr ⟨hn, by have h : n ∉ s.strip.ghostLegsAll := hng; simpa using h⟩

include inv dat hfr in
/-- **The outer face across the visit**: the capped outer map after the visit, on the canonical reading, is the
capped outer map before the visit times the cups of the outer face. -/
theorem visit_canon_outer {ds₀ : List D} (hp : s.pieces = [.face ds₀]) (ℓ : ℕ → ℕ) :
    ghostCapMap (fun n => Kt.dim (s.ltr n).1) ((s.hostFrom x).visitHost pl).strip.ghostList
        (itemLegs ((s.hostFrom x).visitHost pl).strip.frame.outerReading)
        (itemLegs ((s.hostFrom x).visitHost pl).strip.canonBase.frame.outerReading)
        ((s.hostFrom x).visitHost pl).stripMap
        ((itemLegs (((s.hostFrom x).visitHost pl).canon Kt).frame.outerReading).map ℓ) =
      ghostCapMap (fun n => Kt.dim (s.ltr n).1) s.strip.ghostList (itemLegs s.strip.frame.outerReading)
          (itemLegs s.strip.canonBase.frame.outerReading) s.stripMap
          ((itemLegs (s.canon Kt).frame.outerReading).map ℓ) *
        joinsVal ((facePieces s.pieces).flatMap ((s.canon Kt).visFaceCups pl.L pl.fsd pl.csd)) ℓ := by
  have hds : ds₀ ∈ s.whites.map (·.ds) ++ facePieces s.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hfp : facePieces s.pieces = [ds₀] := by rw [hp]; rfl
  have hcs : (facePieces s.pieces).flatMap ((s.hostFrom x).visFaceCups pl.L pl.fsd pl.csd) =
      (s.hostFrom x).visFaceCups pl.L pl.fsd pl.csd ds₀ := by rw [hfp]; simp
  have mN' : ∀ n, n ∈ itemLegs ((s.hostFrom x).visitHost pl).strip.frame.outerReading ↔
      n ∈ itemLegs (((s.hostFrom x).visit₁ pl).deco.reading ds₀) := fun n => by
    rw [OState.strip_outerReading_legs (st := (s.hostFrom x).visitHost pl) hp, List.mem_rotate]
    rfl
  have mN : ∀ n, n ∈ itemLegs s.strip.frame.outerReading ↔ n ∈ itemLegs (s.deco.reading ds₀) := fun n => by
    rw [OState.strip_outerReading_legs hp, List.mem_rotate]
  have mC' : ∀ n, n ∈ itemLegs ((s.hostFrom x).visitHost pl).strip.canonBase.frame.outerReading ↔
      n ∈ itemLegs ((((s.hostFrom x).visitHost pl).canon Kt).deco.reading ds₀) := fun n => by
    rw [OState.outerReading_face (st := ((s.hostFrom x).visitHost pl).strip.canonBase) hp, mem_itemLegs_afterMark]
    rfl
  have mC : ∀ n, n ∈ itemLegs s.strip.canonBase.frame.outerReading ↔
      n ∈ itemLegs ((s.canon Kt).deco.reading ds₀) := fun n => by
    rw [OState.outerReading_face (st := s.strip.canonBase) hp, mem_itemLegs_afterMark]
    rfl
  rw [visit_ghostList inv dat hfr]
  have hcf : (facePieces s.pieces).flatMap ((s.canon Kt).visFaceCups pl.L pl.fsd pl.csd) =
      (facePieces s.pieces).flatMap ((s.hostFrom x).visFaceCups pl.L pl.fsd pl.csd) := by
    congr 1; funext L; exact canon_visFaceCups hfr _ _ _ L
  rw [hcf]
  unfold ghostCapMap
  refine ghostCapV_visit _ _ ((facePieces s.pieces).flatMap ((s.hostFrom x).visFaceCups pl.L pl.fsd pl.csd))
    s.stripMap (fun n => ?_) (fun n hn => ?_) (fun n hn hng => ?_) (fun n hn hng => ?_) (fun ℓ' => ?_) ℓ
  · rw [mN', mN, hcs]; exact visit_reading_mem inv dat hds n
  · rw [hcs] at hn; exact cups_not_ghostLegs inv dat hfr ds₀ n hn
  · rw [mC, canon_reading_legs inv hfr hds]
    exact List.mem_filter.mpr ⟨(mN n).mp hn, by have h : n ∉ s.strip.ghostLegsAll := hng; simpa using h⟩
  · rw [mC', canon_visit_reading_legs inv dat hfr hds]
    exact List.mem_filter.mpr ⟨(mN' n).mp hn, by have h : n ∉ s.strip.ghostLegsAll := hng; simpa using h⟩
  · rw [stripMap_names ((s.hostFrom x).visitHost pl) hp, stripMap_names s hp]
    exact dat.outer_value (inv.hostFrom x) ℓ' ℓ' fun _ _ => rfl

include inv dat hfr in
/-- **The legs of the canonical state after the visit**: the legs before it and the new names. -/
theorem visit_canon_legs :
    (((s.hostFrom x).visitHost pl).canon Kt).legs =
      (s.canon Kt).legs ++ visitLegs (visitNames ((s.canon Kt).visitList pl.L pl.fsd pl.csd)) := by
  have hG : ((s.hostFrom x).visitHost pl).strip.ghostLegsAll = s.strip.ghostLegsAll := by
    unfold OState.ghostLegsAll; rw [visit_ghostList inv dat hfr]
  rw [canon_visitList hfr]
  show (((s.legs ++ visitLegs (visitNames ((s.hostFrom x).visitList pl.L pl.fsd pl.csd))).filter
      fun n => !decide (n ∈ ((s.hostFrom x).visitHost pl).strip.ghostLegsAll))) =
    (s.legs.filter fun n => !decide (n ∈ s.strip.ghostLegsAll)) ++ _
  rw [hG, List.filter_append]
  congr 1
  refine List.filter_eq_self.mpr fun n hn => ?_
  have : n ∉ s.strip.ghostLegsAll := fun hg => dat.fresh n hn (ghostLegs_legs inv hfr hg)
  simpa using this

include inv dat in
/-- **The records of the canonical state after the visit.** -/
theorem visit_canon_verts :
    (((s.hostFrom x).visitHost pl).canon Kt).verts =
      (pl.canon.pre ++ ⟨pl.canon.vQ, pl.canon.dsQ, pl.canon.T₀⟩ :: pl.canon.post).map fun v =>
        (⟨v.root, v.ds, (s.canon Kt).visTree (stackWord pl.canon.ps) pl.canon.csd v⟩ : VRec D) := by
  have hσ := dat.leafVisits_clean inv
  have hpl : pl.canon.pre ++ ⟨pl.canon.vQ, pl.canon.dsQ, pl.canon.T₀⟩ :: pl.canon.post =
      (pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀⟩ :: pl.post).map VRec.canonTree := by
    simp [VisitPlan.canon, VRec.canonTree]
  rw [hpl, List.map_map]
  show (((pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀⟩ :: pl.post).map fun v =>
      (⟨v.root, v.ds, (s.hostFrom x).visTree (stackWord pl.ps) pl.csd v⟩ : VRec D)).map
      (fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D))).map
      (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D)) = _
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  show (⟨v.root, v.ds, (CTree.stripMarks ((s.hostFrom x).visTree (stackWord pl.ps) pl.csd v)).gclean⟩ : VRec D) =
    ⟨v.root, v.ds, (s.canon Kt).visTree (stackWord pl.ps) pl.csd v.canonTree⟩
  unfold OState.visTree
  rw [rootVisit_stripMarks, rootVisit_gclean,
    CTree.stripMarks_substMany _ _ (fun p hp => (hσ v.ds p hp).1) (fun p hp => (hσ v.ds p hp).2),
    CTree.gclean_substMany _ _ (fun p hp => (hσ v.ds p hp).1)]
  rfl

include inv dat in
/-- **The records of the canonical state before the visit.** -/
theorem visit_canon_verts_old :
    (s.canon Kt).verts = pl.canon.pre ++ ⟨pl.canon.vQ, pl.canon.dsQ, pl.canon.T₀.substAt ((s.canon Kt).cname pl.canon.q)
      (stackOn pl.canon.ps (.leaf ((s.canon Kt).cname pl.canon.q)))⟩ :: pl.canon.post := by
  have hq := inv.cname_mark pl.q dat.blackQ
  have hv : s.verts = pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀.substAt (s.cname pl.q)
      (stackOn pl.ps (.leaf (s.cname pl.q)))⟩ :: pl.post := dat.verts
  have hmid := CTree.canon_substAt pl.T₀ (stackOn pl.ps (.leaf (s.cname pl.q))) hq.1 hq.2
    (stackOn_leaf_clean pl.ps hq.1 hq.2)
  show (s.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).map
    (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D)) = _
  rw [hv]
  simp only [List.map_map, List.map_append, List.map_cons, Function.comp_def, hmid]
  rfl

include inv dat hfr in
/-- **The canonical cleaned states across a host visit are a host visit read by names** (proof of Theorem 14.10,
`The diagram`): for a marked state whose fringes hold no ghost, with the data of a host visit after its black faces
are listed from `x`, the canonical cleaned state after the visit is the visit, read by names, of the canonical cleaned
state before it, with the plan cleaned. -/
theorem VisitData.canon_visitFacts {ds₀ : List D} (hp : s.pieces = [.face ds₀]) :
    VisitFactsAll Kt.dim (s.canon Kt) (((s.hostFrom x).visitHost pl).canon Kt) pl.canon where
  memQ := dat.memQ
  blackQ := dat.blackQ
  shoreQ := dat.shoreQ
  hostCycle := dat.cycle (inv.hostFrom x)
  hostBlack := ((inv.hostFrom x).records.blackCycle pl.L dat.host).2
  last := dat.last
  fsd_len := fun e he => by rw [canon_fringes_of_noGhost hfr]; exact dat.fsd_len e he
  fsd_off := dat.fsd_off
  csd_some := dat.csd_some
  ne := by rw [canon_visitList hfr]; exact dat.ne
  first := by rw [canon_visitList hfr]; exact dat.first
  final := by rw [canon_visitList hfr]; exact dat.final
  nodup := by rw [canon_visitList hfr]; exact dat.nodup
  fresh := fun n hn hm => by
    rw [canon_visitList hfr] at hn
    exact dat.fresh n hn (List.mem_of_mem_filter hm)
  sides := by rw [canon_visitList hfr]; exact dat.sides
  segOld := fun u _ => (dat.canon_seg inv hfr u).2
  base := rfl
  cname := rfl
  ltr := rfl
  pieces := rfl
  verts_old := visit_canon_verts_old inv dat
  verts := List.Perm.of_eq (visit_canon_verts inv dat)
  fringes := fun e => by rw [canon_visit_fringes hfr, canon_fringes_of_noGhost hfr]; rfl
  seg := fun u _ => dat.canon_visit_seg inv hfr u
  legs := List.Perm.of_eq (visit_canon_legs inv dat hfr)
  corners := List.Perm.refl _
  white := fun L hL w hw => by
    have inv' := StateInv.visitHost (inv.hostFrom x) dat
    have e : ((((s.hostFrom x).visitHost pl).canon Kt).whites.map (·.ds)) =
        ((s.hostFrom x).visitHost pl).whites.map (·.ds) := by
      simp only [OState.canon, OState.canonU, OState.strip, List.map_map, Function.comp_def]
    rw [e] at hL
    exact (inv'.white_face hL).2 w hw
  whites := ⟨_, List.Perm.refl _, forall₂_map_map₃ fun w hw => by
    refine ⟨by simp [WRec.rotate_zero], fun ℓ _ => ?_⟩
    simp only [WRec.rotate_zero]
    exact visit_canon_white inv dat hfr hw ℓ⟩
  outer := fun ℓ _ => visit_canon_outer inv dat hfr hp ℓ
  stack := by
    have inv₁ := inv.hostFrom x
    have nd := inv₁.objLegs_nodup
    unfold OState.objLegs at nd
    have hT := (List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).1 _ dat.mem_rec
    refine ⟨List.nodup_iff_count_le_one.mpr fun n => ?_, fun n hn => ?_⟩
    · have hc := dat.stack_legs_count inv₁ n
      have h1 := List.nodup_iff_count_le_one.mp hT n
      dsimp only at h1
      change List.count n (stackFirst pl.ps ++ stackSecond pl.ps) ≤ 1
      rw [List.count_append]
      omega
    · have hn' : n ∈ stackFirst pl.ps ∨ n ∈ stackSecond pl.ps := List.mem_append.mp hn
      refine List.mem_filter.mpr ⟨dat.stack_mem_legs inv₁ hn', ?_⟩
      have h := stack_not_ghostLegs inv dat hfr hn'
      simpa using h
  reads := fun L hL n => by
    have e : (s.canon Kt).whites.map (·.ds) = s.whites.map (·.ds) := by
      simp only [OState.canon, OState.canonU, OState.strip, List.map_map, Function.comp_def]
    have hL' : L ∈ s.whites.map (·.ds) ++ facePieces s.pieces := by rw [← e]; exact hL
    rw [canon_visit_reading_legs inv dat hfr hL', canon_reading_legs inv hfr hL', canon_visFaceCups hfr]
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [visit_reading_mem inv dat hL' n]
    constructor
    · rintro ⟨h | h, hg⟩
      · exact Or.inl ⟨h, hg⟩
      · exact Or.inr h
    · rintro (⟨h, hg⟩ | h)
      · exact ⟨Or.inl h, hg⟩
      · exact ⟨Or.inr h, cups_not_ghostLegs inv dat hfr L n h⟩

end Visit

end SymPlGH.Decision.Even.Open
