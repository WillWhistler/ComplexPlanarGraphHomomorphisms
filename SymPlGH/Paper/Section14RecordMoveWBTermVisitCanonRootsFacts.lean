module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsTrees

/-!
# The chain of visits of a host visit of every corner (proof of Theorem 14.10, `The diagram`)

For a host visit of every corner of the host but `q`, read by names (`VisitFactsAll`): the visits of the host read as
tagged visits (`hostTagged`), with the entering side of the first the first sides of the stack and the leaving side of
the last its second sides; their sides are distinct, the inner sides new; the sides have the letters of the dual word
and of the word of the stack.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The visits of a host read as tagged visits**: the same sides in the same order. -/
theorem visitList_sides (t : OState D) (L : List D) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) (h : ∀ e ∈ L, (fsd e).length = (t.fringes e).length) :
    (t.visitList L fsd csd).map Prod.snd = (hostTagged t.S L fsd csd).map Prod.snd := by
  unfold OState.visitList hostTagged
  rw [List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun e he => ?_
  unfold OState.visitGroup
  simp only [List.map_append, List.map_map, Function.comp_def]
  congr 1
  · have hl : (fringeLeaves (t.fringes e)).length = (fsd e).length := by
      rw [h e he]; simp [fringeLeaves]
    rw [List.map_snd_zip (by omega)]
    simp
  · cases csd (t.S.right e) <;> rfl

theorem visitNames_perm_inner (t : OState D) (L : List D) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) (h : ∀ e ∈ L, (fsd e).length = (t.fringes e).length) :
    (visitLegs (visitNames (t.visitList L fsd csd))).Perm (innerLegs (hostTagged t.S L fsd csd)) := by
  have e : visitNames (t.visitList L fsd csd) =
      ((hostTagged t.S L fsd csd).map Prod.snd).map fun p => (p.1.reverse, p.2) := by
    rw [← visitList_sides t L fsd csd h]
    simp [visitNames, List.map_map, Function.comp_def]
  rw [e]
  exact visitLegs_reverse_perm _

theorem mem_visitList_of_tagged (t : OState D) (L : List D) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) (h : ∀ e ∈ L, (fsd e).length = (t.fringes e).length)
    {a : D × (List ℕ × List ℕ)} (ha : a ∈ hostTagged t.S L fsd csd) : ∃ hh ∈ t.visitList L fsd csd, hh.2 = a.2 := by
  have : a.2 ∈ (hostTagged t.S L fsd csd).map Prod.snd := List.mem_map_of_mem ha
  rw [← visitList_sides t L fsd csd h] at this
  obtain ⟨hh, hh', e⟩ := List.mem_map.mp this
  exact ⟨hh, hh', e⟩

theorem dualWord_map_fst (W : Word) : (WordNode.dualWord W).map Prod.fst = (W.map Prod.fst).reverse := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

section Facts

variable {dim : ℕ → ℕ} {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll dim t t' pl)

include vf

theorem VisitFactsAll.hfsd : ∀ e ∈ pl.L, (pl.fsd e).length = (t.fringes e).length := vf.fsd_len

theorem VisitFactsAll.tagged_ne : hostTagged t.S pl.L pl.fsd pl.csd ≠ [] := by
  intro h
  apply vf.ne
  have := visitList_sides t pl.L pl.fsd pl.csd vf.hfsd
  rw [h] at this
  simpa using this

theorem VisitFactsAll.firstSide_eq : firstSide (hostTagged t.S pl.L pl.fsd pl.csd) = stackFirst pl.ps := by
  have h := vf.first
  have e := visitList_sides t pl.L pl.fsd pl.csd vf.hfsd
  have e' : (t.visitList pl.L pl.fsd pl.csd).head?.map (fun h => h.2.1) =
      (hostTagged t.S pl.L pl.fsd pl.csd).head?.map (fun h => h.2.1) := by
    have := congrArg (fun l => l.head?.map Prod.fst) e
    simpa [List.head?_map, Option.map_map, Function.comp_def] using this
  rw [e'] at h
  unfold firstSide
  rw [h]
  rfl

theorem VisitFactsAll.lastSide_eq : lastSide (hostTagged t.S pl.L pl.fsd pl.csd) = stackSecond pl.ps := by
  have h := vf.final
  have e := visitList_sides t pl.L pl.fsd pl.csd vf.hfsd
  have e' : (t.visitList pl.L pl.fsd pl.csd).getLast?.map (fun h => h.2.2) =
      (hostTagged t.S pl.L pl.fsd pl.csd).getLast?.map (fun h => h.2.2) := by
    have := congrArg (fun l => l.getLast?.map Prod.snd) e
    simpa [List.getLast?_map, Option.map_map, Function.comp_def] using this
  rw [e'] at h
  unfold lastSide
  rw [h]
  rfl

theorem VisitFactsAll.outer_eq : outerLegs (hostTagged t.S pl.L pl.fsd pl.csd) = stackFirst pl.ps ++ stackSecond pl.ps := by
  unfold outerLegs; rw [vf.firstSide_eq, vf.lastSide_eq]

theorem VisitFactsAll.inner_fresh : ∀ n ∈ innerLegs (hostTagged t.S pl.L pl.fsd pl.csd), n ∉ t.legs := fun n hn =>
  vf.fresh n ((visitNames_perm_inner t pl.L pl.fsd pl.csd vf.hfsd).mem_iff.mpr hn)

theorem VisitFactsAll.inner_nodup : (innerLegs (hostTagged t.S pl.L pl.fsd pl.csd)).Nodup :=
  (visitNames_perm_inner t pl.L pl.fsd pl.csd vf.hfsd).nodup_iff.mp vf.nodup

/-- **The sides of the visits are distinct.** -/
theorem VisitFactsAll.sides_nodup : ((hostTagged t.S pl.L pl.fsd pl.csd).flatMap visitSides).Nodup := by
  rw [flatMap_visitSides_eq _ vf.tagged_ne, vf.firstSide_eq, vf.lastSide_eq]
  have hs := vf.stack.1
  have hin := vf.inner_nodup
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨(List.nodup_append.mp hs).1, hin, fun a ha b hb e => ?_⟩,
    (List.nodup_append.mp hs).2.1, fun a ha b hb e => ?_⟩
  · subst e
    exact vf.inner_fresh a hb (vf.stack.2 a (List.mem_append_left _ ha))
  · subst e
    rcases List.mem_append.mp ha with h | h
    · exact (List.nodup_append.mp hs).2.2 a h a hb rfl
    · exact vf.inner_fresh a h (vf.stack.2 a (List.mem_append_right _ hb))

/-- **The letters of the sides**: the entering sides read the dual word of the stack, the leaving sides its word. -/
theorem VisitFactsAll.sides_dims (rng : ℕ → ℕ) (hrng : ∀ n, rng n = dim (t.ltr n).1) :
    ∀ a ∈ hostTagged t.S pl.L pl.fsd pl.csd, a.2.1.map rng = ((stackWord pl.ps).map fun x => dim x.1).reverse ∧
      a.2.2.map rng = (stackWord pl.ps).map fun x => dim x.1 := by
  intro a ha
  obtain ⟨hh, hh', e⟩ := mem_visitList_of_tagged t pl.L pl.fsd pl.csd vf.hfsd ha
  obtain ⟨h₁, h₂⟩ := vf.sides hh hh'
  rw [← e]
  have e₁ : hh.2.1.map rng = (hh.2.1.map t.ltr).map fun x => dim x.1 := by
    simp [List.map_map, Function.comp_def, hrng]
  have e₂ : hh.2.2.map rng = (hh.2.2.map t.ltr).map fun x => dim x.1 := by
    simp [List.map_map, Function.comp_def, hrng]
  rw [e₁, e₂, h₁, h₂]
  refine ⟨?_, rfl⟩
  have := congrArg (List.map fun m => dim m) (dualWord_map_fst (stackWord pl.ps))
  simpa [List.map_map, Function.comp_def, List.map_reverse] using this

end Facts


/-! ## The records of the plan -/

section Records

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll Kt.dim t t' pl)
  (hu : SymPlGH.Paper.Section14OpenUnmarked.UInv Kt letters decs PM t)

include hu in
theorem uinv_root_unique {u v : VRec D} (hu' : u ∈ t.verts) (hv : v ∈ t.verts) (h : u.root = v.root) : u = v := by
  have nd := hu.records.vertNodup
  rw [List.flatMap_map] at nd
  exact eq_of_mem_flatMap_nodup (x := u.root) (fun v : VRec D => v.root :: v.ds) nd hu' hv (by simp) (by simp [h])

include hu in
theorem uinv_ds_not_root {u v : VRec D} (hu' : u ∈ t.verts) (hv : v ∈ t.verts) {d : D} (hd : d ∈ u.ds)
    (hr : v.root = d) : False := by
  have nd := hu.records.vertNodup
  rw [List.flatMap_map] at nd
  have e := eq_of_mem_flatMap_nodup (x := d) (fun v : VRec D => v.root :: v.ds) nd hu' hv (List.mem_cons_of_mem _ hd)
    (by simp [hr])
  subst e
  have := (List.nodup_flatMap.mp nd).1 u hu'
  rw [← hr] at hd
  exact (List.nodup_cons.mp this).1 hd

include hu in
theorem uinv_emptyRoot_ds {u : VRec D} (hu' : u ∈ t.verts) {d : D} (hd : d ∈ u.ds) : t.emptyRoot d = false := by
  cases h : t.emptyRoot d
  · rfl
  · obtain ⟨v, hv, hr, -⟩ := (t.emptyRoot_iff d).mp h
    exact (uinv_ds_not_root hu hu' hv hd hr).elim

include hu in
theorem uinv_emptyRoot_root {u : VRec D} (hu' : u ∈ t.verts) : t.emptyRoot u.root = true ↔ u.tree = .copy .nil := by
  rw [t.emptyRoot_iff]
  constructor
  · rintro ⟨v, hv, hr, ht⟩
    rw [uinv_root_unique hu hu' hv hr.symm]; exact ht
  · intro h; exact ⟨u, hu', rfl, h⟩

/-- The records of the plan: those before and after the record of `q`, and the record of `q` without the stack. -/
abbrev VisitPlan.recs (pl : VisitPlan D) : List (VRec D) := pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀⟩ :: pl.post

include vf in
theorem VisitFactsAll.mem_other {u : VRec D} (h : u ∈ pl.pre ++ pl.post) : u ∈ t.verts := by
  rw [vf.verts_old]
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

include vf in
theorem VisitFactsAll.mem_recQ : (⟨pl.vQ, pl.dsQ, pl.T₀.substAt (t.cname pl.q) (stackOn pl.ps (.leaf (t.cname pl.q)))⟩ :
    VRec D) ∈ t.verts := by
  rw [vf.verts_old]; exact List.mem_append_right _ List.mem_cons_self

include vf hu in
/-- The root of `q` is no empty root: its tree holds the leaf of `q`. -/
theorem VisitFactsAll.emptyRoot_vQ : t.emptyRoot pl.vQ = false := by
  have hm := vf.mem_recQ
  cases h : t.emptyRoot pl.vQ
  · rfl
  · exfalso
    have ht := (uinv_emptyRoot_root hu hm).mp h
    have hit := hu.items _ hm
    simp only at hit ht
    rw [ht] at hit
    have hq : Sum.inr (t.cname pl.q) ∈ (pl.dsQ.map t.cornerItems).flatten := by
      refine List.mem_flatten.mpr ⟨t.cornerItems pl.q, List.mem_map_of_mem vf.memQ, ?_⟩
      unfold OState.cornerItems
      rw [ite_eq_left vf.blackQ]
      exact List.mem_singleton_self _
    rw [← hit] at hq
    simp [CTree.items, CForest.items] at hq

include vf hu in
/-- A visited corner is black and its name is no mark. -/
theorem VisitFactsAll.csd_name {d : D} {xy : List ℕ × List ℕ} (h : pl.csd d = some xy) :
    t.cname d ≠ markOne ∧ t.cname d ≠ markTwo := by
  have hs := (vf.csd_some d).mp (by rw [h]; rfl)
  have hb : t.black d = true := vf.hostBlack _ hs.1
  exact hu.cname_mark d hb

include vf hu in
theorem VisitFactsAll.leafVisits_clean (W : Word) (ds : List D) : ∀ p ∈ t.leafVisits W pl.csd ds, CleanGraft p.2 := by
  intro p hp
  obtain ⟨d, -, hd⟩ := List.mem_filterMap.mp hp
  cases hc : pl.csd d with
  | none => rw [hc] at hd; simp at hd
  | some xy =>
    rw [hc] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    rw [← hd]
    exact visitStrip_clean W xy.1 xy.2 (vf.csd_name hu hc).1 (vf.csd_name hu hc).2

theorem leafVisits_congr (t : OState D) (W : Word) {csd csd' : D → Option (List ℕ × List ℕ)} {ds : List D}
    (h : ∀ d ∈ ds, csd' d = csd d) : t.leafVisits W csd' ds = t.leafVisits W csd ds := by
  unfold OState.leafVisits
  exact List.filterMap_congr rfl fun d hd => by rw [h d hd]

end Records


/-! ## The trees after the visit of every corner, wrapped and cleaned -/

section Wrap

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll Kt.dim t t' pl)
  (hu : SymPlGH.Paper.Section14OpenUnmarked.UInv Kt letters decs PM t)
  (hng : ∀ v ∈ t.verts, v.tree.hasGhost = false) (hroot : ∀ v ∈ t.verts, v.tree.isGhost = true → v.tree = .copy .nil)
  (hT₀ : pl.T₀.gclean = pl.T₀ ∧ pl.T₀.ghosts = [] ∧ pl.T₀.isGhost = false)

/-- The strip of a visit over the empty COPY vertex. -/
def ghostStrip (W : Word) (xy : List ℕ × List ℕ) : CTree := .strip W xy.1 xy.2 (.copy .nil)

include vf hu hng hroot hT₀ in
/-- **A record of the plan after the visit of every corner, wrapped and cleaned**, is the record after the visit
skipping the empty roots, and its ghosts are the strip of the visit of its root when the root is empty. -/
theorem VisitFactsAll.rec_wrap (W : Word) {u : VRec D} (hu' : u ∈ pl.recs) :
    (t.visTree W pl.csd u).wrapGhost.gclean = t.visTree W (pl.dropRoots t).csd u ∧
      (t.visTree W pl.csd u).wrapGhost.ghosts =
        if t.emptyRoot u.root then (pl.csd u.root).toList.map (ghostStrip W) else [] := by
  -- the facts of the record
  have hfacts : (∀ d ∈ u.ds, t.emptyRoot d = false) ∧ (t.emptyRoot u.root = true ↔ u.tree = .copy .nil) ∧
      u.tree.gclean = u.tree ∧ u.tree.ghosts = [] ∧ (u.tree.isGhost = true → u.tree = .copy .nil) := by
    rcases List.mem_append.mp hu' with h | h
    · have hm := vf.mem_other (List.mem_append_left _ h)
      obtain ⟨hg, hgh⟩ := CTree.gclean_of_noGhost (hng u hm)
      exact ⟨fun d hd => uinv_emptyRoot_ds hu hm hd, uinv_emptyRoot_root hu hm, hg, hgh, hroot u hm⟩
    · rcases List.mem_cons.mp h with rfl | h
      · refine ⟨fun d hd => uinv_emptyRoot_ds hu vf.mem_recQ hd, ?_, hT₀.1, hT₀.2.1, fun h => ?_⟩
        · simp only [vf.emptyRoot_vQ hu, Bool.false_eq_true, false_iff]
          intro e; have := hT₀.2.2; rw [e] at this; exact absurd this (by decide)
        · rw [hT₀.2.2] at h; exact absurd h (by decide)
      · have hm := vf.mem_other (List.mem_append_right _ h)
        obtain ⟨hg, hgh⟩ := CTree.gclean_of_noGhost (hng u hm)
        exact ⟨fun d hd => uinv_emptyRoot_ds hu hm hd, uinv_emptyRoot_root hu hm, hg, hgh, hroot u hm⟩
  obtain ⟨hds, hr, hg, hgh, hgr⟩ := hfacts
  have hl : t.leafVisits W (pl.dropRoots t).csd u.ds = t.leafVisits W pl.csd u.ds :=
    leafVisits_congr t W fun d hd => by simp [VisitPlan.dropRoots, hds d hd]
  have hσ := vf.leafVisits_clean hu W u.ds
  cases he : t.emptyRoot u.root with
  | true =>
    have ht := hr.mp he
    have e' : t.visTree W (pl.dropRoots t).csd u = .copy .nil := by
      unfold OState.visTree
      rw [ht, CTree.substMany_copy_nil]
      simp [VisitPlan.dropRoots, he, rootVisit]
    rw [e']
    simp only [ite_true]
    cases hc : pl.csd u.root with
    | none =>
      unfold OState.visTree
      rw [ht, CTree.substMany_copy_nil, hc]
      exact ⟨rfl, rfl⟩
    | some xy =>
      obtain ⟨h₁, h₂⟩ := visTree_empty_wrap t W pl.csd ht hc
      exact ⟨h₁, by rw [h₂]; rfl⟩
  | false =>
    have hne : u.tree = .copy .nil → pl.csd u.root = none := fun h => by
      have := hr.mpr h; rw [he] at this; exact absurd this (by decide)
    obtain ⟨h₁, h₂, h₃⟩ := visTree_other_wrap t W pl.csd hg hgh hgr hσ hne
    have e' : t.visTree W (pl.dropRoots t).csd u = t.visTree W pl.csd u := by
      unfold OState.visTree
      rw [hl]
      simp [VisitPlan.dropRoots, he]
    rw [h₁, h₂, h₃, e']
    simp

end Wrap


/-! ## The ghosts after the visit of every corner, with the roots wrapped -/

theorem flatMap_perm_of_support {β γ : Type} [DecidableEq β] (h : β → List γ) {l₁ l₂ : List β} (h₁ : l₁.Nodup)
    (h₂ : l₂.Nodup) (hs : ∀ d, h d ≠ [] → (d ∈ l₁ ↔ d ∈ l₂)) : (l₁.flatMap h).Perm (l₂.flatMap h) := by
  have e : ∀ l : List β, l.flatMap h = (l.filter fun d => !(h d).isEmpty).flatMap h := by
    intro l
    induction l with
    | nil => rfl
    | cons d l ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      cases hd : (h d).isEmpty
      · simp [ih]
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        rw [List.isEmpty_iff.mp hd, List.nil_append, ih]
  rw [e l₁, e l₂]
  refine List.Perm.flatMap_right _ ((List.perm_ext_iff_of_nodup (h₁.filter _) (h₂.filter _)).mpr fun d => ?_)
  simp only [List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨hd, hne⟩; exact ⟨(hs d hne).mp hd, hne⟩
  · rintro ⟨hd, hne⟩; exact ⟨(hs d hne).mpr hd, hne⟩

theorem map_sublist_flatMap_cons {β γ : Type} (f : β → γ) (g : β → List γ) :
    ∀ l : List β, (l.map f).Sublist (l.flatMap fun v => f v :: g v)
  | [] => List.Sublist.slnil
  | v :: l => by
      simp only [List.map_cons, List.flatMap_cons, List.cons_append]
      exact (map_sublist_flatMap_cons f g l).trans (List.sublist_append_right _ _) |>.cons₂ _

section Ghosts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll Kt.dim t t' pl)
  (hu : SymPlGH.Paper.Section14OpenUnmarked.UInv Kt letters decs PM t)
  (hng : ∀ v ∈ t.verts, v.tree.hasGhost = false) (hroot : ∀ v ∈ t.verts, v.tree.isGhost = true → v.tree = .copy .nil)
  (hT₀ : pl.T₀.gclean = pl.T₀ ∧ pl.T₀.ghosts = [] ∧ pl.T₀.isGhost = false)
  (hbl : ∀ e ∈ t'.blacks.flatten, (t'.fringes e).any fringeHasGhost = false)

include vf hu hng hroot hT₀ hbl in
/-- **The ghosts after the visit of every corner, with the roots wrapped**: the strips of the visits of the empty
roots. -/
theorem VisitFactsAll.ghostList_perm :
    t'.wrapRoot.ghostList.Perm
      (((t.hostEnt pl.L pl.fsd pl.csd).filter (·.1)).map fun f => ghostStrip (stackWord pl.ps) f.2.2) := by
  set W := stackWord pl.ps
  set h : D → List CTree := fun d => if t.emptyRoot d then (pl.csd d).toList.map (ghostStrip W) else [] with hh
  -- the fringes hold no ghost
  have hfr : (t'.wrapRoot.blacks.flatten.flatMap fun e => fringeGhosts (t'.wrapRoot.fringes e)) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun e he => (fringeClean_of_none (hbl e he)).2
  unfold OState.ghostList
  rw [hfr, List.append_nil]
  -- the records
  have e₁ : (t'.wrapRoot.verts.flatMap fun v => v.tree.ghosts) = t'.verts.flatMap fun v => v.tree.wrapGhost.ghosts := by
    simp [OState.wrapRoot, List.flatMap_map]
  rw [e₁]
  refine ((vf.verts.flatMap_right _).trans ?_)
  have e₂ : ((pl.recs.map fun v => (⟨v.root, v.ds, t.visTree W pl.csd v⟩ : VRec D)).flatMap
      fun v => v.tree.wrapGhost.ghosts) = (pl.recs.map (·.root)).flatMap h := by
    rw [List.flatMap_map, List.flatMap_map]
    exact List.flatMap_congr fun u hu' => (vf.rec_wrap hu hng hroot hT₀ W hu').2
  rw [e₂]
  have e₃ : (((t.hostEnt pl.L pl.fsd pl.csd).filter (·.1)).map fun f => ghostStrip W f.2.2) =
      (pl.L.map t.S.right).flatMap h := by
    unfold OState.hostEnt
    rw [List.filter_flatMap, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun e _ => ?_
    simp only [List.filter_append, List.map_append, hh]
    rw [List.filter_map, List.filter_map]
    simp only [Function.comp_def, List.filter_false, List.map_nil, List.nil_append]
    cases hc : pl.csd (t.S.right e) with
    | none => cases t.emptyRoot (t.S.right e) <;> simp
    | some xy => cases t.emptyRoot (t.S.right e) <;> simp
  rw [e₃]
  -- the roots of the plan and the ends of the edges of the host
  have hroots : pl.recs.map (·.root) = t.verts.map (·.root) := by
    rw [vf.verts_old]; simp
  have nd₁ : (pl.recs.map (·.root)).Nodup := by
    rw [hroots]
    have nd := hu.records.vertNodup
    rw [List.flatMap_map] at nd
    exact nd.sublist (map_sublist_flatMap_cons (fun v : VRec D => v.root) (fun v => v.ds) t.verts)
  have nd₂ : (pl.L.map t.S.right).Nodup := vf.hostCycle.2.1.map t.S.right.injective
  refine flatMap_perm_of_support h nd₁ nd₂ fun d hd => ?_
  have he : t.emptyRoot d = true := by
    by_contra hne
    apply hd
    simp [hh, hne]
  have hc : (pl.csd d).isSome = true := by
    by_contra hne
    apply hd
    simp only [hh, he, ite_true]
    cases h' : pl.csd d with
    | none => rfl
    | some _ => rw [h'] at hne; exact absurd rfl hne
  constructor
  · intro _
    have hs := (vf.csd_some d).mp hc
    refine List.mem_map.mpr ⟨t.S.right d, ?_, t.C.pairInvolutive d⟩
    have h₁ : facePerm t.S (t.S.right d) = t.S.left d := by
      show t.S.left (t.S.right (t.S.right d)) = _
      rw [t.C.pairInvolutive d]
    have := vf.hostCycle.inv_apply_mem (h₁ ▸ hs.1 : facePerm t.S (t.S.right d) ∈ pl.L)
    simpa using this
  · intro _
    obtain ⟨v, hv, hr, -⟩ := (t.emptyRoot_iff d).mp he
    rw [hroots]
    exact List.mem_map.mpr ⟨v, hv, hr⟩

end Ghosts

end SymPlGH.Decision.Even.Open
