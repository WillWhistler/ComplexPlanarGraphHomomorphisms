module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanon
public import SymPlGH.Paper.Section14OpenUnmarkedGhostsDisk
public import SymPlGH.Paper.Section14OpenUnmarkedGhostVisit
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesLocs

/-!
# The unshaded bigon: no ghost reads the disk (proof of Theorem 14.10)

The legs of the first child of a root COPY vertex, a child that is no ghost and holds none, are no legs of a ghost of
the state (`vac_child_not_ghost`). The disk of a cleared white bigon reads only legs of the first children of its two
root vertices (`DiskOK`), so no ghost reads it (`vac_disk_not_ghost`), its cleaned reading has the same legs
(`vac_canonBase_disk_legs`), and the capping of a map at the ghosts reading the disk leaves it unchanged
(`vac_ghostCapMap_none`, `vac_diskCap_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : PlaneMaps Kt.dim ℂ}

/-- **The legs of a first child that is no ghost and holds none are no ghost legs.** -/
theorem vac_child_not_ghost {s : OState D} (hu : UInv Kt letters decs PM s) {r : D} {ds : List D} {ch : CTree}
    {rest : CForest} (hc₁ : ch.isGhost = false) (hc₂ : ch.hasGhost = false)
    (hm : (⟨r, ds, .copy (.cons ch rest)⟩ : VRec D) ∈ s.verts) : ∀ n ∈ ch.legs, n ∉ s.ghostLegsAll := by
  intro n hn hg
  have hsplit := uinv_legs_split hu
  have hnv : n ∈ s.verts.flatMap fun v => v.tree.legs :=
    List.mem_flatMap.mpr ⟨_, hm, List.mem_append_left _ hn⟩
  obtain ⟨g, hgl, hng⟩ := List.mem_flatMap.mp hg
  rcases List.mem_append.mp hgl with hgv | hgf
  · obtain ⟨v, hv, hgv⟩ := List.mem_flatMap.mp hgv
    have hnv' : n ∈ v.tree.legs := (ghosts_subperm_legs v.tree).subset (List.mem_flatMap.mpr ⟨g, hgv, hng⟩)
    have hvv : v = ⟨r, ds, .copy (.cons ch rest)⟩ :=
      SymPlGH.Paper.Section14Record.eq_of_mem_flatMap_disjoint (fun v : VRec D => v.tree.legs) hsplit.1 hv hm hnv'
        (List.mem_append_left _ hn)
    subst hvv
    obtain ⟨hcl, hch⟩ := CTree.gclean_of_noGhost hc₂
    simp only [CTree.ghosts, CForest.ghosts, hch, hcl, hc₁, List.nil_append, Bool.false_eq_true, ↓reduceIte]
      at hgv
    have hnr : n ∈ (CTree.copy rest).legs :=
      (ghosts_subperm_legs (.copy rest)).subset (List.mem_flatMap.mpr ⟨g, hgv, hng⟩)
    have hnd : (CTree.copy (.cons ch rest)).legs.Nodup :=
      (List.nodup_flatMap.mp hsplit.1).1 _ hm
    simp only [CTree.legs, CForest.legs] at hnd hnr
    exact (List.nodup_append.mp hnd).2.2 n hn n hnr rfl
  · obtain ⟨e, he, hge⟩ := List.mem_flatMap.mp hgf
    have hnf : n ∈ s.deco.fringeLegs e :=
      (fringeGhosts_subperm _).subset (List.mem_flatMap.mpr ⟨g, hge, hng⟩)
    exact hsplit.2 n hnv (List.mem_flatMap.mpr ⟨e, he, hnf⟩)

/-- **No ghost reads the disk.** -/
theorem vac_disk_not_ghost {s : OState D} {e d : D} {R : List ℕ → ℂ} {Λ : List ℕ} {rx ry : D} {dsx dsy : List D}
    {chx chy : CTree} (hd : DiskOK Kt letters decs PM s e d R Λ rx ry dsx dsy chx chy) :
    ∀ n ∈ Λ, n ∉ s.ghostLegsAll := by
  intro n hn
  obtain ⟨restx, hx⟩ := hd.recx
  obtain ⟨resty, hy⟩ := hd.recy
  rcases hd.sub n hn with h | h
  · exact vac_child_not_ghost hd.inv hd.chx₁ hd.chx₂ hx n h
  · exact vac_child_not_ghost hd.inv hd.chy₁ hd.chy₂ hy n h

/-- No ghost has a leg among names that are no ghost legs. -/
theorem vac_readers_nil {G : List CTree} {N : List ℕ} (h : ∀ n ∈ N, n ∉ G.flatMap CTree.legs) : readers G N = [] := by
  unfold readers
  rw [List.filter_eq_nil_iff]
  intro g hg hany
  obtain ⟨n, hn, hnN⟩ := List.any_eq_true.mp hany
  exact h n (by simpa using hnN) (List.mem_flatMap.mpr ⟨g, hg, hn⟩)

/-- **A map capped at no reading ghost** is the map, on its own distinct names. -/
theorem vac_ghostCapMap_none (ldim : ℕ → ℕ) {G : List CTree} {N : List ℕ} (h : readers G N = []) (hnd : N.Nodup)
    (R : List ℕ → ℂ) {L : List ℕ} (hL : L.length = N.length) : ghostCapMap ldim G N N R L = R L := by
  unfold ghostCapMap ghostCapV
  rw [h]
  simp only [List.flatMap_nil, List.map_nil, List.prod_nil, one_mul, sumVars]
  rw [map_assign_self _ N L hnd hL]

/-- **The cleaned reading of the disk has the legs of its reading**, when its edges carry no fringes and no ghost
reads it. -/
theorem vac_canonBase_disk_legs (s : OState D) (e d : D) (h₁ : s.fringes (s.S.right e) = [])
    (h₂ : s.fringes (s.S.right d) = []) (hg : ∀ n ∈ itemLegs (s.deco.reading [e, d]), n ∉ s.ghostLegsAll) :
    itemLegs (s.canonBase.deco.reading [e, d]) = itemLegs (s.deco.reading [e, d]) := by
  have hfr : ∀ x, s.fringes x = [] → s.canonBase.fringes x = [] := fun x hx => by
    show (if x ∈ s.blacks.flatten then fringeClean (s.fringes x) else s.fringes x) = []
    split_ifs <;> simp [hx, fringeClean]
  have hseg : ∀ x, (∀ n ∈ itemLegs (s.seg x), n ∉ s.ghostLegsAll) →
      itemLegs (s.canonBase.seg x) = itemLegs (s.seg x) := fun x hx => by
    show itemLegs ((s.seg x).filter (ghostKeep s.ghostLegsAll)) = _
    rw [List.filter_eq_self.mpr]
    intro y hy
    cases y with
    | inl n =>
      have : n ∈ itemLegs (s.seg x) := List.mem_filterMap.mpr ⟨_, hy, rfl⟩
      simp [ghostKeep, hx n this]
    | inr _ => rfl
  simp only [Deco.reading, List.getLast?_cons_cons, List.getLast?_singleton, Deco.chain, List.nil_append,
    Deco.entry, itemLegs_append, itemLegs_map_inl] at hg ⊢
  simp only [Deco.fringeLegs, show ∀ t : OState D, t.deco.fringes = t.fringes from fun _ => rfl,
    show ∀ t : OState D, t.deco.right = t.S.right from fun _ => rfl,
    show ∀ t : OState D, t.deco.seg = t.seg from fun _ => rfl, show s.canonBase.S = s.S from rfl] at hg ⊢
  rw [hfr _ h₁, hfr _ h₂, h₁, h₂] at *
  simp only [List.flatMap_nil, List.nil_append, List.mem_append] at hg ⊢
  rw [hseg _ fun n hn => hg n (.inl hn), hseg _ fun n hn => hg n (.inr hn)]

/-- **The map of the disk of the canonical cleaned state is `Φd`**, at every index list of the length of the legs
of the disk, when no ghost reads the disk. -/
theorem vac_diskCap_eq {s : OState D} {e d : D} {R : List ℕ → ℂ} {Λ : List ℕ} {rx ry : D} {dsx dsy : List D}
    {chx chy : CTree} (hd : DiskOK Kt letters decs PM s.strip e d R Λ rx ry dsx dsy chx chy) (hnd : Λ.Nodup)
    (h₁ : s.fringes (s.S.right e) = []) (h₂ : s.fringes (s.S.right d) = []) (Φd : List ℕ → ℕ → ℂ) {L : List ℕ}
    (hL : L.length = Λ.length) (a : ℕ) : s.vacDiskCap Kt [e, d] Φd L a = Φd L a := by
  unfold OState.vacDiskCap
  have hN : itemLegs (s.strip.deco.reading [e, d]) = Λ := by rw [hd.reading, itemLegs_map_inl]
  have hN' : itemLegs (s.strip.canonBase.deco.reading [e, d]) = Λ := by
    rw [vac_canonBase_disk_legs s.strip e d h₁ h₂ (by rw [hN]; exact vac_disk_not_ghost hd), hN]
  rw [hN, hN']
  exact vac_ghostCapMap_none _ (vac_readers_nil fun n hn => vac_disk_not_ghost hd n hn) hnd _ hL

/-- **The capping at the ghosts reading the disk leaves every map unchanged**, and the canonical cleaned state reads
the legs of the disk, when no ghost reads the disk. -/
theorem vac_diskCapMap_id {s : OState D} {e d : D} {R : List ℕ → ℂ} {Λ : List ℕ} {rx ry : D} {dsx dsy : List D}
    {chx chy : CTree} (hd : DiskOK Kt letters decs PM s.strip e d R Λ rx ry dsx dsy chx chy) (hnd : Λ.Nodup)
    (h₁ : s.fringes (s.S.right e) = []) (h₂ : s.fringes (s.S.right d) = []) :
    itemLegs ((s.canon Kt).deco.reading [e, d]) = Λ ∧
    ∀ (R'' : List ℕ → ℂ) (l : List ℕ), l.length = Λ.length →
      ghostCapMap (fun n => Kt.dim (s.strip.ltr n).1) s.strip.ghostList (itemLegs (s.strip.deco.reading [e, d]))
        (itemLegs (s.strip.canonBase.deco.reading [e, d])) R'' l = R'' l := by
  have hN : itemLegs (s.strip.deco.reading [e, d]) = Λ := by rw [hd.reading, itemLegs_map_inl]
  have hN' : itemLegs (s.strip.canonBase.deco.reading [e, d]) = Λ := by
    rw [vac_canonBase_disk_legs s.strip e d h₁ h₂ (by rw [hN]; exact vac_disk_not_ghost hd), hN]
  refine ⟨hN', fun R'' l hl => ?_⟩
  rw [hN, hN']
  exact vac_ghostCapMap_none _ (vac_readers_nil fun n hn => vac_disk_not_ghost hd n hn) hnd _ hl

end SymPlGH.Decision.Even.Open
