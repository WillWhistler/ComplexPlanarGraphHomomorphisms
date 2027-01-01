module

public import SymPlGH.Even.Direct.Seed.SeedSteps

/-!
# The seed drawing contracts to one row per vertex

Lemmas 14.23 and 14.13: the labelled rows of the seed drawing, gadget by gadget,
contract to one row per vertex, the edge coupons untouched (`SeedPlan.labels_steps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

variable (nm : ℕ → ℕ → ℕ) (S : SeedPlan)

/-- The rows of a vertex: its gadget and the corners of its further darts. -/
def SeedPlan.block (v : SeedVertex) : List (List (ℕ × Bool)) :=
  gadgetLabels nm v.first v.rest (S.hin v.first) ++ v.rest.map (cornerRow nm S.hin)

/-- The row of a vertex after its gadget is contracted. -/
def SeedPlan.siteRow (v : SeedVertex) : List (ℕ × Bool) :=
  (nm 0 ((v.rest.getLast?).getD v.first),false) ::
    ([(S.hin v.first,false),(nm 7 v.first,true)] ++ tailAcc nm S.hin v.first v.rest)

/-- The rows of the edge coupons. -/
def SeedPlan.edgeRows : List (List (ℕ × Bool)) :=
  S.edges.map fun e => [(S.dropOf nm e.1,true),(S.dropOf nm e.2,true)]

/-- A flat map of concatenations is a permutation of the two flat maps. -/
theorem flatMap_append_perm {α β : Type} (f g : α → List β) : ∀ l : List α,
    (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g)
  | [] => List.Perm.refl _
  | a :: l => by
      simp only [List.flatMap_cons,List.append_assoc]
      refine List.Perm.append_left _ ?_
      refine ((flatMap_append_perm f g l).append_left (g a)).trans ?_
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _

/-- The labels of the seed plan are a permutation of the blocks and the edge rows. -/
theorem SeedPlan.labels_perm : (S.labels nm).Perm (S.verts.flatMap (S.block nm) ++ S.edgeRows nm) := by
  unfold SeedPlan.labels SeedPlan.block SeedPlan.edgeRows
  rw [← List.append_assoc]
  exact ((flatMap_append_perm _ _ S.verts).symm).append_right _

/-- **The gadgets contract to the rows of the vertices.** -/
theorem SeedPlan.verts_steps : ∀ (vs : List SeedVertex) (extra : List (List (ℕ × Bool))),
    LabelSteps flipEnd (vs.flatMap (S.block nm) ++ extra) (vs.map (S.siteRow nm) ++ extra)
  | [], extra => by simpa using LabelSteps.refl extra
  | v :: vs, extra => by
      have g := gadget_steps nm S.hin v.first v.rest (S.hin v.first) (vs.flatMap (S.block nm) ++ extra)
      have ih := SeedPlan.verts_steps vs (extra ++ [S.siteRow nm v])
      have e : (v :: vs).flatMap (S.block nm) ++ extra = gadgetLabels nm v.first v.rest (S.hin v.first) ++
          (v.rest.map (cornerRow nm S.hin) ++ (vs.flatMap (S.block nm) ++ extra)) := by
        simp [SeedPlan.block,List.append_assoc]
      rw [e]
      refine g.trans ?_
      refine LabelSteps.perm _ (vs.flatMap (S.block nm) ++ (extra ++ [S.siteRow nm v])) _ ?_ ?_
      · have := List.perm_append_comm (l₁ := [S.siteRow nm v]) (l₂ := vs.flatMap (S.block nm) ++ extra)
        simpa [SeedPlan.siteRow,List.append_assoc] using this
      refine ih.trans ?_
      refine LabelSteps.perm _ (S.siteRow nm v :: (vs.map (S.siteRow nm) ++ extra)) _ ?_ (.refl _)
      have := List.perm_append_comm (l₁ := vs.map (S.siteRow nm) ++ extra) (l₂ := [S.siteRow nm v])
      simpa [List.append_assoc] using this

/-- As a multiset, the corner rows of a list of darts consist, for each dart, of its leg ribbon,
    its host input, and its flipped host output. -/
theorem cornerRows_multiset (ds : List ℕ) :
    (↑(ds.map (cornerRow nm S.hin)).flatten : Multiset (ℕ × Bool)) =
      ↑(ds.map fun d => (nm 4 d,false)) + ↑(ds.map fun d => (S.hin d,false)) + ↑(ds.map fun d => (nm 8 d,true)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.map_cons,List.flatten_cons,← Multiset.coe_add,cornerRow,← Multiset.cons_coe,
        ← Multiset.singleton_add,Multiset.coe_nil,add_zero] at ih ⊢
      rw [ih]
      abel

/-- As a multiset, the labels of a block are the ends of its internal ribbons and of its tail legs,
    the host inputs of its darts, its flipped host outputs, and its tail drops. -/
theorem block_multiset (v : SeedVertex) :
    (↑(S.block nm v).flatten : Multiset (ℕ × Bool)) =
      ↑((gadgetInternal nm v.first v.rest).flatMap ends) + ↑((v.rest.map (nm 4)).flatMap ends) +
        ↑(v.darts.map fun d => (S.hin d,false)) + ↑((nm 7 v.first :: v.rest.map (nm 8)).map fun r => (r,true)) +
          ↑((tailDrops nm v.first v.rest).map fun r => (r,false)) := by
  rw [SeedPlan.block,List.flatten_append,← Multiset.coe_add,gadgetLabels_multiset,cornerRows_multiset,
    flatMap_ends (v.rest.map (nm 4))]
  simp only [SeedVertex.darts,List.map_cons,List.map_map,Function.comp_def,
    ← Multiset.cons_coe,← Multiset.singleton_add]
  abel

/-- As a multiset, the labels of the blocks of a list of vertices are the ends of their internal
    ribbons and tail legs, the host inputs of their darts, their flipped host outputs, and their
    tail drops. -/
theorem verts_multiset : ∀ vs : List SeedVertex,
    (↑(vs.flatMap (S.block nm)).flatten : Multiset (ℕ × Bool)) =
      ↑((vs.flatMap fun v => gadgetInternal nm v.first v.rest).flatMap ends) +
        ↑((vs.flatMap fun v => v.rest.map (nm 4)).flatMap ends) +
        ↑((vs.flatMap SeedVertex.darts).map fun d => (S.hin d,false)) +
        ↑((vs.flatMap fun v => nm 7 v.first :: v.rest.map (nm 8)).map fun r => (r,true)) +
        ↑((vs.flatMap fun v => tailDrops nm v.first v.rest).map fun r => (r,false))
  | [] => rfl
  | v :: vs => by
      have ih := verts_multiset vs
      simp only [List.flatMap_cons,List.flatten_append,List.map_append,List.flatMap_append,← Multiset.coe_add] at ih ⊢
      rw [block_multiset,ih]
      abel

/-- **The labels of the seed are the two ends of its ribbons** (for a plan whose host ribbons
close along the faces and whose edges pair the black darts). -/
theorem SeedPlan.labels_perm_ends (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (nx : ℕ → ℕ) (cyc : S.Cycles nm nx) (pairing : S.Pairing) :
    (S.labels nm).flatten.Perm ((S.ribbons nm).flatMap ends) := by
  have p1 := (S.labels_perm nm).flatten
  refine p1.trans ?_
  rw [← Multiset.coe_eq_coe,List.flatten_append,← Multiset.coe_add,verts_multiset]
  -- the hosts read are the hosts written
  have hosts : ((S.verts.flatMap SeedVertex.darts).map fun d => (S.hin d,false)).Perm
      ((S.hostsOut nm).map fun r => (r,false)) := by
    rw [SeedPlan.hostsOut_eq (nm := nm) (S := S) darts]
    have := (cyc.perm.map fun d => (S.hin d,false)).symm
    rw [List.map_map] at this
    refine this.trans (List.Perm.of_eq ?_)
    rw [List.map_map]
    exact List.map_congr_left fun d hd => by simp [cyc.link d hd]
  -- the dropped letters of the edge coupons are the dropped letters
  have drops : (S.edgeRows nm).flatten.Perm ((S.drops nm).map fun r => (r,true)) := by
    rw [SeedPlan.drops_eq (nm := nm) (S := S) darts,List.map_map]
    have := pairing.perm.map fun d => (S.dropOf nm d,true)
    refine List.Perm.trans (List.Perm.of_eq ?_) this
    have aux : ∀ l : List (ℕ × ℕ), (l.map fun e => [(S.dropOf nm e.1,true),(S.dropOf nm e.2,true)]).flatten =
        (l.flatMap fun e => [e.1,e.2]).map fun d => (S.dropOf nm d,true) := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih => simp [ih]
    exact aux _
  simp only [SeedPlan.hostsOut,SeedPlan.drops] at hosts drops
  rw [Multiset.coe_eq_coe.mpr hosts,Multiset.coe_eq_coe.mpr drops]
  simp only [SeedPlan.ribbons,SeedPlan.shared,SeedPlan.internals,SeedPlan.legs,SeedPlan.hostsOut,SeedPlan.drops,
    List.flatMap_append,← Multiset.coe_add]
  rw [flatMap_ends (S.verts.flatMap fun v => nm 7 v.first :: v.rest.map (nm 8)),
    flatMap_ends (S.verts.flatMap fun v => tailDrops nm v.first v.rest)]
  abel

/-- **The labels of the seed drawing** (distinct, both ends of every ribbon present). -/
theorem SeedPlan.portLabels {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
    {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
    (E : EntranceCoupons T ι block field) (inj : NamesInj nm) (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (nx : ℕ → ℕ) (cyc : S.Cycles nm nx) (pairing : S.Pairing) :
    (S.macro T E nm).PortLabels (S.labels nm) := by
  have perm := S.labels_perm_ends nm darts nx cyc pairing
  have ribNd : (S.ribbons nm).Nodup :=
    List.nodup_append.mpr ⟨S.shared_nodup nm inj darts,S.internals_nodup nm inj darts,
      fun a ha b hb e => S.shared_not_internal nm inj darts ha (e ▸ hb)⟩
  refine ⟨S.labels_names T E nm,perm.nodup_iff.mpr ?_,fun r b hrb => ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun r _ => by simp [ends],?_⟩
    refine ribNd.imp fun {a c} ne x hxa hxc => ne ?_
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hxa hxc
    rcases hxa with rfl | rfl <;> rcases hxc with h | h <;> exact (Prod.ext_iff.mp h).1
  · obtain ⟨r',hr',hmem⟩ := List.mem_flatMap.mp (perm.subset hrb)
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hmem
    refine perm.symm.subset (List.mem_flatMap.mpr ⟨r',hr',?_⟩)
    rcases hmem with h | h <;> simp only [Prod.ext_iff] at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [ends]

end SymPlGH.Record.Direct
