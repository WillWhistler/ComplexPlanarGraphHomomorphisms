module

public import SymPlGH.Even.Direct.Seed.SeedShapeNodes

/-!
# The physical skeleton of the seed state at the clock `0`

Lemmas 14.3 and 14.23: the seed state writes the live map at the clock `0`. Every
black dart has its corner, reading the host ribbon written after the previous black dart of its
face; every site has its COPY node, with the leg of the first corner and the roots of the stems of
the further black darts; the first black dart of a site carries its fringe leaf (the decoder of the
vertex state and the fringe corner), and every further black dart has one strip on its stem
(`seedDartVert`, `seedLegs`, `seedRoot`, `seedStem`, `seedFringe`, `seedPhysical`,
`seed_nodes_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (shoreBit : Input D → ℕ → Bool)
  (x : Input D) (well : (board D x).WellFormed) (state : PublicExteriorSite (seedGraph x) → ℕ)

/-- The seed vertex of the site of a dart. -/
def seedDartVert (i : ℕ) : SeedVertex :=
  if h : i < (board D x).dartCount then seedVertexOf x state (publicBlockFaceHost (seedGraph x) ⟨i,h⟩)
  else ⟨false,0,0,[]⟩

/-- The legs of the COPY node of the site of a dart. -/
def seedLegs (v : ℕ) : List ℕ :=
  seedName 4 (seedDartVert x state v).first :: (seedDartVert x state v).rest.map (seedName 3)

/-- The root of the stem of a black dart: the leg of the first corner, the root ribbon otherwise. -/
def seedRoot (i : ℕ) : ℕ := if (seedPlanOf x well seedName state).isFirst i then seedName 4 i else seedName 3 i

/-- The stem of a black dart: empty at the first dart, one strip otherwise. -/
def seedStem (i : ℕ) : List StripLink :=
  if (seedPlanOf x well seedName state).isFirst i then [] else [(seedName 2 i,seedName 0 i,seedName 4 i,true)]

/-- The fringe of a black dart: the fringe leaf of the vertex state at the first dart. -/
def seedFringe (i : ℕ) : List FringeLeaf :=
  if (seedPlanOf x well seedName state).isFirst i then
    [⟨(seedDartVert x state i).shore,E.dec (seedDartVert x state i).shore (seedDartVert x state i).state,
      seedName 6 i,seedName 5 i,[],seedName 8 i,seedName 7 i⟩]
  else []

/-- The physical material of the seed. -/
def seedPhys (i : ℕ) : List MacroVertex :=
  linkNodes (T.strip ((liveMapAt shoreBit x 0).shore i)) (seedRoot x well state i) (seedStem x well state i) ++
    (seedFringe T E x well state i).flatMap (FringeLeaf.nodes T)

/-- The physical nodes of the seed state: the stems and fringes of all black darts. -/
def seedPhysical : List MacroVertex := (liveMapAt shoreBit x 0).blackDarts.flatMap (seedPhys T E shoreBit x well state)

/-- The corner of a black dart in the live map. -/
def seedCornerOf (i : ℕ) : MacroVertex :=
  cornerNode ((liveMapAt shoreBit x 0).cornerLabel T.L i) (legName ((liveMapAt shoreBit x 0).name i))
    ((seedPlanOf x well seedName state).hin i) (hostName ((liveMapAt shoreBit x 0).name i))

/-- The vertex of a dart of a vertex is that vertex. -/
theorem seedDartVert_of_mem {v : SeedVertex} (hv : v ∈ (seedPlanOf x well seedName state).verts) {d : ℕ}
    (hd : d ∈ v.darts) : seedDartVert x state d = v := by
  obtain ⟨u,rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
  rw [seedVertexOf_darts x state u (seed_live x u)] at hd
  obtain ⟨h,_,host⟩ := (mem_siteBlacks x u d).mp hd
  simp only [seedDartVert,h,dite_true,host]

/-- The darts of the seed plan are the black darts of the live map at clock zero. -/
theorem seed_mem_allDarts (d : ℕ) : d ∈ (seedPlanOf x well seedName state).allDarts ↔
    d ∈ (liveMapAt shoreBit x 0).blackDarts := by
  rw [mem_allDarts_seed x well seedName state (seed_live x),zero_mem_blackDarts]

/-- The black darts of the live map at clock zero are a permutation of the darts of the seed plan. -/
theorem seed_blackDarts_perm :
    (liveMapAt shoreBit x 0).blackDarts.Perm (seedPlanOf x well seedName state).allDarts :=
  (List.perm_ext_iff_of_nodup (zero_blackDarts_nodup shoreBit x)
    (seedPlanOf_darts_nodup x well seedName state (seed_live x))).mpr fun d =>
      (seed_mem_allDarts shoreBit x well state d).symm

variable (hshore : ∀ d, d < (board D x).dartCount → shoreBit x d = dartShore x d)
include hshore

/-- The shore of a dart of a vertex is the shore of the vertex. -/
theorem seed_shore_dart {v : SeedVertex} (hv : v ∈ (seedPlanOf x well seedName state).verts) {d : ℕ}
    (hd : d ∈ v.darts) : (liveMapAt shoreBit x 0).shore d = v.shore := by
  obtain ⟨u,rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
  have hd' := hd
  rw [seedVertexOf_darts x state u (seed_live x u)] at hd'
  obtain ⟨h,_,host⟩ := (mem_siteBlacks x u d).mp hd'
  rw [zero_shore shoreBit x h,hshore d h,dartShore_of_lt x h,host]
  rfl

omit hshore in
/-- The name of a dart of a vertex is the dart. -/
theorem seed_name_dart {v : SeedVertex} (hv : v ∈ (seedPlanOf x well seedName state).verts) {d : ℕ}
    (hd : d ∈ v.darts) : (liveMapAt shoreBit x 0).name d = d := by
  obtain ⟨u,rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
  rw [seedVertexOf_darts x state u (seed_live x u)] at hd
  obtain ⟨h,_,_⟩ := (mem_siteBlacks x u d).mp hd
  exact liveMapAt_zero_name shoreBit x d h

/-- The corner of a dart of a vertex is its corner node. -/
theorem seed_cornerOf {v : SeedVertex} (hv : v ∈ (seedPlanOf x well seedName state).verts) {d : ℕ}
    (hd : d ∈ v.darts) : seedCornerOf T shoreBit x well state d =
      cornerNode (T.L.corner v.shore) (seedName 4 d) ((seedPlanOf x well seedName state).hin d) (seedName 8 d) := by
  have sh := seed_shore_dart shoreBit x well state hshore hv hd
  have nm := seed_name_dart shoreBit x well state hv hd
  simp only [seedCornerOf,LiveMap.cornerLabel,sh,nm,PhysicalLabels.corner,seedName]
  rfl

/-- The physical nodes of the first dart of a vertex are its decoder. -/
theorem seed_phys {v : SeedVertex} (hv : v ∈ (seedPlanOf x well seedName state).verts) :
    seedPhys T E shoreBit x well state v.first =
      [decoderNode (E.dec v.shore v.state) (seedName 6 v.first) (seedName 5 v.first),
        cornerNode (T.L.corner v.shore) (seedName 5 v.first) (seedName 8 v.first) (seedName 7 v.first)] ∧
    ∀ e ∈ v.rest, seedPhys T E shoreBit x well state e = [seedStrip T seedName v.shore e] := by
  have nd := seedPlanOf_darts_nodup x well seedName state (seed_live x)
  set S := seedPlanOf x well seedName state
  constructor
  · have first := S.isFirst_first v hv
    have dv := seedDartVert_of_mem x well state hv (d := v.first) List.mem_cons_self
    simp [seedPhys,seedRoot,seedStem,seedFringe,first,dv,linkNodes,FringeLeaf.nodes,linkEnd,S]
  · intro e he
    have rest := S.isFirst_rest nd v hv e he
    have sh := seed_shore_dart shoreBit x well state hshore hv (d := e) (List.mem_cons_of_mem _ he)
    simp [seedPhys,seedRoot,seedStem,seedFringe,rest,sh,linkNodes,seedStrip,S]

/-- **The nodes of the seed state sorted as in `Shape`.** -/
theorem seed_nodes_perm :
    ((seedPlanOf x well seedName state).nodes T E seedName).Perm
      ((liveMapAt shoreBit x 0).corners T.L (seedPlanOf x well seedName state).hin ++
        (liveMapAt shoreBit x 0).copies T.L (seedLegs x state) ++ ([] : List (List ℕ)).map (copyNode T.L) ++
        seedPhysical T E shoreBit x well state ++ (seedPlanOf x well seedName state).oldNodes T E seedName) := by
  set S := seedPlanOf x well seedName state
  have base := S.nodes_perm T E seedName (seedCornerOf T shoreBit x well state)
    (fun v hv => ⟨seed_cornerOf T shoreBit x well state hshore hv List.mem_cons_self,fun e he =>
      seed_cornerOf T shoreBit x well state hshore hv (List.mem_cons_of_mem _ he)⟩)
    (seedPhys T E shoreBit x well state) (fun v hv => seed_phys T E shoreBit x well state hshore hv)
  refine base.trans ?_
  have bp := seed_blackDarts_perm shoreBit x well state
  have corners : (S.allDarts.map (seedCornerOf T shoreBit x well state)).Perm
      ((liveMapAt shoreBit x 0).corners T.L S.hin) := (bp.map _).symm
  have phys : (S.allDarts.flatMap (seedPhys T E shoreBit x well state)).Perm (seedPhysical T E shoreBit x well state) :=
    (bp.flatMap_right _).symm
  have copies : (S.verts.map (seedCopy T seedName)).Perm ((liveMapAt shoreBit x 0).copies T.L (seedLegs x state)) := by
    let g : Option (PublicExteriorSite (seedGraph x)) → MacroVertex :=
      fun o => seedCopy T seedName (o.elim ⟨false,0,0,[]⟩ (seedVertexOf x state))
    have reps := ((zero_vertexReps_perm shoreBit x well).map g).symm
    rw [List.map_map,List.map_map] at reps
    have e1 : S.verts.map (seedCopy T seedName) = (seedSites x).map (g ∘ some) := by
      simp only [S,seedPlanOf,List.map_map]
      rfl
    have e2 : (liveMapAt shoreBit x 0).copies T.L (seedLegs x state) =
        (liveMapAt shoreBit x 0).vertexReps.map (g ∘ repSite x) := by
      refine List.map_congr_left fun r hr => ?_
      have h := ((zero_mem_vertexReps shoreBit x r).mp hr).1
      simp [g,repSite,h,seedLegs,seedDartVert,seedCopy]
    rw [e1,e2]
    exact reps
  simp only [List.map_nil,List.append_nil]
  exact ((corners.append copies).append phys).append_right _

end SymPlGH.Record.Direct
