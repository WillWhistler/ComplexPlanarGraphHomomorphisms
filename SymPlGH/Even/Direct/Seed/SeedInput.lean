module

public import SymPlGH.Even.Direct.Seed.SeedLink
public import SymPlGH.Even.Direct.Seed.SeedClockZero
public import SymPlGH.Problem.BlackFace.BlackFacePrintedSiteOrder
public import SymPlGH.Problem.Fielded.FieldedCheckerboardMove

/-!
# The seed plan of an input

Lemmas 14.2 and 14.3 on the public plane map of an input: the
vertices are the sites of the input, each with its black darts in rotation order; the corner of a
black dart reads the host ribbon written after the previous black dart of its face; the edges of
`E_-` are the edges whose black dart lies at the shore R, joined at the white angle after that
black dart and at the white angle after the black dart preceding the other end
(`seedPlanOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record

/-! ### Darts of a map read as numbers -/

namespace SeedMap

variable (M : MapCode) (well : M.WellFormed)

/-- The face predecessor of a dart (the dart itself off the map). -/
def facePred (d : ℕ) : ℕ :=
  if h : d < M.dartCount then ((M.facePermutation well).symm ⟨d,h⟩).val else d

/-- The rotation predecessor of a dart. -/
def rotPred (d : ℕ) : ℕ :=
  if h : d < M.dartCount then ((M.rotationPermutation well).symm ⟨d,h⟩).val else d

/-- The pairing of a dart. -/
def pairOf (d : ℕ) : ℕ :=
  if h : d < M.dartCount then (M.pairing ⟨d,h⟩).val else d

/-- The face successor of a dart. -/
def faceNext (d : ℕ) : ℕ :=
  if h : d < M.dartCount then (M.faceRotation ⟨d,h⟩).val else d

/-- A colour of the darts, read on numbers (`false` off the map). -/
def dartCol (f : Fin M.dartCount → Bool) (d : ℕ) : Bool :=
  if h : d < M.dartCount then f ⟨d,h⟩ else false

/-- The rotation predecessor of a dart is a dart. -/
theorem rotPred_lt {d : ℕ} (hd : d < M.dartCount) : rotPred M well d < M.dartCount := by
  simp [rotPred,hd]

/-- The table pair of a dart is a dart. -/
theorem pairOf_lt {d : ℕ} (hd : d < M.dartCount) : pairOf M d < M.dartCount := by
  simp [pairOf,hd]

/-- The face predecessor of a dart is a dart. -/
theorem facePred_lt {d : ℕ} (hd : d < M.dartCount) : facePred M well d < M.dartCount := by
  simp [facePred,hd]

/-- The face successor of a dart is a dart. -/
theorem faceNext_lt {d : ℕ} (hd : d < M.dartCount) : faceNext M d < M.dartCount := by
  simp [faceNext,hd]

/-- The rotation predecessor is the inverse rotation. -/
theorem rotPred_eq (d : Fin M.dartCount) :
    (⟨rotPred M well d.val,rotPred_lt M well d.isLt⟩ : Fin M.dartCount) = (M.rotationPermutation well).symm d :=
  Fin.ext (by simp [rotPred])

/-- The face predecessor of the face successor is the dart. -/
theorem facePred_faceNext (d : ℕ) (hd : d < M.dartCount) : facePred M well (faceNext M d) = d := by
  have back : (M.facePermutation well).symm (M.faceRotation ⟨d,hd⟩) = ⟨d,hd⟩ := by
    rw [← MapCode.facePermutation_apply M well,Equiv.symm_apply_apply]
  simp [facePred,faceNext,hd,back]

/-- The face successor of the face predecessor is the dart. -/
theorem faceNext_facePred (d : ℕ) (hd : d < M.dartCount) : faceNext M (facePred M well d) = d := by
  have back : M.faceRotation ((M.facePermutation well).symm ⟨d,hd⟩) = ⟨d,hd⟩ := by
    rw [← MapCode.facePermutation_apply M well,Equiv.apply_symm_apply]
  simp [facePred,faceNext,hd,back]

/-- The rotation predecessor of the rotation of a dart is the dart. -/
theorem rotPred_rot (d : Fin M.dartCount) : rotPred M well (M.rotation d).val = d.val := by
  have back : (M.rotationPermutation well).symm (M.rotation d) = d := by
    rw [← MapCode.rotationPermutation_apply M well,Equiv.symm_apply_apply]
  simp [rotPred,back]

/-- The rotation of the rotation predecessor of a dart is the dart. -/
theorem rot_rotPred (d : Fin M.dartCount) :
    (M.rotation ⟨rotPred M well d.val,rotPred_lt M well d.isLt⟩).val = d.val := by
  rw [rotPred_eq,← MapCode.rotationPermutation_apply M well,Equiv.apply_symm_apply]

include well in
/-- Pairing twice gives the dart back. -/
theorem pairOf_pairOf (d : ℕ) (hd : d < M.dartCount) : pairOf M (pairOf M d) = d := by
  have := well.2.1 ⟨d,hd⟩
  simp [pairOf,hd,this]

/-- The rotation predecessor of the pair is injective. -/
theorem rotPred_pairOf_injective {b b' : ℕ} (h : b < M.dartCount) (h' : b' < M.dartCount)
    (eq : rotPred M well (pairOf M b) = rotPred M well (pairOf M b')) : b = b' := by
  have p := pairOf_lt M h
  have p' := pairOf_lt M h'
  have e1 := rot_rotPred M well ⟨_,p⟩
  have e2 := rot_rotPred M well ⟨_,p'⟩
  have same : (⟨rotPred M well (pairOf M b),rotPred_lt M well p⟩ : Fin M.dartCount) =
      ⟨rotPred M well (pairOf M b'),rotPred_lt M well p'⟩ := Fin.ext eq
  have r : pairOf M b = pairOf M b' :=
    e1.symm.trans ((congrArg (fun d => (M.rotation d).val) same).trans e2)
  rw [← pairOf_pairOf M well b h,r,pairOf_pairOf M well b' h']

/-- A colouring flipped by the pairing is flipped at the pair. -/
theorem dartCol_pairOf (f : Fin M.dartCount → Bool) (hf : ∀ d, f (M.pairing d) = !f d) (d : ℕ)
    (hd : d < M.dartCount) : dartCol M f (pairOf M d) = !dartCol M f d := by
  simp only [dartCol,pairOf_lt M hd,hd,dite_true]
  simp only [pairOf,hd,dite_true,Fin.eta]
  exact hf ⟨d,hd⟩

/-- A colouring flipped by the rotation is flipped at the rotation predecessor. -/
theorem dartCol_rotPred (f : Fin M.dartCount → Bool) (hf : ∀ d, f (M.rotation d) = !f d) (d : ℕ)
    (hd : d < M.dartCount) : dartCol M f (rotPred M well d) = !dartCol M f d := by
  have back := hf ((M.rotationPermutation well).symm ⟨d,hd⟩)
  rw [← MapCode.rotationPermutation_apply M well,Equiv.apply_symm_apply] at back
  have e := rotPred_eq M well ⟨d,hd⟩
  simp only [dartCol,rotPred_lt M well hd,hd,dite_true]
  rw [e,back,Bool.not_not]

/-- A colouring kept by the rotation is kept at the rotation predecessor. -/
theorem dartCol_rotPred_same (f : Fin M.dartCount → Bool) (hf : ∀ d, f (M.rotation d) = f d) (d : ℕ)
    (hd : d < M.dartCount) : dartCol M f (rotPred M well d) = dartCol M f d := by
  have back := hf ((M.rotationPermutation well).symm ⟨d,hd⟩)
  rw [← MapCode.rotationPermutation_apply M well,Equiv.apply_symm_apply] at back
  have e := rotPred_eq M well ⟨d,hd⟩
  simp only [dartCol,rotPred_lt M well hd,hd,dite_true]
  rw [e,back]

variable {M well}

/-- The colours of a checkerboard colouring of a map, read on its darts. -/
theorem colour_rotation (C : (M.componentPermutationSystem well).CheckerboardColouring) (d : Fin M.dartCount) :
    C.faceColour (M.rotation d) = !C.faceColour d :=
  C.colour_at_next_vertex d

/-- The pairing flips the face colour. -/
theorem colour_pairing (C : (M.componentPermutationSystem well).CheckerboardColouring) (d : Fin M.dartCount) :
    C.faceColour (M.pairing d) = !C.faceColour d :=
  C.colourAcrossEdge d

/-- The face rotation keeps the face colour. -/
theorem colour_face (C : (M.componentPermutationSystem well).CheckerboardColouring) (d : Fin M.dartCount) :
    C.faceColour (M.faceRotation d) = C.faceColour d :=
  C.colourAtFace d

/-- The rotation keeps the shore. -/
theorem shore_rotation (C : (M.componentPermutationSystem well).CheckerboardColouring) (d : Fin M.dartCount) :
    C.shore (M.rotation d) = C.shore d :=
  C.shoreAtVertex d

/-- The pairing flips the shore. -/
theorem shore_pairing (C : (M.componentPermutationSystem well).CheckerboardColouring) (d : Fin M.dartCount) :
    C.shore (M.pairing d) = !C.shore d :=
  C.shoreAcrossEdge d

end SeedMap

open SymPlGH.Record.Direct.SeedMap

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- The plane input of a connected input. -/
abbrev seedGraph (x : Input D) : PlaneInput := x.val.val.val.val.graph

/-- The black darts of a site, in rotation order. -/
def siteBlacks (x : Input D) (v : PublicExteriorSite (seedGraph x)) : List ℕ :=
  ((checkerboardOriginalSiteRow (seedGraph x) v).reverse.filter (computedCheckerboardBit (board D x))).map Fin.val

/-- The sites of an input: the left vertices, then the right vertices. -/
def seedSites (x : Input D) : List (PublicExteriorSite (seedGraph x)) :=
  (List.finRange (seedGraph x).val.leftVertices).map Sum.inl ++ (List.finRange (seedGraph x).val.rightVertices).map Sum.inr

/-- The seed vertex of a site with the index `state` of its normalized state. -/
def seedVertexOf (x : Input D) (state : PublicExteriorSite (seedGraph x) → ℕ) (v : PublicExteriorSite (seedGraph x)) :
    SeedVertex :=
  ⟨shoreSide v,state v,(siteBlacks x v).headD 0,(siteBlacks x v).tail⟩

/-- **The seed plan of an input** (Lemma 14.13): one vertex per site; the corner of a black dart
reads the host ribbon written after the previous black dart of its face; one edge coupon for every
black dart `b` at the shore R, joining the white angle after `b` and the white angle after the
black dart before the other end of the edge of `b`. -/
def seedPlanOf (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) : SeedPlan :=
  let verts := (seedSites x).map (seedVertexOf x state)
  let first : ℕ → Bool := fun d => verts.any fun v => v.first == d
  { verts := verts
    hin := fun d => if first (facePred (board D x) well d) then nm 7 (facePred (board D x) well d)
      else nm 8 (facePred (board D x) well d)
    edges := ((seedSites x).filter (fun v => shoreSide v)).flatMap fun v =>
      (siteBlacks x v).map fun b => (b,rotPred (board D x) well (pairOf (board D x) b)) }

/-- A dart is a site black exactly when it is a black dart at that site. -/
theorem mem_siteBlacks (x : Input D) (v : PublicExteriorSite (seedGraph x)) (d : ℕ) :
    d ∈ siteBlacks x v ↔ ∃ h : d < (board D x).dartCount,
      computedCheckerboardBit (board D x) ⟨d,h⟩ = true ∧ publicBlockFaceHost (seedGraph x) ⟨d,h⟩ = v := by
  simp only [siteBlacks,List.mem_map,List.mem_filter,List.mem_reverse,mem_checkerboardOriginalSiteRow]
  constructor
  · rintro ⟨e,⟨host,black⟩,rfl⟩
    exact ⟨e.isLt,black,host⟩
  · rintro ⟨h,black,host⟩
    exact ⟨⟨d,h⟩,⟨host,black⟩,rfl⟩

/-- The site blacks have no repeats. -/
theorem siteBlacks_nodup (x : Input D) (v : PublicExteriorSite (seedGraph x)) : (siteBlacks x v).Nodup :=
  List.Nodup.map Fin.val_injective (List.Nodup.filter _ (List.nodup_reverse.mpr
    (checkerboardOriginalSiteRow_nodup (seedGraph x) v)))

/-- The seed sites have no repeats. -/
theorem seedSites_nodup (x : Input D) : (seedSites x).Nodup := by
  unfold seedSites
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map Sum.inl_injective,
    (List.nodup_finRange _).map Sum.inr_injective,?_⟩
  intro a ha b hb e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  cases e

/-- Every vertex is a seed site. -/
theorem mem_seedSites (x : Input D) (v : PublicExteriorSite (seedGraph x)) : v ∈ seedSites x := by
  unfold seedSites
  cases v with
  | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))

/-- The checkerboard colouring of the public map of an input (shores and computed face colours). -/
def seedColouring (x : Input D) :
    ((board D x).componentPermutationSystem (x.val.property.1).1).CheckerboardColouring :=
  publicBlockCheckerboardColouring (seedGraph x) (x.val.property.1).1
    ((fieldedEvenCheckerboardSeedProgram D.residuePalette).run x.val.val).val.success

/-- The face colour of the colouring is the computed checkerboard bit. -/
theorem seedColouring_faceColour (x : Input D) :
    (seedColouring x).faceColour = computedCheckerboardBit (board D x) := rfl

/-- The face colour of a dart (`false` off the map). -/
def dartBlack (x : Input D) : ℕ → Bool := dartCol (board D x) (computedCheckerboardBit (board D x))

/-- The shore of the site of a dart (`false` off the map). -/
def dartShore (x : Input D) : ℕ → Bool :=
  dartCol (board D x) fun d => shoreSide (publicBlockFaceHost (seedGraph x) d)

/-- The rotation flips the checkerboard colour. -/
theorem black_rotation (x : Input D) (d : Fin (board D x).dartCount) :
    computedCheckerboardBit (board D x) ((board D x).rotation d) = !computedCheckerboardBit (board D x) d := by
  rw [← seedColouring_faceColour]; exact colour_rotation (seedColouring x) d

/-- The pairing flips the checkerboard colour. -/
theorem black_pairing (x : Input D) (d : Fin (board D x).dartCount) :
    computedCheckerboardBit (board D x) ((board D x).pairing d) = !computedCheckerboardBit (board D x) d := by
  rw [← seedColouring_faceColour]; exact colour_pairing (seedColouring x) d

/-- The face rotation keeps the checkerboard colour. -/
theorem black_face (x : Input D) (d : Fin (board D x).dartCount) :
    computedCheckerboardBit (board D x) ((board D x).faceRotation d) = computedCheckerboardBit (board D x) d := by
  rw [← seedColouring_faceColour]; exact colour_face (seedColouring x) d

/-- The rotation keeps the shore of the face host. -/
theorem host_shore_rotation (x : Input D) (d : Fin (board D x).dartCount) :
    shoreSide (publicBlockFaceHost (seedGraph x) ((board D x).rotation d)) =
      shoreSide (publicBlockFaceHost (seedGraph x) d) :=
  shore_rotation (seedColouring x) d

/-- The pairing flips the shore of the face host. -/
theorem host_shore_pairing (x : Input D) (d : Fin (board D x).dartCount) :
    shoreSide (publicBlockFaceHost (seedGraph x) ((board D x).pairing d)) =
      !shoreSide (publicBlockFaceHost (seedGraph x) d) :=
  shore_pairing (seedColouring x) d

/-- A list of pairs, read pair by pair, is a rearrangement of the first entries followed by the
second entries. -/
theorem flatMap_pairs_perm {α : Type} : ∀ l : List (α × α),
    (l.flatMap fun e => [e.1,e.2]).Perm (l.map Prod.fst ++ l.map Prod.snd)
  | [] => List.Perm.refl _
  | e :: l => by
      simp only [List.flatMap_cons,List.map_cons,List.cons_append]
      refine List.Perm.cons _ ?_
      exact ((flatMap_pairs_perm l).cons e.2).trans List.perm_middle.symm

/-- With a black dart at every site, the darts of the seed vertex of a site are its black darts. -/
theorem seedVertexOf_darts (x : Input D) (state : PublicExteriorSite (seedGraph x) → ℕ)
    (v : PublicExteriorSite (seedGraph x)) (live : siteBlacks x v ≠ []) :
    (seedVertexOf x state v).darts = siteBlacks x v := by
  obtain ⟨h,t,eq⟩ := List.exists_cons_of_ne_nil live
  simp [seedVertexOf,SeedVertex.darts,eq]

/-- The darts of the seed plan are the blacks of its sites. -/
theorem seedPlanOf_allDarts (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ []) :
    (seedPlanOf x well nm state).allDarts = (seedSites x).flatMap (siteBlacks x) := by
  simp only [SeedPlan.allDarts,seedPlanOf,List.flatMap_map]
  exact List.flatMap_congr fun v _ => seedVertexOf_darts x state v (live v)

/-- A dart is a dart of the seed plan exactly when it is a black dart of the board. -/
theorem mem_allDarts_seed (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ []) (d : ℕ) :
    d ∈ (seedPlanOf x well nm state).allDarts ↔
      ∃ h : d < (board D x).dartCount, computedCheckerboardBit (board D x) ⟨d,h⟩ = true := by
  rw [seedPlanOf_allDarts x well nm state live,List.mem_flatMap]
  constructor
  · rintro ⟨v,_,hv⟩
    obtain ⟨h,black,_⟩ := (mem_siteBlacks x v d).mp hv
    exact ⟨h,black⟩
  · rintro ⟨h,black⟩
    exact ⟨publicBlockFaceHost (seedGraph x) ⟨d,h⟩,mem_seedSites x _,(mem_siteBlacks x _ d).mpr ⟨h,black,rfl⟩⟩

/-- The darts of the vertices of the seed plan have no repeats. -/
theorem seedPlanOf_darts_nodup (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ []) :
    ((seedPlanOf x well nm state).verts.flatMap SeedVertex.darts).Nodup := by
  have := seedPlanOf_allDarts x well nm state live
  unfold SeedPlan.allDarts at this
  rw [this]
  refine List.nodup_flatMap.mpr ⟨fun v _ => siteBlacks_nodup x v,?_⟩
  refine (seedSites_nodup x).pairwise_of_forall_ne fun a _ b _ ne d hda hdb => ne ?_
  obtain ⟨h,_,ha⟩ := (mem_siteBlacks x a d).mp hda
  obtain ⟨h',_,hb⟩ := (mem_siteBlacks x b d).mp hdb
  exact ha.symm.trans hb

/-- **The host ribbons close into the black faces** for the plan of an input, with `nx` the face
successor. -/
theorem seedPlanOf_cycles (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ []) :
    (seedPlanOf x well nm state).Cycles nm (faceNext (board D x)) := by
  set S := seedPlanOf x well nm state
  have nd : S.allDarts.Nodup := seedPlanOf_darts_nodup x well nm state live
  have mem := mem_allDarts_seed x well nm state live
  refine ⟨?_,fun d hd => ?_⟩
  · refine (List.perm_ext_iff_of_nodup (nd.map_on fun a ha b hb h => ?_) nd).mpr fun e => ?_
    · obtain ⟨ha',_⟩ := (mem a).mp ha
      obtain ⟨hb',_⟩ := (mem b).mp hb
      rw [← facePred_faceNext (board D x) well a ha',h,facePred_faceNext (board D x) well b hb']
    · constructor
      · intro he
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
        obtain ⟨h,black⟩ := (mem d).mp hd
        refine (mem _).mpr ⟨faceNext_lt (board D x) h,?_⟩
        have := black_face x ⟨d,h⟩
        simp only [faceNext,h,dite_true,Fin.eta]
        rw [this,black]
      · intro he
        obtain ⟨h,black⟩ := (mem e).mp he
        refine List.mem_map.mpr ⟨facePred (board D x) well e,(mem _).mpr ⟨facePred_lt (board D x) well h,?_⟩,
          faceNext_facePred (board D x) well e h⟩
        have back := black_face x (((board D x).facePermutation well).symm ⟨e,h⟩)
        have eq : (board D x).faceRotation (((board D x).facePermutation well).symm ⟨e,h⟩) = ⟨e,h⟩ := by
          rw [← MapCode.facePermutation_apply (board D x) well,Equiv.apply_symm_apply]
        rw [eq,black] at back
        simp only [facePred,h,dite_true,Fin.eta]
        exact back.symm
  · obtain ⟨h,_⟩ := (mem d).mp hd
    simp only [S,seedPlanOf,SeedPlan.hout,SeedPlan.isFirst,facePred_faceNext (board D x) well d h]

/-- The pair of a dart has the other colour. -/
theorem dartBlack_pairOf (x : Input D) (d : ℕ) (hd : d < (board D x).dartCount) :
    dartBlack x (pairOf (board D x) d) = !dartBlack x d :=
  dartCol_pairOf (board D x) _ (black_pairing x) d hd

/-- The rotation predecessor of a dart has the other colour. -/
theorem dartBlack_rotPred (x : Input D) (well : (board D x).WellFormed) (d : ℕ) (hd : d < (board D x).dartCount) :
    dartBlack x (rotPred (board D x) well d) = !dartBlack x d :=
  dartCol_rotPred (board D x) well _ (black_rotation x) d hd

/-- The pair of a dart has the other shore. -/
theorem dartShore_pairOf (x : Input D) (d : ℕ) (hd : d < (board D x).dartCount) :
    dartShore x (pairOf (board D x) d) = !dartShore x d :=
  dartCol_pairOf (board D x) _ (host_shore_pairing x) d hd

/-- The rotation predecessor of a dart has the same shore. -/
theorem dartShore_rotPred (x : Input D) (well : (board D x).WellFormed) (d : ℕ) (hd : d < (board D x).dartCount) :
    dartShore x (rotPred (board D x) well d) = dartShore x d :=
  dartCol_rotPred_same (board D x) well _ (host_shore_rotation x) d hd

/-- The colour of a dart in range is its checkerboard colour. -/
theorem dartBlack_of_lt (x : Input D) {d : ℕ} (h : d < (board D x).dartCount) :
    dartBlack x d = computedCheckerboardBit (board D x) ⟨d,h⟩ := by
  simp [dartBlack,dartCol,h]

/-- The shore of a dart in range is the shore of its face host. -/
theorem dartShore_of_lt (x : Input D) {d : ℕ} (h : d < (board D x).dartCount) :
    dartShore x d = shoreSide (publicBlockFaceHost (seedGraph x) ⟨d,h⟩) := by
  simp [dartShore,dartCol,h]

/-- A dart is a site black exactly when it is black and its face host is that site. -/
theorem mem_siteBlacks' (x : Input D) (v : PublicExteriorSite (seedGraph x)) (d : ℕ) :
    d ∈ siteBlacks x v ↔ d < (board D x).dartCount ∧ dartBlack x d = true ∧
      ∃ h : d < (board D x).dartCount, publicBlockFaceHost (seedGraph x) ⟨d,h⟩ = v := by
  rw [mem_siteBlacks]
  constructor
  · rintro ⟨h,black,host⟩
    exact ⟨h,by rw [dartBlack_of_lt x h]; exact black,h,host⟩
  · rintro ⟨h,black,_,host⟩
    exact ⟨h,by rw [dartBlack_of_lt x h] at black; exact black,host⟩

/-- The black darts at the shore `s`. -/
def shoreBlacks (x : Input D) (s : Bool) : List ℕ :=
  ((seedSites x).filter fun v => shoreSide v = s).flatMap (siteBlacks x)

/-- A dart is a shore black exactly when it is black on that shore. -/
theorem mem_shoreBlacks (x : Input D) (s : Bool) (d : ℕ) :
    d ∈ shoreBlacks x s ↔ d < (board D x).dartCount ∧ dartBlack x d = true ∧ dartShore x d = s := by
  simp only [shoreBlacks,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,mem_siteBlacks']
  constructor
  · rintro ⟨v,⟨_,hv⟩,h,black,h',host⟩
    exact ⟨h,black,by rw [dartShore_of_lt x h,host,hv]⟩
  · rintro ⟨h,black,shore⟩
    refine ⟨publicBlockFaceHost (seedGraph x) ⟨d,h⟩,⟨mem_seedSites x _,?_⟩,h,black,h,rfl⟩
    rw [dartShore_of_lt x h] at shore
    exact shore

/-- The shore blacks have no repeats. -/
theorem shoreBlacks_nodup (x : Input D) (s : Bool) : (shoreBlacks x s).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun v _ => siteBlacks_nodup x v,?_⟩
  refine ((seedSites_nodup x).filter _).pairwise_of_forall_ne fun a _ b _ ne d hda hdb => ne ?_
  obtain ⟨_,_,h,ha⟩ := (mem_siteBlacks' x a d).mp hda
  obtain ⟨_,_,h',hb⟩ := (mem_siteBlacks' x b d).mp hdb
  exact ha.symm.trans hb

/-- The edges of the plan of an input are the black darts of the shore R with their partners. -/
theorem seedPlanOf_edges (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) :
    (seedPlanOf x well nm state).edges =
      (shoreBlacks x true).map fun b => (b,rotPred (board D x) well (pairOf (board D x) b)) := by
  simp only [seedPlanOf,shoreBlacks,List.map_flatMap]
  congr 1

/-- The partner of a black dart of the shore R: the black dart before the other end of its edge. -/
theorem partner_mem (x : Input D) (well : (board D x).WellFormed) {b : ℕ} (hb : b ∈ shoreBlacks x true) :
    rotPred (board D x) well (pairOf (board D x) b) ∈ shoreBlacks x false := by
  obtain ⟨h,black,shore⟩ := (mem_shoreBlacks x true b).mp hb
  have hp := pairOf_lt (board D x) h
  refine (mem_shoreBlacks x false _).mpr ⟨rotPred_lt (board D x) well hp,?_,?_⟩
  · rw [dartBlack_rotPred x well _ hp,dartBlack_pairOf x b h,black]; rfl
  · rw [dartShore_rotPred x well _ hp,dartShore_pairOf x b h,shore]; rfl

/-- The partner map on the right shore blacks is injective. -/
theorem partner_injective (x : Input D) (well : (board D x).WellFormed) {b b' : ℕ} (hb : b ∈ shoreBlacks x true)
    (hb' : b' ∈ shoreBlacks x true)
    (eq : rotPred (board D x) well (pairOf (board D x) b) = rotPred (board D x) well (pairOf (board D x) b')) :
    b = b' := by
  obtain ⟨h,_,_⟩ := (mem_shoreBlacks x true b).mp hb
  obtain ⟨h',_,_⟩ := (mem_shoreBlacks x true b').mp hb'
  exact rotPred_pairOf_injective (board D x) well h h' eq

/-- Every left shore black is the partner of a right shore black. -/
theorem partner_surjective (x : Input D) (well : (board D x).WellFormed) {a : ℕ} (ha : a ∈ shoreBlacks x false) :
    ∃ b ∈ shoreBlacks x true, rotPred (board D x) well (pairOf (board D x) b) = a := by
  obtain ⟨h,black,shore⟩ := (mem_shoreBlacks x false a).mp ha
  let r := (board D x).rotation ⟨a,h⟩
  have rb : dartBlack x r.val = false := by
    rw [dartBlack_of_lt x r.isLt,Fin.eta,black_rotation x ⟨a,h⟩]
    rw [dartBlack_of_lt x h] at black
    rw [black]; rfl
  have rs : dartShore x r.val = false := by
    rw [dartShore_of_lt x r.isLt,Fin.eta,host_shore_rotation x ⟨a,h⟩]
    rw [dartShore_of_lt x h] at shore
    exact shore
  refine ⟨pairOf (board D x) r.val,(mem_shoreBlacks x true _).mpr ⟨pairOf_lt (board D x) r.isLt,?_,?_⟩,?_⟩
  · rw [dartBlack_pairOf x _ r.isLt,rb]; rfl
  · rw [dartShore_pairOf x _ r.isLt,rs]; rfl
  · rw [pairOf_pairOf (board D x) well _ r.isLt]
    exact rotPred_rot (board D x) well ⟨a,h⟩

/-- The vertex at an index of the seed plan is the seed vertex of the site there. -/
theorem seedPlanOf_verts_get (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (i : ℕ) (hi : i < (seedPlanOf x well nm state).verts.length) :
    (seedPlanOf x well nm state).verts[i] =
      seedVertexOf x state ((seedSites x)[i]'(by simpa [seedPlanOf] using hi)) := by
  simp [seedPlanOf]

/-- The shore of a dart of the seed plan is its shore. -/
theorem seedPlanOf_shOf (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ []) {d : ℕ}
    (hd : d ∈ (seedPlanOf x well nm state).allDarts) : (seedPlanOf x well nm state).shOf d = dartShore x d := by
  set S := seedPlanOf x well nm state
  obtain ⟨i,hi⟩ := S.mem_allDarts hd
  rw [S.shOf_dart (seedPlanOf_darts_nodup x well nm state live) i d hi]
  have vi := seedPlanOf_verts_get x well nm state i.val i.isLt
  change S.verts[i.val] = _ at vi
  change d ∈ S.verts[i.val].darts at hi
  change S.verts[i.val].shore = _
  rw [vi] at hi ⊢
  rw [seedVertexOf_darts x state _ (live _)] at hi
  obtain ⟨_,_,h,host⟩ := (mem_siteBlacks' x _ d).mp hi
  rw [dartShore_of_lt x h,host]
  rfl

/-- **The edges of `E_-` pair the black darts** for the plan of an input. -/
theorem seedPlanOf_pairing (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (live : ∀ v, siteBlacks x v ≠ []) :
    (seedPlanOf x well nm state).Pairing := by
  set S := seedPlanOf x well nm state
  have edges := seedPlanOf_edges x well nm state
  have nd : S.allDarts.Nodup := seedPlanOf_darts_nodup x well nm state live
  have mem := mem_allDarts_seed x well nm state live
  let g := fun b => rotPred (board D x) well (pairOf (board D x) b)
  have pairsPerm : (S.edges.flatMap fun e => [e.1,e.2]).Perm (shoreBlacks x true ++ (shoreBlacks x true).map g) := by
    have := flatMap_pairs_perm S.edges
    rw [edges] at this ⊢
    simpa [List.map_map,Function.comp_def] using this
  have rightNd := shoreBlacks_nodup x true
  have imageNd : ((shoreBlacks x true).map g).Nodup :=
    rightNd.map_on fun a ha b hb h => partner_injective x well ha hb h
  have appendNd : (shoreBlacks x true ++ (shoreBlacks x true).map g).Nodup := by
    refine List.nodup_append.mpr ⟨rightNd,imageNd,fun a ha b hb e => ?_⟩
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
    have s1 := ((mem_shoreBlacks x false _).mp (partner_mem x well hb')).2.2
    have s2 := ((mem_shoreBlacks x true _).mp (e ▸ ha)).2.2
    rw [s1] at s2
    exact Bool.false_ne_true s2
  have blackOf : ∀ {d : ℕ} (h : d < (board D x).dartCount), dartBlack x d = true →
      computedCheckerboardBit (board D x) ⟨d,h⟩ = true := fun h b => by rwa [dartBlack_of_lt x h] at b
  refine ⟨pairsPerm.trans ((List.perm_ext_iff_of_nodup appendNd nd).mpr fun d => ?_),fun e he => ?_,fun e he => ?_⟩
  · rw [mem d,List.mem_append]
    constructor
    · rintro (hd | hd)
      · obtain ⟨h,black,_⟩ := (mem_shoreBlacks x true d).mp hd
        exact ⟨h,blackOf h black⟩
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
        obtain ⟨h,black,_⟩ := (mem_shoreBlacks x false _).mp (partner_mem x well hb)
        exact ⟨h,blackOf h black⟩
    · rintro ⟨h,black⟩
      have db : dartBlack x d = true := by rw [dartBlack_of_lt x h]; exact black
      cases hs : dartShore x d
      · obtain ⟨b,hb,rfl⟩ := partner_surjective x well ((mem_shoreBlacks x false d).mpr ⟨h,db,hs⟩)
        exact Or.inr (List.mem_map_of_mem hb)
      · exact Or.inl ((mem_shoreBlacks x true d).mpr ⟨h,db,hs⟩)
  · rw [edges] at he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    obtain ⟨h,black,shore⟩ := (mem_shoreBlacks x true b).mp hb
    rw [seedPlanOf_shOf x well nm state live ((mem b).mpr ⟨h,blackOf h black⟩)]
    exact shore
  · rw [edges] at he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    obtain ⟨h,black,shore⟩ := (mem_shoreBlacks x false _).mp (partner_mem x well hb)
    rw [seedPlanOf_shOf x well nm state live ((mem _).mpr ⟨h,blackOf h black⟩)]
    exact shore

end SymPlGH.Record.Direct
