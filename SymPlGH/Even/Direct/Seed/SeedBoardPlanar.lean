module

public import SymPlGH.Even.Direct.CyclicRows

/-!
# The seed drawing is plane

Lemmas 14.23 and 14.13 (Section 14): the seed drawing of an input reduces, by
contractions of its gadgets, deletions of the strips' loops and of the empty digons of the edge
coupons, to the public plane map of the input: a black dart of the map is read as the host ribbon
written after its corner, a white dart as the host ribbon read by the corner of the next black
dart of its site (`boardRead`). The public map is plane, so the seed drawing is plane
(`seed_isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

/-- The face predecessor of the face rotation of a dart is the dart. -/
theorem SeedMap.facePred_faceRotation (M : MapCode) (well : M.WellFormed) (d : Fin M.dartCount) :
    facePred M well (M.faceRotation d).val = d.val := by
  have := facePred_faceNext M well d.val d.isLt
  simpa [faceNext] using this

/-- The host outputs are injective. -/
theorem SeedPlan.hout_inj (nm : ℕ → ℕ → ℕ) (S : SeedPlan) (inj : NamesInj nm) {a b : ℕ}
    (h : S.hout nm a = S.hout nm b) : a = b := by
  unfold SeedPlan.hout at h
  split_ifs at h <;> exact (inj _ _ _ _ (by norm_num) (by norm_num) h).2

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- The row of a site of the public map: its darts in rotation order. -/
def boardRow (x : Input D) (u : PublicExteriorSite (seedGraph x)) : List (Fin (board D x).dartCount) :=
  (checkerboardOriginalSiteRow (seedGraph x) u).reverse

/-- A board row is one of the board rows. -/
theorem boardRow_mem (x : Input D) (u : PublicExteriorSite (seedGraph x)) : boardRow x u ∈ boardRows x :=
  List.mem_map_of_mem (mem_seedSites x u)

/-- A board row has no repeats. -/
theorem boardRow_nodup (x : Input D) (well : (board D x).WellFormed) (u : PublicExteriorSite (seedGraph x)) :
    (boardRow x u).Nodup :=
  (List.nodup_flatten.mp (board_vertexRows x well).nodup).1 _ (boardRow_mem x u)

/-- A board row follows the rotation of the board. -/
theorem boardRow_follows (x : Input D) (well : (board D x).WellFormed) (u : PublicExteriorSite (seedGraph x)) :
    ∀ d ∈ boardRow x u, (boardRow x u).formPerm d = (board D x).rotation d :=
  (board_vertexRows x well).follows _ (boardRow_mem x u)

/-- A dart is in the board row of a host exactly when its face host is that host. -/
theorem mem_boardRow (x : Input D) (u : PublicExteriorSite (seedGraph x)) (d : Fin (board D x).dartCount) :
    d ∈ boardRow x u ↔ publicBlockFaceHost (seedGraph x) d = u := by
  rw [boardRow,List.mem_reverse,mem_checkerboardOriginalSiteRow]

/-- The site blacks are the black darts of the board row. -/
theorem siteBlacks_eq (x : Input D) (u : PublicExteriorSite (seedGraph x)) :
    siteBlacks x u = ((boardRow x u).filter (computedCheckerboardBit (board D x))).map Fin.val := by
  unfold siteBlacks boardRow
  rfl

set_option maxHeartbeats 800000 in
/-- **The edges of `E_-` of the seed close empty digons**: the black dart after the partner `p`
of `b` at its site is `rot (rot p) = rot (pair b)`, whose corner reads the host ribbon written
after `b`. -/
theorem seed_edgeAt (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) :
    ∀ e ∈ (seedPlanOf x well nm state).edges, (seedPlanOf x well nm state).EdgeAt nm e := by
  intro e he
  rw [seedPlanOf_edges] at he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  obtain ⟨h,black,shore⟩ := (mem_shoreBlacks x true b).mp hb
  have pmem := partner_mem x well hb
  obtain ⟨hp,pblack,pshore⟩ := (mem_shoreBlacks x false _).mp pmem
  have rotP : (board D x).rotation ⟨_,hp⟩ = (board D x).pairing ⟨b,h⟩ := by
    rw [← pairOf_eq x h]
    exact SeedMap.rotation_rotPred (board D x) well (pairOf_lt (board D x) h)
  have pb : computedCheckerboardBit (board D x) ⟨_,hp⟩ = true := by rw [← dartBlack_of_lt x hp]; exact pblack
  let u1 := publicBlockFaceHost (seedGraph x) ⟨b,h⟩
  let u2 := publicBlockFaceHost (seedGraph x) ⟨_,hp⟩
  refine ⟨seedVertexOf x state u1,List.mem_map_of_mem (mem_seedSites x _),seedVertexOf x state u2,
    List.mem_map_of_mem (mem_seedSites x _),fun heq => ?_,?_,?_⟩
  · have := congrArg SeedVertex.shore heq
    simp only [seedVertexOf] at this
    rw [dartShore_of_lt x h] at shore
    rw [dartShore_of_lt x hp] at pshore
    change shoreSide u1 = true at shore
    change shoreSide u2 = false at pshore
    rw [this,pshore] at shore
    exact Bool.false_ne_true shore
  · rw [seedVertexOf_darts x state _ (seed_live x _)]
    exact (mem_siteBlacks x u1 b).mpr ⟨h,by rw [← dartBlack_of_lt x h]; exact black,rfl⟩
  · obtain ⟨m,hm,hd⟩ := filter_next (computedCheckerboardBit (board D x)) (black_rotation x)
      (boardRow_nodup x well u2) (boardRow_follows x well u2) ((mem_boardRow x u2 _).mpr rfl) pb
    refine ⟨m.map Fin.val,?_,?_⟩
    · rw [seedVertexOf_darts x state _ (seed_live x _),siteBlacks_eq]
      simpa using hm.map Fin.val
    · have head : (m.map Fin.val).headD (rotPred (board D x) well (pairOf (board D x) b)) =
          ((board D x).rotation ((board D x).rotation ⟨_,hp⟩)).val := by
        rw [← hd]
        cases m <;> rfl
      rw [head,rotP,seed_hin,← SeedMap.faceRotation_eq,SeedMap.facePred_faceRotation]

/-- The ends of the edges of `E_-` of the seed are the black darts, each once. -/
theorem seed_ends (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) :
    ((seedPlanOf x well nm state).edges.flatMap fun e => [e.1,e.2]).Nodup ∧
      ∀ v ∈ (seedPlanOf x well nm state).verts, ∀ d ∈ v.darts,
        d ∈ (seedPlanOf x well nm state).edges.flatMap fun e => [e.1,e.2] := by
  have pairing := seedPlanOf_pairing x well nm state (seed_live x)
  have nd := seedPlanOf_darts_nodup x well nm state (seed_live x)
  exact ⟨pairing.perm.nodup_iff.mpr nd,fun v hv d hd => pairing.perm.symm.subset (List.mem_flatMap.mpr ⟨v,hv,hd⟩)⟩

/-- **The reading of the public map in the seed drawing**: a black dart is the host ribbon written
after its corner, a white dart the host ribbon read by the corner of the next black dart. -/
def boardRead (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (d : Fin (board D x).dartCount) : ℕ × Bool :=
  if computedCheckerboardBit (board D x) d = true then ((seedPlanOf x well nm state).hout nm d.val,true)
  else ((seedPlanOf x well nm state).hin ((board D x).rotation d).val,false)

/-- Reading the board is injective. -/
theorem boardRead_injective (x : Input D) (well : (board D x).WellFormed) {nm : ℕ → ℕ → ℕ} (inj : NamesInj nm)
    (state : PublicExteriorSite (seedGraph x) → ℕ) : Function.Injective (boardRead x well nm state) := by
  intro a b h
  unfold boardRead at h
  split_ifs at h with ca cb cb
  · exact Fin.ext ((seedPlanOf x well nm state).hout_inj nm inj (Prod.ext_iff.mp h).1)
  · simp at h
  · simp at h
  · have e := (seedPlanOf x well nm state).hout_inj nm inj (Prod.ext_iff.mp h).1
    have e2 := congrArg (faceNext (board D x)) e
    rw [faceNext_facePred (board D x) well _ ((board D x).rotation a).isLt,
      faceNext_facePred (board D x) well _ ((board D x).rotation b).isLt] at e2
    exact well.1.1 (Fin.ext e2)

/-- Reading the pair of a dart is flipping the read end. -/
theorem boardRead_pairing (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) (d : Fin (board D x).dartCount) :
    boardRead x well nm state ((board D x).pairing d) = flipEnd (boardRead x well nm state d) := by
  have bp := black_pairing x d
  unfold boardRead flipEnd
  by_cases cd : computedCheckerboardBit (board D x) d = true
  · have cp : computedCheckerboardBit (board D x) ((board D x).pairing d) = false := by rw [bp,cd]; rfl
    simp only [cp,cd,ite_true,Bool.false_eq_true,ite_false,Bool.not_true]
    rw [seed_hin,← SeedMap.faceRotation_eq,SeedMap.facePred_faceRotation]
  · have cd' : computedCheckerboardBit (board D x) d = false := by simpa using cd
    have cp : computedCheckerboardBit (board D x) ((board D x).pairing d) = true := by rw [bp,cd']; rfl
    simp only [cp,cd',ite_true,Bool.false_eq_true,ite_false,Bool.not_false]
    have back : (board D x).rotation d = (board D x).faceRotation ((board D x).pairing d) := by
      rw [SeedMap.faceRotation_eq,well.2.1 d]
    rw [seed_hin,back,SeedMap.facePred_faceRotation]

/-- **The final rows of the seed are the rows of the public map read in the seed.** -/
theorem seed_final_rotated (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) :
    List.Forall₂ List.IsRotated
      ((seedPlanOf x well nm state).verts.map fun v =>
        v.darts.flatMap
            fun d => [((seedPlanOf x well nm state).hin d, false), ((seedPlanOf x well nm state).hout nm d, true)])
      ((boardRows x).map (List.map (boardRead x well nm state))) := by
  set S := seedPlanOf x well nm state
  have verts : S.verts = (seedSites x).map (seedVertexOf x state) := rfl
  have rowsEq : boardRows x = (seedSites x).map (boardRow x) := rfl
  rw [verts,rowsEq,List.map_map,List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  intro u _
  simp only [Function.comp_apply]
  rw [seedVertexOf_darts x state _ (seed_live x u),siteBlacks_eq,List.flatMap_map]
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ (seed_live x u)
  rw [siteBlacks_eq] at hk
  obtain ⟨p,hpf,-⟩ := List.mem_map.mp hk
  obtain ⟨hp,cp⟩ := List.mem_filter.mp hpf
  refine (alternating_read_row (computedCheckerboardBit (board D x)) (black_rotation x) (boardRow_nodup x well u)
    (boardRow_follows x well u) (boardRead x well nm state) (fun d => (S.hin d.val, false))
        (fun d => (S.hout nm d.val, true))
    (fun d cd => by simp [boardRead,cd,S]) (fun d cd => by simp [boardRead,cd,S]) hp cp).symm

/-- **The seed drawing of an input is plane** (Lemmas 14.23 and 14.13). -/
theorem seed_isPlanar {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
    {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
    (E : EntranceCoupons T ι block field) (x : Input D) (well : (board D x).WellFormed)
    (state : PublicExteriorSite (seedGraph x) → ℕ) :
    ((seedPlanOf x well seedName state).macro T E seedName).toMap.IsPlanar := by
  set S := seedPlanOf x well seedName state
  have live := seed_live x
  have darts := seedPlanOf_darts_nodup x well seedName state live
  have labels := S.portLabels seedName T E seedName_inj darts (faceNext (board D x))
    (seedPlanOf_cycles x well seedName state live) (seedPlanOf_pairing x well seedName state live)
  obtain ⟨ℓ,inj,pair,rows⟩ := (S.macro T E seedName).portLabels_read labels
  have ends := seed_ends x well seedName state
  have fin := LabelSteps.rotate_all (p := flipEnd) _ _ (seed_final_rotated x well seedName state) []
  rw [List.append_nil,List.append_nil] at fin
  have steps := (S.seed_steps seedName darts (seed_edgeAt x well seedName state) ends.1 ends.2).trans fin
  have plane := x.val.property.1
  refine (isPlanar_iff_of_labelSteps flipEnd _ ((S.macro T E seedName).toMap_wellFormed labels) ℓ inj pair
    (Macro.toMap_vertexRows _) rows steps (board D x) (boardRead x well seedName state)
    (boardRead_injective x well seedName_inj state) (boardRead_pairing x well seedName state) (boardRows x)
    (board_vertexRows x well) rfl).mpr ?_
  exact ((board D x).isPlanar_iff_isPlane_of_connected plane.2.2.1 plane.2.1).mpr plane

end SymPlGH.Record.Direct
