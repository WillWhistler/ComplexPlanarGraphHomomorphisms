module

public import SymPlGH.Paper.Section14RecordMoveWBClearClearsCanon
public import SymPlGH.Paper.Section14RecordMoveWBClearDiskShape
public import SymPlGH.Paper.Section14RecordMoveWBClearCrossings
public import SymPlGH.Paper.Section14RecordMoveWBClearHang
public import SymPlGH.Paper.Section14RecordMoveWBClearCleanEnd
public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFreePass
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvBound
public import SymPlGH.Paper.Section14RecordLiftCanonDenotes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReadSplit
public import SymPlGH.Paper.Section14RecordMoveWBClearFlipStem

/-!
# The clearing of a white bigon on records (proof of Theorem 14.10, `Clearing`; Lemma 14.23)

Let the record `r`, its trees in normal form, describe the clean unmarked state `st`, and let the lift of `st` at its
white corner `c` have a white bigon at `d`, `i = e d`. The record cleared at the white bigon (`Record.wbClearRec`)
describes the cleaned cleared state, with its disk unrotated on the state's word; it keeps the invariants between the
stages, the dart code, the exponent, the corner and readout leaves and the number of vertex trees; it has at most `2λ`
crossings, at most `λ` more hanging trees, keeps the readout leaves split, and writes at most `28λ + 6` program nodes, three for each crossing counted
in, and `64λ + 70` expression nodes (`wbClearRec_core`). The two clearings cost at most `3λ` program nodes each, and
each pass at most two for each two crossings and readout leaf, and four (`Record.PassCost`); the two cleared trees
leave room for the two crossings of the passes (`clearVertex_crossings_local`, `two_trees_bound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem dartsAt_of_fst {r r' : Record} (h : r'.faces.map Prod.fst = r.faces.map Prod.fst) (x : ℕ) :
    r'.dartsAt x = r.dartsAt x := by
  unfold Record.dartsAt
  have := congrArg (List.map fun l => decide (x ∈ l)) h
  simpa [List.map_map, Function.comp_def] using this

theorem faceGet_fst_of_fst {r r' : Record} (h : r'.faces.map Prod.fst = r.faces.map Prod.fst) (fi : ℕ) :
    (r'.faceGet fi).1 = (r.faceGet fi).1 := by
  have key : ∀ r'' : Record, (r''.faceGet fi).1 = (r''.faces.map Prod.fst).getD fi [] := by
    intro r''
    unfold Record.faceGet
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases r''.faces[fi]? <;> rfl
  rw [key, key, h]

/-- **The clearing of a white bigon on records**, all but the shapes of the two vertex trees. -/
theorem wbClearRec_core
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hK : K.DetachedLocal) (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (laws : KitLaws Kt letters decs) (hrot : ops.rotInv = true) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    {st : OState Dt} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {ds : List Dt} {c d : Dt}
    (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hS : StageInv K letters r)
    (hN : r.TreesNormal) (hF : r.FormsSound K Kt) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d) :
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (Record.wbClearRec ops r (e d).val).graph.count),
      DenotesE Kt K (Record.wbClearRec ops r (e d).val) nm' e' (((st.liftAt c).wbClear Kt d).strip.clean₃ Kt) ∧
      DenotesE Kt K (Record.wbClearRec ops r (e d).val) nm' e' (((st.liftAt c).wbClear Kt d).canon Kt) ∧
      (∀ x, (e' x).val = (e x).val) ∧
      DiskUnrotated K (Record.wbClearRec ops r (e d).val) nm' (e d).val ((st.liftAt c).wbPsX Kt d)
        ((st.liftAt c).wbPsY Kt d)
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d))) ∧
      (Record.wbClearRec ops r (e d).val).hangCount ≤ r.hangCount + r.treeLeaves ∧
      StageInv K letters (Record.wbClearRec ops r (e d).val) ∧
      (Record.wbClearRec ops r (e d).val).FormsSound K Kt ∧
      (Record.wbClearRec ops r (e d).val).graph = r.graph ∧ (Record.wbClearRec ops r (e d).val).q = r.q ∧
      (Record.wbClearRec ops r (e d).val).treeCorners = r.treeCorners ∧
      (Record.wbClearRec ops r (e d).val).treeReadouts = r.treeReadouts ∧
      (Record.wbClearRec ops r (e d).val).vertexTrees.length = r.vertexTrees.length ∧
      (Record.wbClearRec ops r (e d).val).treeCrossings ≤ 2 * r.treeLeaves ∧
      (Record.wbClearRec ops r (e d).val).programNodes + 3 * (Record.wbClearRec ops r (e d).val).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + clearProgramBound r.treeLeaves ∧
      (Record.wbClearRec ops r (e d).val).exprNodes ≤ r.exprNodes + clearExprBound r.treeLeaves ∧
      (r.ReadoutsSplit → (Record.wbClearRec ops r (e d).val).ReadoutsSplit) := by
  set X := st.liftAt c with hX
  have hpX : X.pieces = [.face ds] := hp
  have hdim : K.A.dim = Kt.dim := hD.1
  have hD₀ := denotesE_canon_liftAt hu hcl hp spot hD
  have hL : ∀ x, (e (X.S.left x)).val = r.graph.L (e x).val := fun x => hD₀.2.1.1 x
  have hR : ∀ x, (e (X.S.right x)).val = r.graph.R (e x).val := fun x => hD₀.2.1.2.1 x
  set φd := SymPlGH.Decision.Even.Open.facePerm X.S d with hφ
  have hFd : r.graph.F (e d).val = (e φd).val := by
    show r.graph.L (r.graph.R (e d).val) = _
    rw [← hR, ← hL, hφ]; rfl
  -- the first clearing
  have hu₀ := uinv_canon_of_stateInv hoi.inv hoi.supply hpX
  obtain ⟨v, hv, hdv⟩ := uinv_vert_of_dart hu₀ d
  have hs₁ : ClearSpot r (e d).val := clearSpot_of_denotesE hu₀ hD₀ hS hv hdv h.black_d
    (fun hi => hN.1 _ (List.getElem_mem hi))
  obtain ⟨hS₁, hF₁⟩ := Record.clearVertex_stageInv hK hdim PL M hS hF hs₁
  obtain ⟨nm₁, hD₁⟩ : ∃ nm₁, DenotesE Kt K (r.clearVertex (e d).val) nm₁ (clearEnum r (e d).val e)
      ((wbClearX X d).canon Kt) :=
    clearVertex_canon (wbClearAt_x laws hu hcl spot hoi h) hoi.inv hpX hoi.supply hD₀ hS hK hS.itemsOfTrees
  -- the second clearing
  have hX₁ := WBAt.openInv_wbClearX laws hoi h
  have hu₁ := uinv_canon_of_stateInv hX₁.inv hX₁.supply (ds := ds) hpX
  obtain ⟨v₁, hv₁, hyv₁⟩ := uinv_vert_of_dart hu₁ φd
  have hs₂ : ClearSpot (r.clearVertex (e d).val) (e φd).val :=
    clearSpot_clearVertex hD₀ hN h.not_sameVertex (fun _ => rfl) hu₁ hD₁ hS₁ hv₁ hyv₁ h.black_phi
  have hL₁ : ∀ x, (clearEnum r (e d).val e (X.S.left x)).val =
      (r.clearVertex (e d).val).graph.L (clearEnum r (e d).val e x).val := fun x => hD₁.2.1.1 x
  have hn₁ := hs₁.hub_normal (linv_linv_ne hL h.left_left_ne)
  have hs₂' : ClearSpot (r.clearVertex (e d).val) (clearEnum r (e d).val e φd).val := hs₂
  have hn₂ := hs₂'.hub_normal (linv_linv_ne hL₁ h.left_left_phi_ne)
  -- the counts of the clearings
  have hhub₁ : ∀ hi : r.hubIndex (e d).val < r.vertexTrees.length,
      (r.vertexTrees[r.hubIndex (e d).val]'hi).2.VertexNormal := fun hi => hN.1 _ (List.getElem_mem hi)
  obtain ⟨g₁, q₁, n₁, k₁, ρ₁, l₁, φ₁⟩ := Record.clearVertex_counts_hub r (e d).val hhub₁
  have hy₀ : r.hubIndex (e φd).val < r.vertexTrees.length := by
    have := hs₂.hub_lt
    rwa [hubIndex_clearVertex hD₀ d φd, (Record.clearVertex_counts_hub r (e d).val hhub₁).2.2.1] at this
  obtain ⟨hne, hT₂⟩ := hubTree_clearVertex_other hD₀ h.not_sameVertex hs₁ hy₀
  have hhub₂ : ∀ hi : (r.clearVertex (e d).val).hubIndex (e φd).val < (r.clearVertex (e d).val).vertexTrees.length,
      ((r.clearVertex (e d).val).vertexTrees[(r.clearVertex (e d).val).hubIndex (e φd).val]'hi).2.VertexNormal :=
    hubNormal_clearVertex hD₀ hN h.not_sameVertex
  obtain ⟨g₂, q₂, n₂, k₂, ρ₂, l₂, φ₂⟩ := Record.clearVertex_counts_hub (r.clearVertex (e d).val) (e φd).val hhub₂
  have xc₁ := clearVertex_crossings_local hs₁
  have xc₂ := clearVertex_crossings_local hs₂
  rw [hT₂] at xc₂
  have hj₁ : (r.vertexTrees[r.hubIndex (e d).val]'hs₁.hub_lt).2 = r.hubTree (e d).val := by
    unfold Record.hubTree; rw [Record.hubRec_eq hs₁.hub_lt]
  have hj₂ : (r.vertexTrees[r.hubIndex (e φd).val]'hy₀).2 = r.hubTree (e φd).val := by
    unfold Record.hubTree; rw [Record.hubRec_eq hy₀]
  have tb := two_trees_bound hN hs₁.hub_lt hy₀ (Ne.symm hne)
  rw [hj₁, hj₂] at tb
  have hn₂' : (r.hubTree (e φd).val).Normal := by
    have := hn₂
    change ((r.clearVertex (e d).val).hubTree (e φd).val).Normal at this
    rwa [hT₂] at this
  have lp₁ := RTree.leaves_pos_normal _ hn₁
  have lp₂ := RTree.leaves_pos_normal _ hn₂'
  have ex₁ := Record.clearVertex_exprNodes hK hdim PL M hS hF hs₁
  have ex₂ := Record.clearVertex_exprNodes hK hdim PL M hS₁ hF₁ hs₂
  -- the hanging trees of the clearings
  have hg₁ := clearVertex_hangCount r (e d).val (hs₁.hub_normal_at (linv_linv_ne hL h.left_left_ne))
  have hg₂ := clearVertex_hangCount (r.clearVertex (e d).val) (e φd).val
    (hs₂'.hub_normal_at (linv_linv_ne hL₁ h.left_left_phi_ne))
  have hR₂ : ((r.clearVertex (e d).val).hubRec (e φd).val).2 = r.hubTree (e φd).val := hT₂
  have hR₁ : (r.hubRec (e d).val).2 = r.hubTree (e d).val := rfl
  rw [hR₂] at hg₂
  rw [hR₁] at hg₁
  -- the two clearings on the state
  obtain ⟨nm₂, e₂, he₂, hD₂, hS₂, hF₂, hP₂⟩ := wbClears_canon hK PL M laws hu hcl hp spot hoi h hD₀ hS hF hN
  rw [← hFd] at q₂ k₂ ρ₂ n₂ l₂ φ₂ xc₂ ex₂ hg₂ tb lp₂
  -- the two passes
  obtain ⟨G₅, G₆⟩ := wbStages_ghostFree hu hp spot hoi h hcl
  obtain ⟨nm₄, e₄, he₄, hD₄, hS₄, hF₄, hP₄, hg₄, hd₄, hl₄, hS₃, hc₃, hc₄, -⟩ :=
    wbPasses_next ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hP₂
  have hgr₂ : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph = r.graph := by
    rw [Record.clearVertex_graph, Record.clearVertex_graph]
  have hi₂ : (e₂ d).val = (e d).val := he₂ d
  have hk1 : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
      (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.R (e₂ d).val) =
        r.graph.Linv (r.graph.R (e d).val) := by rw [hi₂, hgr₂]
  have hk2 : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
      (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv (e₂ d).val) =
        r.graph.Linv (r.graph.Linv (e d).val) := by rw [hi₂, hgr₂]
  have hrec : Record.wbClearRec ops r (e d).val =
      Record.flipStem ((((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).wbPassFirst ops
        (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
          (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.R (e₂ d).val)) (e₂ d).val).wbPassLast
        ops (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
          (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv (e₂ d).val)) (e₂ d).val)
        (r.graph.F (e d).val) := by
    rw [hk1, hk2, hi₂]; rfl
  rw [hrec]
  -- the crossing on the stem of `φ d` read by the passage
  obtain ⟨fS, fF, fD, fC, fH, fFst, fP, fX, fE⟩ := Record.flipStem_spec (Kt := Kt) hS₄ hK (r.graph.F (e d).val)
  obtain ⟨e₅, he₅, hD₅⟩ := fD hD₄
  obtain ⟨fg, fq, -, fk, fρ, fv, -, -, -, -, fs⟩ := fC
  obtain ⟨-, cq₃, -, ck₃, cρ₃, cv₃, cx₃, cx₃', cφ₃, ce₃, cs₃⟩ := hc₃
  obtain ⟨-, cq₄, -, ck₄, cρ₄, cv₄, cx₄, cx₄', cφ₄, ce₄, cs₄⟩ := hc₄
  have hv₃ := congrArg List.length cv₃
  have hv₄ := congrArg List.length cv₄
  simp only [List.length_map] at hv₃ hv₄
  -- the hanging trees of the passes
  have hh₃ := wbPassFirst_hangCount ops ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val))
    (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
      (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.R (e₂ d).val)) (e₂ d).val
    hS₂.stretchesKeyed.1
  have hh₄ := wbPassLast_hangCount ops _
    (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
      (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv (e₂ d).val)) (e₂ d).val
    hS₃.stretchesKeyed.1
  -- the disk
  have hfrW := wbClear_fringes_ghostFree hu hp spot hoi h hcl
  have hDU := diskUnrotated_of_canon laws hoi h hfrW hpX hD₅ fS
    (by rw [he₅ d, diskIdx_eq_of_dartsAt (dartsAt_of_fst fFst _), fg, faceGet_fst_of_fst fFst, he₄ d, diskIdx_eq_of_dartsAt (hd₄ _), hg₄]; exact hl₄)
  have key : (e₅ d).val = (e d).val := (he₅ d).trans ((he₄ d).trans (he₂ d))
  rw [key] at hDU
  have hlt := Record.treeLeaves_eq r
  have e₁ : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).treeReadouts = r.treeReadouts := by
    rw [ρ₂, ρ₁]
  have e₃ : (r.clearVertex (e d).val).treeLeaves = r.treeLeaves := l₁
  rw [e₃] at φ₂ ex₂
  have hv₅ := congrArg List.length fv
  simp only [List.length_map] at hv₅
  refine ⟨nm₄, e₅, denotesE_clean_wbClear laws hu hcl hp spot hoi h hD₅, hD₅,
    fun x => (he₅ x).trans ((he₄ x).trans (he₂ x)), hDU, ?_, fS, fF hF₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun hr => ?_⟩
  · rw [fH]; omega
  · rw [fg, hg₄, hgr₂]
  · rw [fq, cq₄, cq₃, q₂, q₁]
  · rw [fk, ck₄, ck₃, k₂, k₁]
  · rw [fρ, cρ₄, cρ₃, ρ₂, ρ₁]
  · rw [hv₅, hv₄, hv₃, n₂, n₁]
  · rw [fX]; omega
  · unfold clearProgramBound
    rw [fX]
    omega
  · unfold clearExprBound
    rw [fE]
    omega
  · exact fs (cs₄ (cs₃ (Record.readoutsSplit_clearVertex _ hS₁ (Record.readoutsSplit_clearVertex _ hS hr))))

end SymPlGH.Paper.Section14Record
