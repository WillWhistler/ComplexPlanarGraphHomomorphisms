module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteResidualRoute
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteSub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteM2
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteClear
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunConcrete
public import SymPlGH.Paper.Section14RecordRotSidesMoveWLP
public import SymPlGH.Paper.Section14RecordFormCodesTargetsWLP
public import SymPlGH.Paper.Section14RecordMoveWLPResidualSpec
public import SymPlGH.Paper.Section14RecordAssemblyFinalPlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotForms

/-!
# The unshaded doubled leaf in the residual configuration keeps the invariant of the expansion
(Lemma 14.11, Lemma 14.23)

In the residual configuration the record operation clears the hub, subdivides the edge of `φ P_z`, makes the move for
the term at the subdivided record, brings the trees to normal form, contracts the second new vertex and brings the
trees to normal form again. Each stage keeps the invariant of the expansion and the cover of the faces: the clearing
(`concrete_wlpClearPlusF`, `concrete_wlpClearCover`), the subdivision (`Record.subdivide_plusInv`,
`Record.subdivide_faceCover`), the move for one term on records (`WLPStepCtx.plusInv` with `concrete_wlpStepRuns`,
`concrete_wlpStepCovered`, `concrete_wlpStepForms`, and `concrete_wlpStepFaceCover`), the normal form
(`plusInv_normRec`, `faceCover_normRec`) and the contraction on a record of the state (`m2Op_plusInv_of_state`,
`m2Op_faceCover_of_state`): `concrete_wlpResidualPlusCover`, `concrete_wlpResidualPlusF`,
`concrete_wlpResidualCoverF`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14OpenUnmarked

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-- **The unshaded doubled leaf in the residual configuration keeps the invariant of the expansion and the cover of
the faces at the matrix of the datum** (Lemma 14.11 with Lemma 14.23). -/
theorem concrete_wlpResidualPlusCover (W : RouteWireSystem X)
    (x : Input D) (r : Record) (d : ℕ)
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedLeaf d) (hR : (wlpClear r d).wlpResidual d = true) (hT : ExprsTgtShape r.exprs)
    (hRS : r.RotSides) (hP : PlusInv (concreteCat X) (recordKit X rk) r)
    (hFC : FaceCover (concreteCat X) (recordKit X rk) r) {r' : Record}
    (hop : (wlpResidualOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec
      (wlpClear r d) d).map normRec = some r') :
    PlusInv (concreteCat X) (recordKit X rk) r' ∧ FaceCover (concreteCat X) (recordKit X rk) r' := by
  have laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := kitLaws W (routeBlocks X)
  have hFl := plusCatalogue_flatCat X (routeBlocks X) (routeBanks X)
  have hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X)
  have hNew := plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)
  have hK := recordKit_detachedLocal X rk
  have hWL := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X)
  have hOW := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)
  have hinv := concreteFormOps_rotInv X rk
  have PL : PassLaws (kit (routeBlocks X)) (routeBlocks X).letters := ⟨laws.magic, laws.mate⟩
  obtain ⟨r₂c, hstepc, -, hrun₂c, hon₂c, hfs₂c, -, hA₂c, hq₂c, hcnt₂c, hl₂c, hro₂c, hcv₂c, hp₂c, hx₂c⟩ :=
    wlp_residual_contractible X rk W x r d hH hA hR
  obtain ⟨hrun, -, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH
  have hu' : UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) st := hu
  obtain ⟨e, hde⟩ := hden.exists_e
  have h6 : 6 ≤ r.graph.count := by
    refine Record.six_le_count_of_unshadedLeaf hA (fun i hi => ?_) (fun i hi j hj hij => ?_) ?_
    · have hx : (e (st.S.left (e.symm ⟨i, hi⟩))).val = r.graph.L i := by
        have := hde.2.1.1 (e.symm ⟨i, hi⟩)
        simp only [Equiv.apply_symm_apply] at this
        exact this
      rw [← hx]
      exact (e _).isLt
    · have hx := hde.2.1.1 (e.symm ⟨i, hi⟩)
      have hy := hde.2.1.1 (e.symm ⟨j, hj⟩)
      simp only [Equiv.apply_symm_apply] at hx hy
      have h₁ : e (st.S.left (e.symm ⟨i, hi⟩)) = e (st.S.left (e.symm ⟨j, hj⟩)) :=
        Fin.ext (by rw [hx, hy]; exact hij)
      have h₂ := (st.S.left).injective (e.injective h₁)
      have h₃ := congrArg (fun z => (e z).val) h₂
      simpa using h₃
    · have hx : (e (st.S.right (e.symm ⟨d, hA.1⟩))).val = r.graph.R d := by
        have := hde.2.1.2.1 (e.symm ⟨d, hA.1⟩)
        simp only [Equiv.apply_symm_apply] at this
        exact this
      rw [← hx]
      exact (e _).isLt
  obtain ⟨y, hmove, hwhite, hy, hhub⟩ := wlpLeafAt_of_applies hde hA
  subst hy
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
  obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove (.inr hhub)
  have hoi := OState.openInv_liftAt hu hp spot
  have hwl : WLPAt (st.liftAt c) y := ⟨spot.leafAt hu hmove hcy, hwhite⟩
  -- the clearing
  obtain ⟨nm₁, e₁, hd₁, he₁, hs₁, hfs₁, hg₁, hq₁, hc₁, hr₁, hv₁, hl₁, hsh₁, hsp₁, hp₁, hx₁, hX₁⟩ :=
    concrete_wlpClearSpec X rk st r nm e ds c y laws hde hu hcl hrun hon hfs hp spot hoi hwl
  have hP₁ := concrete_wlpClearPlusF X rk hFl hCat hNew hK st r nm e ds c y laws hde hu hrun hon hfs hp spot hoi hwl
    nm₁ e₁ hd₁ he₁ hs₁ hfs₁ hg₁ hsh₁ hP hFC
  have hC₁ := concrete_wlpClearCover X rk hFl hCat hNew hK st r nm e ds c y laws hde hu hrun hon hfs hp spot hoi hwl
    nm₁ e₁ hd₁ he₁ hs₁ hfs₁ hg₁ hsh₁ hP hFC hP₁
  have hT₁ : ExprsTgtShape (wlpClear r (e y).val).exprs :=
    (clearVertex_tgtGrow r (r.graph.R (r.graph.L (e y).val))).shape hT
  have hRS₁ : (wlpClear r (e y).val).RotSides := (Record.clearVertex_rotGrow (hrun.stageInv hon) _).2 hRS
  have he₁y : (e₁ y).val = (e y).val := he₁ y
  -- the cleaned cleared state
  set Lf := st.liftAt c with hLf
  set Y := ((Lf.wlpClear y).strip).clean₃ (kit (routeBlocks X)) with hYdef
  obtain ⟨huY, hpY, hvY, -, hcnY, -, hsegY, ⟨rest, hH₀⟩, ⟨Tu, hUv⟩⟩ := wlp_cleaned laws hu' hp spot hwl
  obtain ⟨hmoveY, hwhiteY, hSY⟩ := wlp_cleaned_leaf laws hu' hp spot hwl
  have hHY : (⟨Y.S.right (Y.S.left y), Y.S.right y :: Y.S.left⁻¹ (Y.S.right y) :: (Lf.wlpRecH y).1,
      .copy (.cons (Decision.Even.Open.stackOn (Lf.wlpPs y) (.leaf (Y.cname (Y.S.left⁻¹ (Y.S.right y))))) rest)⟩ :
        VRec Dt) ∈ Y.verts := by
    rw [hSY, hcnY]; exact hH₀
  have hUY : (⟨y, [Y.S.left y], Tu⟩ : VRec Dt) ∈ Y.verts := by rw [hSY]; exact hUv
  have hd₁' : DenotesE (kit (routeBlocks X)) (recordKit X rk) (wlpClear r (e y).val) nm₁ e₁ Y := hd₁
  -- the hub of the leaf has more than two darts
  have hhubY : Y.S.left (Y.S.left (Y.S.right y)) ≠ Y.S.right y := by
    intro h
    have eL : ∀ z, (e₁ (Y.S.left z)).val = (wlpClear r (e y).val).graph.L (e₁ z) := hd₁'.2.1.1
    have eR : ∀ z, (e₁ (Y.S.right z)).val = (wlpClear r (e y).val).graph.R (e₁ z) := hd₁'.2.1.2.1
    have h' : (wlpClear r (e y).val).graph.L ((wlpClear r (e y).val).graph.L ((wlpClear r (e y).val).graph.R
        (e₁ y).val)) = (wlpClear r (e y).val).graph.R (e₁ y).val := by
      rw [← eR, ← eL, ← eL, h]
    rw [he₁y, hg₁] at h'
    have := cycle_two_le r.graph (r.graph.R (e y).val) h'
    have := hA.2.2.2.2.2.2
    omega
  -- the bounds of the cleared record
  have hsh₁' : LeafShape (wlpClear r (e y).val) (e₁ y).val := by rw [he₁y]; exact hsh₁
  have hsp₁' : ∃ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt
      ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) := by
    rw [he₁y]; exact hsp₁
  have htail₁ : ∀ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt
      ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) →
      th.NoEquality ∧ (0 < th.leaves ∨ th = .nil) := by
    rw [he₁y]
    intro U cz th hs
    exact ⟨wlpClear_hubSplit_noEquality hrun.normal _ _ hs, wlpClear_hubRest hrun.normal.1 U cz th hs⟩
  have hXr := Record.treeCrossings_le hrun.normal
  have hLr := Record.treeLeaves_eq r
  have hro₁ : (wlpClear r (e y).val).treeReadouts ≤ r.treeLeaves := by rw [hr₁]; omega
  have hX₁' : (wlpClear r (e y).val).treeCrossings ≤ 4 * r.treeLeaves := by omega
  have hres₁ : (wlpClear r (e y).val).wlpResidual (e₁ y).val = true := by rw [he₁y]; exact hR
  -- the subdivision and the move
  obtain ⟨hSA, hIs, hFSs, hSs, hal, hbr, r₂, hstep, E, inst₁, inst₂, Z, nm₂, e₂, hd₂, hu₂, hZc, -, hs₂, hfs₂⟩ :=
    wlp_route_residual_ctx X rk W Y (wlpClear r (e y).val) nm₁ e₁ ds y r.treeLeaves huY
      (clean_clean₃ (Kt := kit (routeBlocks X)) _) hpY hsegY hmoveY hwhiteY hhubY hHY hUY hd₁' hs₁ hfs₁ hsh₁' hsp₁'
      htail₁ hX₁' hro₁ hres₁
  rw [he₁y] at hSA hIs hFSs hSs hal hbr hstep
  -- the subdivided record
  have hPs : PlusInv (concreteCat X) (recordKit X rk) ((wlpClear r (e y).val).wlpSub (e y).val) :=
    Record.subdivide_plusInv _ _ _ hP₁
  have hCs : FaceCover (concreteCat X) (recordKit X rk) ((wlpClear r (e y).val).wlpSub (e y).val) :=
    Record.subdivide_faceCover _ _ _ hC₁
  have hTs : ExprsTgtShape ((wlpClear r (e y).val).wlpSub (e y).val).exprs := hT₁
  have hRSs : ((wlpClear r (e y).val).wlpSub (e y).val).RotSides := Record.rotSides_congr rfl rfl hRS₁
  have H : WLPStepCtx (recordKit X rk) (concreteKt X) (routeBlocks X).letters (concreteFormOps X rk)
      (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) ((wlpClear r (e y).val).wlpSub (e y).val)
      (e y).val r₂ := ⟨hIs, hFSs, hSs, hstep, hTs, hRSs, hal, hbr, hs₂, hfs₂⟩
  -- the move for one term
  have hP₂ := H.plusInv (concrete_wlpStepRuns X rk W) (concrete_wlpStepCovered X rk) (concrete_wlpStepForms X rk)
    hPs hCs
  have hC₂ := concrete_wlpStepFaceCover X rk W _ _ _ H hPs hCs hP₂
  -- the normal form
  obtain ⟨nm₃, e₃, hd₃, hrun₃, hon₃, hfs₃, hg₃, -⟩ :=
    normRec_spec (Kt := concreteKt X) (letters := (routeBlocks X).letters) (decs := (routeBlocks X).decs)
      (PM := concretePM X) hK Z r₂ nm₂ e₂ hd₂ hu₂ hZc.1 hs₂ hfs₂
  have hP₃ := plusInv_normRec hd₂ hu₂ hZc.1 hs₂ hK hfs₂ hFl hCat hNew hP₂
  have hC₃ := faceCover_normRec hd₂ hu₂ hZc.1 hs₂ hK hfs₂ hFl hCat hNew hP₂ hC₂
  obtain ⟨r₀, h₀, rfl⟩ := wlpDeadStep_some hstep
  have hT₃ : ExprsTgtShape (normRec (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀)).exprs :=
    (wlpStep_tgtGrow (leafEmission_tgtBlock (concreteFormOps X rk) vacScalar routeDecoder _ _)
      h₀).shape hTs
  have hRS₃ : (normRec (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀)).RotSides :=
    (normRec_rotGrow _).2 (Record.rotSides_congr (r := r₀) rfl rfl
      (wlpStep_rotSides (concreteFormOps X rk) hinv vacScalar routeDecoder hIs hSs.faces hRSs h₀))
  obtain ⟨f₁, -, -, -, -⟩ := wlpDead_fields (r := (wlpClear r (e y).val).wlpSub (e y).val) (d := (e y).val) (r' := r₀)
  obtain ⟨-, -, -, -, hg₀, -⟩ := wlpStep_parts h₀
  have hA₂ := hSA.applies_contraction (wlpClear r (e y).val).subFresh (by rw [hg₃, f₁, hg₀]; rfl) hd₃
  -- the contraction
  unfold wlpResidualOp at hop
  rw [h₀] at hop
  simp only [Option.map_some, Option.bind_some, Option.map_eq_some_iff] at hop
  obtain ⟨r₄, h₄, rfl⟩ := hop
  have hP₄ := m2Op_plusInv_of_state (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X rk) hinv laws (recordKit_dim X rk) PL
    (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) (concreteCat_rotCovered' X rk) hFl hCat hNew hK hWL hOW
    (m2ViewAgree _ _ _ _ _ _)
    (m2RotPlus_of _ _ _ _ _ _ _ (m2RotRuns_holds _ _ _ _ _ _ _)
      (m2RotForms_holds (concreteCat X) (concreteKt X) (recordKit X rk) (routeBlocks X).letters (routeBlocks X).decs
        (concretePM X) (concreteFormOps X rk) (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hWL hOW
        (concreteCat_rotCovered' X rk) (plusCatalogue_lettersSpelled X)
        (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
        (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))))
    (m2RotCover_holds _ _ _ _ _ _ _) (m2SubdivPlus_holds _ _ _ _ _ _ _) (m2NormPlus _ _ _ _ _ _ _)
    (m2ClosePlus_of _ _ _ _ _ _ _ hWL hOW)
    Z _ nm₃ _ hrun₃ hd₃.denotes hu₂ hZc hon₃ hfs₃ hA₂ hP₃ hC₃ hT₃ hRS₃ r₄ h₄
  have hC₄ := m2Op_faceCover_of_state (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X rk) hinv laws (recordKit_dim X rk) PL
    (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) (concreteCat_rotCovered' X rk) hFl hCat hNew hK hWL hOW
    (m2ViewAgree _ _ _ _ _ _)
    (m2RotPlus_of _ _ _ _ _ _ _ (m2RotRuns_holds _ _ _ _ _ _ _)
      (m2RotForms_holds (concreteCat X) (concreteKt X) (recordKit X rk) (routeBlocks X).letters (routeBlocks X).decs
        (concretePM X) (concreteFormOps X rk) (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hWL hOW
        (concreteCat_rotCovered' X rk) (plusCatalogue_lettersSpelled X)
        (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
        (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))))
    (m2RotCover_holds _ _ _ _ _ _ _) (m2SubdivPlus_holds _ _ _ _ _ _ _) (m2SubdivCover_holds _ _ _ _ _ _ _)
    Z _ nm₃ _ hrun₃ hd₃.denotes hu₂ hZc hon₃ hfs₃ hA₂ hP₃ hC₃ hT₃ hRS₃ r₄ h₄
  -- the normal form again
  obtain ⟨R⟩ := m2_record_run (letters := (routeBlocks X).letters) (decs := (routeBlocks X).decs)
    (PM := concretePM X) hd₃.denotes hu₂ hA₂
  obtain ⟨hrun₄, hfs₄⟩ := concrete_contraction_run W hd₃.denotes hu₂ hZc hrun₃ hfs₃ hon₃ R h₄
  have hden₄ := m2_denotes (concreteFormOps X rk) hinv laws hK (recordKit_dim X rk) ⟨laws.magic, laws.mate⟩
    (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) hd₃.denotes hu₂ hZc hrun₃ hfs₃ hon₃ R h₄
  have hon₄ := R.m2Op_progOn (concreteFormOps X rk) hu₂ hrun₃ h₄ hon₃
  obtain ⟨c₄, ro₄, l₄, v₄, n₄, q₄⟩ := R.m2Op_counts (concreteFormOps X rk) hu₂ hrun₃ h₄
  rw [h₀] at hstepc
  simp only [Option.map_some, Option.some.injEq] at hstepc
  subst hstepc
  obtain ⟨hu₅, -, -⟩ := R.next_spec hu₂ laws
  obtain ⟨hu₆, -⟩ := uinv_clean₃ laws hu₅
  have hpos : 0 < r₄.graph.count := by omega
  obtain ⟨e₄, hde₄⟩ := hden₄.exists_e
  have hng := (clean_clean₃ (Kt := concreteKt X) R.next).1
  exact ⟨plusInv_normRec hde₄ hu₆ hng (hrun₄.stageInv hon₄) hK hfs₄ hFl hCat hNew hP₄,
    faceCover_normRec hde₄ hu₆ hng (hrun₄.stageInv hon₄) hK hfs₄ hFl hCat hNew hP₄ hC₄⟩

/-- **The unshaded doubled leaf in the residual configuration keeps the invariant of the expansion at the matrix of
the datum** (Lemma 14.11 with Lemma 14.23). -/
theorem concrete_wlpResidualPlusF (W : RouteWireSystem X) :
    WLPResidualPlusF D (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) :=
  fun x r d hH hA hR hT hRS hP hFC _ hop => (concrete_wlpResidualPlusCover X rk W x r d hH hA hR hT hRS hP hFC hop).1

/-- **The unshaded doubled leaf in the residual configuration keeps the cover of the faces at the matrix of the
datum** (Lemma 14.11 with Lemma 14.23). -/
theorem concrete_wlpResidualCoverF (W : RouteWireSystem X) :
    WLPResidualCoverF D (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) :=
  fun x r d hH hA hR hT hRS hP hFC _ hop _ =>
    (concrete_wlpResidualPlusCover X rk W x r d hH hA hR hT hRS hP hFC hop).2

end Route

end SymPlGH.Paper.Section14Record
