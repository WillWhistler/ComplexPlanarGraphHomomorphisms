module

public import SymPlGH.Paper.Section14RecordNodesStagesWLPEmit
public import SymPlGH.Paper.Section14RecordWiringSeriesWLPMove
public import SymPlGH.Paper.Section14RecordNodesNormRec

/-!
# The records inside the unshaded doubled leaf (Lemma 14.39 (b))

Outside the residual configuration, the unshaded doubled leaf at `d` clears the hub (`wlpClear`), makes the move for
one term (`wlpStep`, with the empty leaf tree left out, `wlpDead`) and takes the normal form of the trees. The cleared
record, the record with the emitted vector (`Record.wlpTrackEmit`) and the record after the move for one term keep the
runs of the diagram, are reached from the record before the move by rows of steps of the wiring record, and have their
programs written before that of the record after the move; the normal form writes every node for consecutive items
(`concrete_wlpMain_stages`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

/-- **The records inside the unshaded doubled leaf, outside the residual configuration** (Lemma 14.39 (b)): the move
for one term on the cleared record gives `R`, the record after the move is the normal form of `wlpDead` of it; the
cleared record, the record with the emitted vector and the record after the move for one term keep the runs of the
diagram, are reached from the record before the move by rows of steps and have their programs written before that of
the record after the move; the move for one term has its context; and the normal form writes every node for
consecutive items. -/
theorem concrete_wlpMain_stages (W : RouteWireSystem X) (x : Input D) (r : Record) (d : ℕ)
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedLeaf d) (hR : (wlpClear r d).wlpResidual d = false) (hT : ExprsTgtShape r.exprs)
    (hRS : r.RotSides) (hP : PlusInv (concreteCat X) (recordKit X rk) r)
    (hFC : FaceCover (concreteCat X) (recordKit X rk) r) {r' : Record}
    (hop : wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec r d =
      some r') :
    ∃ R, wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) (wlpClear r d) d =
        some R ∧ r' = normRec (wlpDead (wlpClear r d) d R) ∧
      WLPStepCtx (recordKit X rk) (concreteKt X) (routeBlocks X).letters (concreteFormOps X rk)
        (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) (wlpClear r d) d (wlpDead (wlpClear r d) d R) ∧
      (∀ s ∈ [wlpClear r d, (wlpClear r d).wlpTrackEmit (concreteFormOps X rk) vacScalar routeDecoder d
          (wlpDead (wlpClear r d) d R), wlpDead (wlpClear r d) d R],
        PlusRunInvW (concreteCat X) (recordKit X rk) s ∧ Record.RunRow (concreteCat X) (recordKit X rk) r s ∧
          s.program <+: r'.program) ∧
      Record.NodesConsecutive (concreteCat X) (recordKit X rk) (wlpDead (wlpClear r d) d R) r' := by
  have laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := kitLaws W (routeBlocks X)
  have hFl := plusCatalogue_flatCat X (routeBlocks X) (routeBanks X)
  have hCat := plusCatalogue_flatRename X (routeBlocks X) (routeBanks X)
  have hNew := plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)
  have hK := recordKit_detachedLocal X rk
  have hWL := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X)
  have hOW := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)
  have hinv := concreteFormOps_rotInv X rk
  have PL : PassLaws (kit (routeBlocks X)) (routeBlocks X).letters := ⟨laws.magic, laws.mate⟩
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨y, hmove, hwhite, hy, hhub⟩ := wlpLeafAt_of_applies hde hA
  subst hy
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
  obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove (.inr hhub)
  have hoi := OState.openInv_liftAt hu hp spot
  have hwl : WLPAt (st.liftAt c) y := ⟨spot.leafAt hu hmove hcy, hwhite⟩
  -- the clearing
  obtain ⟨nm₁, e₁, hd₁, he₁, hs₁, hfs₁, hg₁, -, -, -, -, hlv₁, hsh₁, hsp₁, -, -, hX₁⟩ :=
    concrete_wlpClearSpec X rk st r nm e ds c y laws hde hu hcl hrun hon hfs hp spot hoi hwl
  have hP₁ := concrete_wlpClearPlusF X rk hFl hCat hNew hK st r nm e ds c y laws hde hu hrun hon hfs hp spot hoi hwl
    nm₁ e₁ hd₁ he₁ hs₁ hfs₁ hg₁ hsh₁ hP hFC
  have hC₁ := concrete_wlpClearCover X rk hFl hCat hNew hK st r nm e ds c y laws hde hu hrun hon hfs hp spot hoi hwl
    nm₁ e₁ hd₁ he₁ hs₁ hfs₁ hg₁ hsh₁ hP hFC hP₁
  have hT₁ : ExprsTgtShape (wlpClear r (e y).val).exprs :=
    (clearVertex_tgtGrow r (r.graph.R (r.graph.L (e y).val))).shape hT
  have hI := hrun.stageInv hon
  have hRS₁ : (wlpClear r (e y).val).RotSides := (Record.clearVertex_rotGrow hI _).2 hRS
  have he₁y : (e₁ y).val = (e y).val := he₁ y
  obtain ⟨p₁, b₁⟩ := clearVertex_oldOccBack (concreteCat X) (recordKit X rk)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hWL hOW hCat hNew hFl hK
    (wlpClear_clearSpot hde hu hrun hI hwl) hI hfs hs₁ hP hFC (N := r.program.length) le_rfl
  have o₁ := b₁.toOldOccs hP₁.runs p₁.length_le
  have l₁ : r.program.length ≤ (wlpClear r (e y).val).program.length := p₁.length_le
  -- the move for one term
  have hsh₁' : LeafShape (wlpClear r (e y).val) (e₁ y).val := by rw [he₁y]; exact hsh₁
  have hsp₁' : ∃ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt
      ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) := by rw [he₁y]; exact hsp₁
  have htail₁ : ∀ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt
      ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) →
      th.NoEquality ∧ (0 < th.leaves ∨ th = .nil) := by
    rw [he₁y]
    intro U cz th hs
    exact ⟨wlpClear_hubSplit_noEquality hrun.normal _ _ hs, wlpClear_hubRest hrun.normal.1 U cz th hs⟩
  have hl₁' : (wlpClear r (e y).val).treeLeaves ≤ (wlpClear r (e y).val).treeLeaves := le_refl _
  have hr₁' : (wlpClear r (e y).val).treeReadouts ≤ (wlpClear r (e y).val).treeLeaves := by
    have := Record.treeLeaves_eq (wlpClear r (e y).val); omega
  have hres₁ : (wlpClear r (e y).val).wlpResidual (e₁ y).val = false := by rw [he₁y]; exact hR
  obtain ⟨r₂, hstep, E₂, _, _, Z, nm₂, e₂, hd₂, hu₂, hZc, -, hs₂, hfs₂, -, -⟩ :=
    wlpTermSpec_route X rk W st (wlpClear r (e y).val) nm₁ e₁ ds c y _ laws hu hcl hp spot hoi hwl hd₁ hs₁ hfs₁ hsh₁'
      hres₁ hsp₁' htail₁ hl₁' hr₁' (by have := Record.treeCrossings_le hrun.normal; omega)
  have hAl := wlpStepAligned_holds (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
    (concretePM X) st (wlpClear r (e y).val) nm₁ e₁ ds c y laws hu hcl hp spot hoi hwl hd₁ hs₁ hfs₁ hsh₁' hres₁
    (wlpStepDead_split hstep)
  have H : WLPStepCtx (recordKit X rk) (concreteKt X) (routeBlocks X).letters (concreteFormOps X rk)
      (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) (wlpClear r (e y).val) (e₁ y).val r₂ :=
    ⟨hs₁, hfs₁, hsh₁', hstep, hT₁, hRS₁, hAl.1, hAl.2, hs₂, hfs₂⟩
  rw [he₁y] at H hstep
  have hP₂ := H.plusInv (concrete_wlpStepRuns X rk W) (concrete_wlpStepCovered X rk) (concrete_wlpStepForms X rk)
    hP₁ hC₁
  have hcov₂ := concrete_wlpStepCovered X rk _ _ _ H hP₁ hC₁
  obtain ⟨p₂, o₂⟩ := Record.wlpStep_oldOccs (concreteFormOps X rk) vacScalar routeDecoder hinv (recordKit_dim X rk) PL
    (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) hFl
    (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X)) hCat hNew hK
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)) hWL hOW (plusCatalogue_lettersSpelled X)
    (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X)) (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))
    H hP₁ hC₁ hcov₂ (N := r.program.length) l₁
  obtain ⟨hRE, hrowE, hpE⟩ := Record.wlpTrackEmit_stage (concreteFormOps X rk) vacScalar routeDecoder hinv
    (recordKit_dim X rk) PL (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) hFl
    (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X)) hCat hNew hK
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)) hWL hOW (plusCatalogue_lettersSpelled X)
    (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X)) (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))
    H hP₁ hC₁ hcov₂
  -- the normal form
  have hN := normRec_nodes hd₂ hu₂ hZc.1 hs₂ hK hfs₂ hFl hCat hNew hP₂
  have p₃ := hN.1
  -- the record after the move
  obtain ⟨R, hRs, hr₂⟩ := Option.map_eq_some_iff.mp hstep
  simp only [wlpOp, hR, Bool.false_eq_true, ite_false, hstep, Option.map_some, Option.some.injEq] at hop
  subst hop hr₂
  -- the rows
  have hrow₁ : Record.RunRow (concreteCat X) (recordKit X rk) r (wlpClear r (e y).val) :=
    Record.RunRow.of_step ⟨p₁, Record.RunSeriesBelow.of_occ hFl hI.backward hs₁.backward le_rfl p₁ hP.runs
      hP₁.runs (Record.occLetters_of hI.keysNodup hI.treesBelow) (Record.occLetters_of hs₁.keysNodup hs₁.treesBelow)
      o₁⟩
  have hp₂ : r.program <+: (wlpDead (wlpClear r (e y).val) (e y).val R).program := p₁.trans p₂
  have hrow₂ : Record.RunRow (concreteCat X) (recordKit X rk) r (wlpDead (wlpClear r (e y).val) (e y).val R) :=
    Record.RunRow.of_step ⟨hp₂, Record.RunSeriesBelow.of_occ hFl hI.backward hs₂.backward le_rfl hp₂ hP.runs
      hP₂.runs (Record.occLetters_of hI.keysNodup hI.treesBelow) (Record.occLetters_of hs₂.keysNodup hs₂.treesBelow)
      (o₁.trans o₂)⟩
  refine ⟨R, hRs, rfl, H, fun s hs => ?_, hN⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨hP₁.runs, hrow₁, p₂.trans p₃⟩
  · exact ⟨hRE, hrow₁.trans hrowE, by rw [hpE]; exact p₃⟩
  · exact ⟨hP₂.runs, hrow₂, p₃⟩

/-- **The records inside the unshaded doubled leaf in the residual configuration** (Lemma 14.39 (b)): on the
subdivided cleared record the move for one term gives `r₀`, the contraction of the normal form of `wlpDead` of it
gives `r₄`, and the record after the move is the normal form of `r₄`; the cleared record, the subdivided record, the
record with the emitted vector, the record after the move for one term, its normal form and the record after the
contraction keep the runs of the diagram, are reached from the record before the move by rows of steps and have their
programs written before that of the record after the move; the move for one term has its context; and the two normal
forms and the contraction write every node for consecutive items. -/
theorem concrete_wlpResidual_stages (W : RouteWireSystem X)
    (x : Input D) (r : Record) (d : ℕ)
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedLeaf d) (hR : (wlpClear r d).wlpResidual d = true) (hT : ExprsTgtShape r.exprs)
    (hRS : r.RotSides) (hP : PlusInv (concreteCat X) (recordKit X rk) r)
    (hFC : FaceCover (concreteCat X) (recordKit X rk) r) {r' : Record}
    (hop : (wlpResidualOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec
      (wlpClear r d) d).map normRec = some r') :
    ∃ r₀ r₄, wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder)
        ((wlpClear r d).wlpSub d) d = some r₀ ∧
      m2Op (concreteFormOps X rk) (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)) ((wlpClear r d).wlpSubZ d) =
        some r₄ ∧ r' = normRec r₄ ∧
      WLPStepCtx (recordKit X rk) (concreteKt X) (routeBlocks X).letters (concreteFormOps X rk)
        (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) ((wlpClear r d).wlpSub d) d
        (wlpDead ((wlpClear r d).wlpSub d) d r₀) ∧
      (∀ s ∈ [wlpClear r d, (wlpClear r d).wlpSub d,
          ((wlpClear r d).wlpSub d).wlpTrackEmit (concreteFormOps X rk) vacScalar routeDecoder d
            (wlpDead ((wlpClear r d).wlpSub d) d r₀),
          wlpDead ((wlpClear r d).wlpSub d) d r₀, normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀), r₄],
        PlusRunInvW (concreteCat X) (recordKit X rk) s ∧ Record.RunRow (concreteCat X) (recordKit X rk) r s ∧
          s.program <+: r'.program) ∧
      Record.NodesConsecutive (concreteCat X) (recordKit X rk) (wlpDead ((wlpClear r d).wlpSub d) d r₀)
        (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)) ∧
      Record.NodesConsecutive (concreteCat X) (recordKit X rk) (normRec (wlpDead ((wlpClear r d).wlpSub d) d r₀)) r₄ ∧
      Record.NodesConsecutive (concreteCat X) (recordKit X rk) r₄ r' := by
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
  -- the old occurrences along the stages
  have hI := hrun.stageInv hon
  obtain ⟨p₁, b₁⟩ := clearVertex_oldOccBack (concreteCat X) (recordKit X rk)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hWL hOW hCat hNew hFl hK
    (wlpClear_clearSpot hde hu hrun hI hwl) hI hfs hs₁ hP hFC (N := r.program.length) le_rfl
  have o₁ := b₁.toOldOccs hP₁.runs p₁.length_le
  have hSDs : Record.SameDiagram (concreteCat X) (recordKit X rk) (wlpClear r (e y).val)
      ((wlpClear r (e y).val).wlpSub (e y).val) := Record.subdivide_sameDiagram _ _ _
  have p₂ : (wlpClear r (e y).val).program <+: ((wlpClear r (e y).val).wlpSub (e y).val).program :=
    ⟨[], by rw [hSDs.program, List.append_nil]⟩
  have o₂ : Record.OldOccs (concreteCat X) (recordKit X rk) r.program.length (wlpClear r (e y).val)
      ((wlpClear r (e y).val).wlpSub (e y).val) := hSDs.oldOccs
  have l₁ : r.program.length ≤ (wlpClear r (e y).val).program.length := p₁.length_le
  have l₂ := p₂.length_le
  obtain ⟨p₃, o₃⟩ := Record.wlpStep_oldOccs (concreteFormOps X rk) vacScalar routeDecoder hinv (recordKit_dim X rk) PL
    (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) hFl (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))
    hCat hNew hK (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)) hWL hOW (plusCatalogue_lettersSpelled X)
    (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X)) (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))
    H hPs hCs (concrete_wlpStepCovered X rk _ _ _ H hPs hCs) (N := r.program.length) (by omega)
  have l₃ := p₃.length_le
  obtain ⟨p₄, b₄⟩ := normRec_oldOccBack hd₂ hu₂ hZc.1 hs₂ hK hfs₂ hFl hCat hNew hP₂ (N := r.program.length) (by omega)
  have l₄ := p₄.length_le
  have o₄ := b₄.toOldOccs hP₃.runs (by omega)
  have b₅ := m2Op_oldOccBack_of_state (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X rk) hinv laws (recordKit_dim X rk) PL
    (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) (concreteCat_rotCovered' X rk) hFl hCat hNew hK hWL hOW
    (m2ViewAgree _ _ _ _ _ _)
    (m2RotPlus_of _ _ _ _ _ _ _ (m2RotRuns_holds _ _ _ _ _ _ _)
      (m2RotForms_holds (concreteCat X) (concreteKt X) (recordKit X rk) (routeBlocks X).letters (routeBlocks X).decs
        (concretePM X) (concreteFormOps X rk) (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hWL hOW
        (concreteCat_rotCovered' X rk) (plusCatalogue_lettersSpelled X)
        (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
        (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))))
    (m2RotCover_holds _ _ _ _ _ _ _) (m2SubdivPlus_holds _ _ _ _ _ _ _)
    Z _ nm₃ _ hrun₃ hd₃.denotes hu₂ hZc hon₃ hfs₃ hA₂ hP₃ hC₃ hT₃ hRS₃ r₄ h₄
  obtain ⟨more₅, hm₅⟩ := progExt_m2Op (concreteFormOps X rk) h₄
  have p₅ : (normRec (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀)).program <+: r₄.program :=
    ⟨more₅, hm₅.symm⟩
  have l₅ := p₅.length_le
  have o₅' := b₅.toOldOccs hP₄.runs l₅
  have o₅ : Record.OldOccs (concreteCat X) (recordKit X rk) r.program.length
      (normRec (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀)) r₄ :=
    fun q hq => o₅' q (by omega)
  have hP₅ := plusInv_normRec hde₄ hu₆ hng (hrun₄.stageInv hon₄) hK hfs₄ hFl hCat hNew hP₄
  obtain ⟨p₆, b₆⟩ := normRec_oldOccBack hde₄ hu₆ hng (hrun₄.stageInv hon₄) hK hfs₄ hFl hCat hNew hP₄
    (N := r.program.length) (by omega)
  have o₆ := b₆.toOldOccs hP₅.runs (by have := p₆.length_le; omega)
  obtain ⟨-, -, -, hrun₅, -⟩ := normRec_spec (Kt := concreteKt X) (letters := (routeBlocks X).letters)
    (decs := (routeBlocks X).decs) (PM := concretePM X) hK _ r₄ _ e₄ hde₄ hu₆ hng (hrun₄.stageInv hon₄) hfs₄
  -- the record with the emitted vector and the two normal forms
  obtain ⟨hRE, hrowE, hpE⟩ := Record.wlpTrackEmit_stage (concreteFormOps X rk) vacScalar routeDecoder hinv
    (recordKit_dim X rk) PL (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) hFl
    (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X)) hCat hNew hK
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)) hWL hOW (plusCatalogue_lettersSpelled X)
    (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X)) (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))
    H hPs hCs (concrete_wlpStepCovered X rk _ _ _ H hPs hCs)
  have hN₃ := normRec_nodes hd₂ hu₂ hZc.1 hs₂ hK hfs₂ hFl hCat hNew hP₂
  have hN₄ := m2Op_nodes_of_state (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X rk) hinv laws (recordKit_dim X rk) PL
    (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) (concreteCat_rotCovered' X rk) hFl hCat hNew hK hWL hOW
    (m2ViewAgree _ _ _ _ _ _)
    (m2RotPlus_of _ _ _ _ _ _ _ (m2RotRuns_holds _ _ _ _ _ _ _)
      (m2RotForms_holds (concreteCat X) (concreteKt X) (recordKit X rk) (routeBlocks X).letters (routeBlocks X).decs
        (concretePM X) (concreteFormOps X rk) (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hWL hOW
        (concreteCat_rotCovered' X rk) (plusCatalogue_lettersSpelled X)
        (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
        (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))))
    (m2RotCover_holds _ _ _ _ _ _ _) (m2SubdivPlus_holds _ _ _ _ _ _ _)
    Z _ nm₃ _ hrun₃ hd₃.denotes hu₂ hZc hon₃ hfs₃ hA₂ hP₃ hC₃ hT₃ hRS₃ r₄ h₄
  have hN₅ := normRec_nodes hde₄ hu₆ hng (hrun₄.stageInv hon₄) hK hfs₄ hFl hCat hNew hP₄
  have hI₄ := hrun₄.stageInv hon₄
  have hOLr := Record.occLetters_of (Cat := concreteCat X) (K := recordKit X rk) hI.keysNodup hI.treesBelow
  have row : ∀ s : Record, r.program <+: s.program → Backward s.program → PlusRunInvW (concreteCat X) (recordKit X rk) s →
      (s.rtrees.flatMap RTree.keys).Nodup → (∀ t ∈ s.trees, t.NodesBelow s.program.length) →
      Record.OldOccs (concreteCat X) (recordKit X rk) r.program.length r s →
      Record.RunRow (concreteCat X) (recordKit X rk) r s := fun s hp hB hW hk ht hO =>
    Record.RunRow.of_step ⟨hp, Record.RunSeriesBelow.of_occ hFl hI.backward hB le_rfl hp hP.runs hW hOLr
      (Record.occLetters_of hk ht) hO⟩
  have q₁ := p₁
  have q₂ := p₁.trans p₂
  have q₃ := q₂.trans p₃
  have q₄ := q₃.trans p₄
  have q₅ := q₄.trans p₅
  have pf : r₄.program <+: (normRec r₄).program := p₆
  have hrowS : Record.RunRow (concreteCat X) (recordKit X rk) r ((wlpClear r (e y).val).wlpSub (e y).val) :=
    row _ q₂ hIs.backward hPs.runs hIs.keysNodup hIs.treesBelow (o₁.trans o₂)
  refine ⟨r₀, r₄, h₀, h₄, rfl, H, fun s hs => ?_, hN₃, hN₄, hN₅⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hP₁.runs, row _ q₁ hs₁.backward hP₁.runs hs₁.keysNodup hs₁.treesBelow o₁,
      p₂.trans (p₃.trans (p₄.trans (p₅.trans pf)))⟩
  · exact ⟨hPs.runs, hrowS, p₃.trans (p₄.trans (p₅.trans pf))⟩
  · exact ⟨hRE, hrowS.trans hrowE, by rw [hpE]; exact p₄.trans (p₅.trans pf)⟩
  · exact ⟨hP₂.runs, row _ q₃ hs₂.backward hP₂.runs hs₂.keysNodup hs₂.treesBelow (o₁.trans (o₂.trans o₃)),
      p₄.trans (p₅.trans pf)⟩
  · exact ⟨hP₃.runs, row _ q₄ hrun₃.backward hP₃.runs hrun₃.keysNodup hrun₃.treesBelow
      (o₁.trans (o₂.trans (o₃.trans o₄))), p₅.trans pf⟩
  · exact ⟨hP₄.runs, row _ q₅ hrun₄.backward hP₄.runs hrun₄.keysNodup hrun₄.treesBelow
      (o₁.trans (o₂.trans (o₃.trans (o₄.trans o₅)))), pf⟩

end Route

end SymPlGH.Paper.Section14Record
