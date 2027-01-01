module

public import SymPlGH.Paper.Section14RecordMoveWLPReadoutDepths
public import SymPlGH.Paper.Section14RecordMoveWLPResidualRoute
public import SymPlGH.Paper.Section14RecordMoveWLPResidualContract
public import SymPlGH.Paper.Section14RecordMoveWLPRouteSpec
public import SymPlGH.Paper.Section14RecordMoveWLPBudget
public import SymPlGH.Paper.Section14RecordAssemblyConcreteContractionFaces
public import SymPlGH.Paper.Section14RecordMoveWLPClearConcrete

/-!
# The unshaded doubled leaf in the residual configuration at the matrix of the datum (Lemma 14.11, Lemma 14.23)

In the residual configuration the record operation `wlpOp` clears the hub, subdivides the edge of `φ P_z`, makes the
move for the term at the subdivided record with the normal form of the trees, contracts the second new vertex and
brings the trees to normal form again. At the matrix of the datum:

* `wlp_residual_contractible`: after the clearing, the subdivision, the move and the normal form, the record keeps the
  invariants of the run and the sound forms, describes a clean unmarked state with the value of the instance, has the
  darts of the input and at most one more readout leaf, and the contraction applies at the dart `q₂` of the second
  new vertex;
* `concrete_wlpResidualSpec`: **the residual configuration is a move of the run** (`WLPResidualSpec`).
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

/-- **The residual configuration before the contraction** (Lemma 14.11, Lemma 14.23). At a record `r` of the run of
the instance `x` where the unshaded doubled leaf applies at `d` in the residual configuration, the clearing, the
subdivision of the edge of `φ P_z`, the move for the term and the normal form of the trees give a record `r₂` that
keeps the invariants of the run, writes words of the listed letters and has sound forms; it describes a clean
unmarked state with `Z_W(G,w) = n^q` times its value; it has the darts, the exponent and at most the tree leaves of
`r`, at most one readout leaf more, and the corner leaves and vertices half its darts; its program nodes with three
for each crossing grow by at most `3λ + 8(X + λ) + 4ρ + 16` and its expressions by at most
`clearVertexExprBound λ + 36 + normExprBound λ` (`λ`, `X`, `ρ` the tree leaves, crossings and readout leaves of `r`);
and the contraction applies at the dart `q₂` of the second new vertex. -/
theorem wlp_residual_contractible (W : RouteWireSystem X)
    (x : Input D) (r : Record) (d : ℕ)
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedLeaf d) (hR : (wlpClear r d).wlpResidual d = true) :
    ∃ r₂, (wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder)
        ((wlpClear r d).wlpSub d) d).map (fun r' => normRec (wlpDead ((wlpClear r d).wlpSub d) d r')) = some r₂ ∧
      (∀ r₀, wlpStep (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder)
          ((wlpClear r d).wlpSub d) d = some r₀ →
        ∀ t ∈ (wlpDead ((wlpClear r d).wlpSub d) d r₀).trees,
          t.NodesBelow (wlpDead ((wlpClear r d).wlpSub d) d r₀).program.length) ∧
      RunInv (recordKit X rk) r₂ ∧
      (∀ p < r₂.program.length, MagicBlocks.OnWord (routeBlocks X).letters (r₂.program.word p)) ∧
      r₂.FormsSound (recordKit X rk) (concreteKt X) ∧
      (∃ (nm₂ : Naming) (E : Type) (_ : Fintype E) (_ : DecidableEq E) (Z : OState E),
        Denotes (concreteKt X) (recordKit X rk) r₂ nm₂ Z ∧
        UInv (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) Z ∧ Z.Clean ∧
        value D x = ((concreteKt X).q : ℂ) ^ r₂.q * uvalue (concreteKt X) Z) ∧
      Applies r₂ .contraction ((wlpClear r d).wlpSubZ d) ∧
      r₂.q = r.q ∧ r₂.graph.count = r.graph.count ∧ r₂.treeLeaves ≤ r.treeLeaves ∧
      r₂.treeReadouts ≤ r.treeReadouts + 1 ∧ 2 * (r₂.treeCorners + r₂.vertexTrees.length) = r₂.graph.count ∧
      r₂.programNodes + 3 * r₂.treeCrossings ≤ r.programNodes + 3 * r.treeCrossings + 3 * r.treeLeaves +
        (8 * (r.treeCrossings + r.treeLeaves) + 4 * r.treeReadouts + 16) ∧
      r₂.exprNodes ≤ r.exprNodes + clearVertexExprBound r.treeLeaves + 36 + normExprBound r.treeLeaves := by
  have laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := kitLaws W (routeBlocks X)
  obtain ⟨hrun, -, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH
  have hu' : UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) st := hu
  obtain ⟨e, hde⟩ := hden.exists_e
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
  have hsp₁' : ∃ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) := by
    rw [he₁y]; exact hsp₁
  have htail₁ : ∀ U cz th, hubSplit ((wlpClear r (e y).val).vertexTreeAt ((wlpClear r (e y).val).graph.leafR₂ (e₁ y).val)) = some (U, cz, th) →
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
  obtain ⟨hSA, hIs, hSs, r₂, hstep, E, inst₁, inst₂, Z, nm₂, e₂, hd₂, hu₂, hZc, hval₂, hs₂, hfs₂⟩ :=
    wlp_route_residual X rk W Y (wlpClear r (e y).val) nm₁ e₁ ds y r.treeLeaves huY (clean_clean₃ (Kt := kit (routeBlocks X)) _) hpY
      hsegY hmoveY hwhiteY hhubY hHY hUY hd₁' hs₁ hfs₁ hsh₁' hsp₁' htail₁ hX₁' hro₁ hres₁
  rw [he₁y] at hSA hIs hSs hstep
  -- the normal form
  obtain ⟨nm₃, e₃, hd₃, hrun₃, hon₃, hfs₃, hg₃, hq₃, hc₃, hr₃, hv₃, hl₃, hp₃, hx₃⟩ :=
    normRec_spec (Kt := concreteKt X) (letters := (routeBlocks X).letters) (decs := (routeBlocks X).decs)
      (PM := concretePM X) (recordKit_detachedLocal X rk) Z r₂ nm₂ e₂ hd₂ hu₂ hZc.1 hs₂ hfs₂
  obtain ⟨r₀, h₀, rfl⟩ := wlpDeadStep_some hstep
  obtain ⟨hl₂, hc₂, hq₂, hcv₂⟩ := wlpDeadStep_counts hIs hstep hSs
  have hro₂ := wlpDeadStep_treeReadouts_le hIs hstep hSs
  obtain ⟨b₁, b₂⟩ := wlpStep_budget (concreteFormOps X rk) vacScalar routeDecoder hIs hSs h₀
  obtain ⟨k₁, k₂, k₃, k₄⟩ := wlpDead_counts h₀ hSs
  obtain ⟨f₁, f₂, f₃, f₄, -⟩ := wlpDead_fields (r := (wlpClear r (e y).val).wlpSub (e y).val) (d := (e y).val) (r' := r₀)
  obtain ⟨-, -, -, -, hg₀, -⟩ := wlpStep_parts h₀
  have hcs : 2 * (((wlpClear r (e y).val).wlpSub (e y).val).treeCorners + ((wlpClear r (e y).val).wlpSub (e y).val).vertexTrees.length) = ((wlpClear r (e y).val).wlpSub (e y).val).graph.count :=
    subdivide_cornerIdentity (by rw [hc₁, hv₁, hg₁]; exact hcr)
  have hcv₃ := hcv₂ hcs
  refine ⟨normRec (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀), by rw [h₀]; rfl, ?_, hrun₃, hon₃, hfs₃,
    ⟨nm₃, E, inst₁, inst₂, Z, hd₃.denotes, hu₂, hZc, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r₀' h₀'
    rw [h₀] at h₀'
    cases h₀'
    exact hs₂.treesBelow
  · rw [hval, hq₃, hq₂, show ((wlpClear r (e y).val).wlpSub (e y).val).q = (wlpClear r (e y).val).q from rfl, hq₁, ← hval₂]
    unfold uvalue
    rw [hvY 0 0, hkq]
  · exact hSA.applies_contraction (wlpClear r (e y).val).subFresh (by rw [hg₃, f₁, hg₀]; rfl) hd₃
  · rw [hq₃, hq₂]; exact hq₁
  · rw [hg₃]
    have : ((wlpClear r (e y).val).wlpSub (e y).val).graph.count = (wlpClear r (e y).val).graph.count + 4 := rfl
    rw [hg₁] at this; omega
  · rw [show ((wlpClear r (e y).val).wlpSub (e y).val).treeLeaves = (wlpClear r (e y).val).treeLeaves from subdivide_treeLeaves] at hl₂
    omega
  · rw [hr₃]
    rw [show ((wlpClear r (e y).val).wlpSub (e y).val).treeReadouts = (wlpClear r (e y).val).treeReadouts from subdivide_treeReadouts] at hro₂
    omega
  · rw [hg₃, hc₃, hv₃]; exact hcv₃
  · rw [show ((wlpClear r (e y).val).wlpSub (e y).val).treeCrossings = (wlpClear r (e y).val).treeCrossings from subdivide_treeCrossings,
      show ((wlpClear r (e y).val).wlpSub (e y).val).treeReadouts = (wlpClear r (e y).val).treeReadouts from subdivide_treeReadouts,
      show ((wlpClear r (e y).val).wlpSub (e y).val).programNodes = (wlpClear r (e y).val).programNodes from rfl] at b₁
    have p₁ : (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀).programNodes = r₀.programNodes := by
      unfold Record.programNodes; rw [f₃]
    rw [← k₄, ← p₁] at b₁
    omega
  · rw [show ((wlpClear r (e y).val).wlpSub (e y).val).exprNodes = (wlpClear r (e y).val).exprNodes from rfl] at b₂
    have p₂ : (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀).exprNodes = r₀.exprNodes := by
      unfold Record.exprNodes; rw [f₄]
    rw [← p₂] at b₂
    have : normExprBound (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀).treeLeaves ≤ normExprBound r.treeLeaves := by
      rw [show ((wlpClear r (e y).val).wlpSub (e y).val).treeLeaves = (wlpClear r (e y).val).treeLeaves from subdivide_treeLeaves] at hl₂
      unfold normExprBound; omega
    omega

/-- **The unshaded doubled leaf in the residual configuration at the matrix of the datum** (Lemma 14.11 with
Lemma 14.23): the clearing, the subdivision, the move for the term, the normal form of the trees, the
contraction of the second new vertex and the normal form again are a move of the run at an unshaded doubled leaf. -/
theorem concrete_wlpResidualSpec (W : RouteWireSystem X) :
    WLPResidualSpec D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec := by
  intro x r d hH hA hR
  have laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := kitLaws W (routeBlocks X)
  obtain ⟨r₂, hstep, -, hrun₂, hon₂, hfs₂, ⟨nm₂, E, _, _, Z, hden₂, hu₂, hZc, hval₂⟩, hA₂, hq₂, hcnt₂, hl₂, hro₂,
    hcv₂, hp₂, hx₂⟩ := wlp_residual_contractible X rk W x r d hH hA hR
  obtain ⟨hrun, hdep, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm₀, Dt₀, _, _, st₀, hden₀, -⟩ := hH
  obtain ⟨e₀, hde₀⟩ := hden₀.exists_e
  have h6 : 6 ≤ r.graph.count := by
    refine Record.six_le_count_of_unshadedLeaf hA (fun i hi => ?_) (fun i hi j hj hij => ?_) ?_
    · have hx : (e₀ (st₀.S.left (e₀.symm ⟨i, hi⟩))).val = r.graph.L i := by
        have := hde₀.2.1.1 (e₀.symm ⟨i, hi⟩)
        simp only [Equiv.apply_symm_apply] at this
        exact this
      rw [← hx]
      exact (e₀ _).isLt
    · have hx := hde₀.2.1.1 (e₀.symm ⟨i, hi⟩)
      have hy := hde₀.2.1.1 (e₀.symm ⟨j, hj⟩)
      simp only [Equiv.apply_symm_apply] at hx hy
      have h₁ : e₀ (st₀.S.left (e₀.symm ⟨i, hi⟩)) = e₀ (st₀.S.left (e₀.symm ⟨j, hj⟩)) :=
        Fin.ext (by rw [hx, hy]; exact hij)
      have h₂ := (st₀.S.left).injective (e₀.injective h₁)
      have h₃ := congrArg (fun z => (e₀ z).val) h₂
      simpa using h₃
    · have hx : (e₀ (st₀.S.right (e₀.symm ⟨d, hA.1⟩))).val = r.graph.R d := by
        have := hde₀.2.1.2.1 (e₀.symm ⟨d, hA.1⟩)
        simp only [Equiv.apply_symm_apply] at this
        exact this
      rw [← hx]
      exact (e₀ _).isLt
  -- the contraction
  obtain ⟨R⟩ := m2_record_run (letters := (routeBlocks X).letters) (decs := (routeBlocks X).decs)
    (PM := concretePM X) hden₂ hu₂ hA₂
  cases h : m2Op (concreteFormOps X rk) r₂ ((wlpClear r d).wlpSubZ d) with
  | none =>
    exfalso
    unfold m2Op m2Core at h
    simp at h
  | some r₄ =>
  obtain ⟨c₄, ro₄, l₄, v₄, n₄, q₄⟩ := R.m2Op_counts (concreteFormOps X rk) hu₂ hrun₂ h
  obtain ⟨p₄, x₄⟩ := R.m2Op_budget (concreteFormOps X rk) hu₂ hrun₂ h
  obtain ⟨hrun₄, hfs₄⟩ := concrete_contraction_run W hden₂ hu₂ hZc hrun₂ hfs₂ hon₂ R h
  have hden₄ := m2_denotes (concreteFormOps X rk) (concreteFormOps_rotInv X rk) laws (recordKit_detachedLocal X rk)
    (recordKit_dim X rk) ⟨laws.magic, laws.mate⟩ (recordKit_mapClosure X rk) (recordKit_bank_letters X rk)
    hden₂ hu₂ hZc hrun₂ hfs₂ hon₂ R h
  have hon₄ := R.m2Op_progOn (concreteFormOps X rk) hu₂ hrun₂ h hon₂
  obtain ⟨hu', -, hvalE⟩ := R.next_spec hu₂ laws
  obtain ⟨hu'', hvalC⟩ := uinv_clean₃ laws hu'
  -- the normal form
  have hpos : 0 < r₄.graph.count := by omega
  obtain ⟨e₄, hde₄⟩ := hden₄.exists_e
  obtain ⟨nm₅, e₅, hd₅, hrun₅, hon₅, hfs₅, hg₅, hq₅, hc₅, hr₅, hv₅, hl₅, hp₅, hx₅⟩ :=
    normRec_spec (Kt := concreteKt X) (letters := (routeBlocks X).letters) (decs := (routeBlocks X).decs)
      (PM := concretePM X) (recordKit_detachedLocal X rk) _ r₄ _ e₄ hde₄ hu''
      (clean_clean₃ (Kt := concreteKt X) R.next).1 (hrun₄.stageInv hon₄) hfs₄
  have hop : (wlpResidualOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder)
      normRec (wlpClear r d) d).map normRec = some (normRec r₄) := by
    unfold wlpResidualOp
    rw [hstep, Option.bind_some, h]
    rfl
  have hD₅ := wlpResidual_readoutDepths (concreteFormOps X rk)
    (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) hdep _ hop
  rw [hop]
  -- the bounds
  have hlg := Record.treeLeaves_le_gsize hcr hcnt hrd
  have hX := Record.treeCrossings_le hrun.normal
  have hLr := Record.treeLeaves_eq r
  have hX₂ := Record.treeCrossings_le hrun₂.normal
  have hX₄ := Record.treeCrossings_le hrun₄.normal
  have hit := r₂.items_le hrun₂.keyed
  have hT := (Record.treeNodes_le hrun₂.normal).1
  have hE : 0 < gsize D x := by unfold gsize; have := vertices_pos x; omega
  unfold gsize at hlg hE
  unfold normExprBound clearVertexExprBound at *
  refine ⟨⟨hrun₅, hD₅, ?_, ?_, ?_, hkq, hn, ?_, ?_, nm₅, _, inferInstance, inferInstance, _, hd₅.denotes, hu'',
    clean_clean₃ (concreteKt X) R.next, hon₅, hfs₅, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold gsize; omega
  · rw [hg₅]; omega
  · rw [hg₅, hq₅]; omega
  · rw [hg₅, hc₅, hv₅]; omega
  · rw [hg₅, hr₅]; omega
  · rw [hval₂, hq₅, q₄, hkq]
    unfold uvalue
    rw [hvalC 0 0, hvalE 0 0]
  · simp only [MoveKind.delta]; rw [hq₅, q₄, hq₂]; rfl
  · rw [hg₅]; omega
  · unfold gsize; omega
  · unfold gsize; omega
  · rw [hr₅]; omega
  · rw [hg₅, hc₅, hv₅]; omega

end Route

end SymPlGH.Paper.Section14Record
