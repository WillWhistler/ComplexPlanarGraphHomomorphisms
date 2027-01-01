module

public import SymPlGH.Paper.Section14RecordMoveWLPResidualSpec
public import SymPlGH.Paper.Section14RecordRotSidesStageWLP
public import SymPlGH.Paper.Section14RecordRotSidesStageWBClearSteps
public import SymPlGH.Paper.Section14RecordRotSidesMoveWB

/-!
# The unshaded doubled leaf keeps the sides of the maps of the rotations at the matrix of the datum (Lemma 14.11)

The move clears the hub (`Record.clearVertex_rotGrow`), makes the term with the emission of the kit
(`wlpStep_rotSides`) and brings the trees to normal form (`normRec_rotGrow`); in the residual configuration it makes
the term at the subdivided record and contracts the second new vertex (`m2Op_rotSides`) between the normal forms.
Each step keeps the sides of the maps of the rotations, at records that keep the invariants between the stages
(`concrete_wlpClearSpec`, `wlp_route_residual`, `normRec_spec`), so the move keeps them
(`concrete_unshadedLeaf_rotSides`).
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

/-- **The residual configuration keeps the sides of the maps of the rotations** (Lemma 14.11, Lemma 14.23). -/
theorem wlp_residual_rotSides (W : RouteWireSystem X)
    (x : Input D) (r : Record) (d : ℕ)
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedLeaf d) (hR : (wlpClear r d).wlpResidual d = true) (hRS : r.RotSides) {r' : Record}
    (hop : (wlpResidualOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec
      (wlpClear r d) d).map normRec = some r') : r'.RotSides := by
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
  have hinv := concreteFormOps_rotInv X rk
  -- the clearing and the subdivision
  have h₁ : (wlpClear r (e y).val).RotSides := (Record.clearVertex_rotGrow (hrun.stageInv hon) _).2 hRS
  have h₂ : ((wlpClear r (e y).val).wlpSub (e y).val).RotSides := Record.rotSides_congr rfl rfl h₁
  -- the term and the normal form
  have h₃ : r₀.RotSides := wlpStep_rotSides (concreteFormOps X rk) hinv vacScalar routeDecoder hIs hSs.faces h₂ h₀
  have h₄ : (normRec (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀)).RotSides :=
    (normRec_rotGrow _).2 (Record.rotSides_congr rfl rfl h₃)
  -- the contraction and the normal form again
  unfold wlpResidualOp at hop
  rw [h₀] at hop
  simp only [Option.map_some, Option.bind_some, Option.map_eq_some_iff] at hop
  obtain ⟨r₅, h₅, rfl⟩ := hop
  exact (normRec_rotGrow _).2 (m2Op_rotSides (concreteFormOps X rk) hinv hrun₃ h₄ _ h₅)

/-- **The unshaded doubled leaf at the matrix of the datum keeps the sides of the maps of the rotations** (Lemma 14.11
with Lemma 14.23). -/
theorem concrete_unshadedLeaf_rotSides (W : RouteWireSystem X) :
    MoveSpecRotSides D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .unshadedLeaf (wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder)
        normRec) := by
  intro x r d hH hA hRS r' hop
  unfold wlpOp at hop
  split at hop
  · next hR => exact wlp_residual_rotSides X rk W x r d hH hA hR hRS hop
  · next hR =>
    have hR' : (wlpClear r d).wlpResidual d = false := by simpa using hR
    have laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := kitLaws W (routeBlocks X)
    obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := hH
    obtain ⟨e, hde⟩ := hden.exists_e
    obtain ⟨y, hmove, hwhite, hy, hhub⟩ := wlpLeafAt_of_applies hde hA
    subst hy
    obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
      hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
    obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove (.inr hhub)
    have hoi := OState.openInv_liftAt hu hp spot
    have hwl : WLPAt (st.liftAt c) y := ⟨spot.leafAt hu hmove hcy, hwhite⟩
    obtain ⟨nm₁, e₁, hd₁, he₁, hs₁, hfs₁, hg₁, hq₁, hc₁, hr₁, hv₁, hl₁, hsh₁, hsp₁, hp₁, hx₁, hX₁⟩ :=
      concrete_wlpClearSpec X rk st r nm e ds c y laws hde hu hcl hrun hon hfs hp spot hoi hwl
    have hinv := concreteFormOps_rotInv X rk
    have h₁ : (wlpClear r (e y).val).RotSides := (Record.clearVertex_rotGrow (hrun.stageInv hon) _).2 hRS
    obtain ⟨r₂, hr₂, rfl⟩ := Option.map_eq_some_iff.mp hop
    obtain ⟨r₀, h₀, rfl⟩ := wlpDeadStep_some hr₂
    have h₃ := wlpStep_rotSides (concreteFormOps X rk) hinv vacScalar routeDecoder hs₁ hsh₁.faces h₁ h₀
    exact (normRec_rotGrow _).2 (Record.rotSides_congr rfl rfl h₃)

end Route

end SymPlGH.Paper.Section14Record
