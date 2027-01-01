module

public import SymPlGH.Paper.Section14CompositeDiscsWLPMove
public import SymPlGH.Paper.Section14CompositeDiscsClear
public import SymPlGH.Paper.Section14CompositeDiscsMoveM2
public import SymPlGH.Paper.Section14CompositeDiscsRotConcrete
public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordMoveWLPResidualSpec
public import SymPlGH.Paper.Section14RecordMoveScalarsClear

/-!
# The discs at the unshaded doubled leaf at the matrix of the datum (Lemma 14.11; Section 14.10, Lemma 14.43)

The clearing of the hub grows the record (`dGrow_clearVertex`). The record that the move for the term reads, the
cleared record or in the residual configuration the subdivided one, is a record between the stages with the faces of
the leaf; the subdivision keeps the program, the expressions, the forms and the contents of the faces
(`dGrow_of_contents_wlp`). With the emission of the kit, the sides of the rotations read at the matrix of the datum
(`concreteCat_rotReadSpec`), the contraction of the residual configuration (`dGrow_m2Op`) and the normal forms, the
unshaded doubled leaf checks the discs (`concrete_wlp_moveSpecDisc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Decision.Even.Open (OpenKit)

/-- **A step that keeps the program, the expressions and the forms grows the record**, when the contents of its
faces are contents of faces of the record. -/
theorem dGrow_of_contents_wlp {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word}
    {m : ℕ} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {bank : Bool → ℕ → Prop} {s s' : Record}
    (hp : s'.program = s.program) (he : s'.exprs = s.exprs) (hf : s'.forms = s.forms)
    (hc : ∀ f ∈ s'.faces, ∃ g ∈ s.faces, g.2.2 = f.2.2) : Record.DGrow Cat dimE K wk m leg bank s s' := by
  refine ⟨⟨⟨[], by simp [hp]⟩, ⟨[], by simp [he]⟩⟩, fun hb fm hfm => hb fm (by rw [← hf]; exact hfm),
    fun _ Rf _ _ hF => ⟨⟨fun fm hfm => ?_, fun f hf' => ?_, hF.zero⟩, fun j h1 h2 => absurd h2 (by rw [he]; omega)⟩⟩
  · rw [hf] at hfm; rw [he]; exact hF.maps fm hfm
  · obtain ⟨g, hg, hgc⟩ := hc f hf'
    rw [← hgc]; exact hF.faces g hg

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ) (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
  (dimE : ℕ → ℕ) (wk : ℕ → Word) (m : ℕ)

open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Decision.Even.Open in
/-- **The unshaded doubled leaf checks the discs** (Lemma 14.11 with Lemma 14.43), at the matrix of the datum with the
emission of the kit. -/
theorem concrete_wlp_moveSpecDisc (W : RouteWireSystem X) :
    MoveSpecDisc D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      (concreteCat X) dimE wk m leg (fun s b => (recordKit X rk).bank s ((recordKit X rk).wire b)) .unshadedLeaf
      (wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec) := by
  refine moveSpecDisc_of_dGrow' D fun x r r' d hH hA hop _ => ?_
  have hRS := concreteCat_rotReadSpec X rk dimE wk m leg
  have hbl : ∀ σ b, (recordKit X rk).bank σ ((recordKit X rk).wire b) →
      ((recordKit X rk).wire b).1 ∈ (routeBlocks X).letters := fun σ b h => recordKit_bank_letters X rk σ b h
  have hK := recordKit_detachedLocal X rk
  have hbase : ∀ b, ((recordKit X rk).base b).tgt = [(recordKit X rk).wire b] := fun _ => rfl
  have laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := kitLaws W (routeBlocks X)
  have hH' := hH
  obtain ⟨hrun, -, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH'
  have hu' : UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) st := hu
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
  have he₁y : (e₁ y).val = (e y).val := he₁ y
  have hC : Record.DGrow (concreteCat X) dimE (recordKit X rk) wk m leg
      (fun s b => (recordKit X rk).bank s ((recordKit X rk).wire b)) r (wlpClear r (e y).val) :=
    dGrow_clearVertex r (r.graph.R (r.graph.L (e y).val))
  unfold wlpOp at hop
  split_ifs at hop with hR
  · -- the residual configuration
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp hop
    set Lf := st.liftAt c
    set Y := ((Lf.wlpClear y).strip).clean₃ (kit (routeBlocks X))
    obtain ⟨huY, hpY, hvY, -, hcnY, -, hsegY, ⟨rest, hH₀⟩, ⟨Tu, hUv⟩⟩ := wlp_cleaned laws hu' hp spot hwl
    obtain ⟨hmoveY, hwhiteY, hSY⟩ := wlp_cleaned_leaf laws hu' hp spot hwl
    have hHY : (⟨Y.S.right (Y.S.left y), Y.S.right y :: Y.S.left⁻¹ (Y.S.right y) :: (Lf.wlpRecH y).1,
        .copy (.cons (Decision.Even.Open.stackOn (Lf.wlpPs y) (.leaf (Y.cname (Y.S.left⁻¹ (Y.S.right y))))) rest)⟩ :
          VRec Dt) ∈ Y.verts := by
      rw [hSY, hcnY]; exact hH₀
    have hUY : (⟨y, [Y.S.left y], Tu⟩ : VRec Dt) ∈ Y.verts := by rw [hSY]; exact hUv
    have hd₁' : DenotesE (kit (routeBlocks X)) (recordKit X rk) (wlpClear r (e y).val) nm₁ e₁ Y := hd₁
    have hhubY : Y.S.left (Y.S.left (Y.S.right y)) ≠ Y.S.right y := by
      intro h
      have eL : ∀ z, (e₁ (Y.S.left z)).val = (wlpClear r (e y).val).graph.L (e₁ z) := hd₁'.2.1.1
      have eR : ∀ z, (e₁ (Y.S.right z)).val = (wlpClear r (e y).val).graph.R (e₁ z) := hd₁'.2.1.2.1
      have h' : (wlpClear r (e y).val).graph.L ((wlpClear r (e y).val).graph.L ((wlpClear r (e y).val).graph.R (e₁ y).val)) = (wlpClear r (e y).val).graph.R (e₁ y).val := by
        rw [← eR, ← eL, ← eL, h]
      rw [he₁y, hg₁] at h'
      have := cycle_two_le r.graph (r.graph.R (e y).val) h'
      have := hA.2.2.2.2.2.2
      omega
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
    obtain ⟨-, hIs, hSs, -⟩ :=
      wlp_route_residual X rk W Y (wlpClear r (e y).val) nm₁ e₁ ds y r.treeLeaves huY (clean_clean₃ (Kt := kit (routeBlocks X)) _) hpY
        hsegY hmoveY hwhiteY hhubY hHY hUY hd₁' hs₁ hfs₁ hsh₁' hsp₁' htail₁ hX₁' hro₁ hres₁
    rw [he₁y] at hIs hSs
    obtain ⟨r₂, hstep, -, hrun₂, hon₂, -⟩ := wlp_residual_contractible X rk W x r (e y).val hH hA hR
    obtain ⟨r₀, h₀, hr₂⟩ := Option.map_eq_some_iff.mp hstep
    unfold wlpResidualOp at h₃
    rw [h₀] at h₃
    change m2Op (concreteFormOps X rk) (normRec (wlpDead ((wlpClear r (e y).val).wlpSub (e y).val) (e y).val r₀))
      ((wlpClear r (e y).val).wlpSubZ (e y).val) = some r₃ at h₃
    rw [hr₂] at h₃
    set sb := (wlpClear r (e y).val).wlpSub (e y).val
    have hsb : Record.DGrow (concreteCat X) dimE (recordKit X rk) wk m leg
        (fun s b => (recordKit X rk).bank s ((recordKit X rk).wire b)) (wlpClear r (e y).val) sb :=
      dGrow_of_contents_wlp (by simp [sb, Record.wlpSub]) rfl rfl (fun f hf => by
        have hf' : f ∈ (wlpClear r (e y).val).faces.map
            (Record.subFace (wlpClear r (e y).val).graph.count ((wlpClear r (e y).val).wlpSubDart (e y).val)) := hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
        exact ⟨g, hg, rfl⟩)
    have hW := dGrow_wlpStep (concreteFormOps X rk) hRS hbl vacScalar routeDecoder hIs hSs.faces h₀
    have hDd : Record.DGrow (concreteCat X) dimE (recordKit X rk) wk m leg
        (fun s b => (recordKit X rk).bank s ((recordKit X rk).wire b)) r₀ (wlpDead sb (e y).val r₀) :=
      dGrow_of_same ⟨[], by simp [wlpDead]⟩ rfl rfl (fun _ h => h)
    have hN : Record.DGrow (concreteCat X) dimE (recordKit X rk) wk m leg
        (fun s b => (recordKit X rk).bank s ((recordKit X rk).wire b)) (wlpDead sb (e y).val r₀) r₂ := by
      rw [← hr₂]; exact dGrow_normRec _
    have hM := dGrow_m2Op (concreteFormOps X rk) hRS hrun₂ hon₂ h₃
    exact (((((hC.trans hsb).trans hW).trans hDd).trans hN).trans hM).trans (dGrow_normRec r₃)
  · -- the move for the term
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp hop
    obtain ⟨r₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h₃
    have hW := dGrow_wlpStep (concreteFormOps X rk) hRS hbl vacScalar routeDecoder hs₁ hsh₁.faces h₀
    have hDd : Record.DGrow (concreteCat X) dimE (recordKit X rk) wk m leg
        (fun s b => (recordKit X rk).bank s ((recordKit X rk).wire b)) r₀
        (wlpDead (wlpClear r (e y).val) (e y).val r₀) := dGrow_of_same ⟨[], by simp [wlpDead]⟩ rfl rfl (fun _ h => h)
    exact ((hC.trans hW).trans hDd).trans (dGrow_normRec _)

end Route

end SymPlGH.Paper.Section14Composite
