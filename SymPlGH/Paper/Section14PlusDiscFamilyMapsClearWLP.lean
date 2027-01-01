module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapsWLP
public import SymPlGH.Paper.Section14PlusDiscFamilyFormCost
public import SymPlGH.Paper.Section14RecordMoveWLPRouteSpec
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteTrackFacts

/-! Paying for the stored bigon map at a cleared unshaded leaf (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14OpenUnmarked

section Clear

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- The bigon form chosen by the leaf is stored, so separation applies to its map. -/
theorem LeafShape.map_paid {r : Record} {d : ℕ} (hs : LeafShape r d) (hi : StageInv K letters r)
    (hf : r.FormsSound K Kt) : LeafMapPaid r.exprs (r.bigonForm d).map := by
  obtain ⟨hm, hlt, -⟩ := Record.bigonForm_mem hf hs.faces
  exact fun _ _ hc => hc.form hi.exprBackward hi.belowSep hm hlt

/-- Both branches of the move use the same cleared bigon. -/
theorem wlpClear_map_paid (laws : KitLaws Kt letters decs)
    (hclear : WLPClearSpec Kt K letters decs PM (fun s => (s.strip).clean₃ Kt))
    {x : Input D} {r : Record} {d : ℕ}
    (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .unshadedLeaf d) :
    d < (wlpClear r d).graph.count ∧
      LeafMapPaid (wlpClear r d).exprs ((wlpClear r d).bigonForm d).map := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨y, hmove, hwhite, hy, hhub⟩ := wlpLeafAt_of_applies hde hA
  subst hy
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
  obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove (.inr hhub)
  have hoi := OState.openInv_liftAt hu hp spot
  have hwl : WLPAt (st.liftAt c) y := ⟨spot.leafAt hu hmove hcy, hwhite⟩
  obtain ⟨_, _, -, -, hi, hf, -, -, -, -, -, -, hs, -⟩ :=
    hclear st r nm e ds c y laws hde hu hcl hrun hon hfs hp spot hoi hwl
  exact ⟨hs.trees.dart, hs.map_paid hi hf⟩

end Clear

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

/-- An unshaded leaf in the concrete run charges every new application. -/
theorem concrete_wlpOp_mapsGrow (W : RouteWireSystem X) (x : Input D) (r : Record) (d : ℕ)
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedLeaf d) {r' : Record}
    (hop : wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec r d =
      some r') : MapsGrow r r' := by
  obtain ⟨hd, hold⟩ := wlpClear_map_paid (kitLaws W (routeBlocks X)) (concrete_wlpClearSpec X rk) hH hA
  exact wlpOp_mapsGrow vacScalar routeDecoder (nr := normRec) (fun _ => rfl) hd hold hop

end Route


end SymPlGH.Paper.Section14Record
