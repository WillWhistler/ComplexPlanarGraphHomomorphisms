module

public import SymPlGH.Paper.Section14RecordMoveWLPRouteSpot
public import SymPlGH.Paper.Section14RecordMoveWLPAssembly
public import SymPlGH.Paper.Section14RecordNormRecRun
public import SymPlGH.Paper.Section14RecordMoveWLPClearConcrete

/-!
# The unshaded doubled leaf at the matrix of the datum (Lemma 14.11, Lemma 14.23)

At the matrix of the datum, with the emission of the kit (`leafEmission` for `concreteFormOps`), the term on records
holds (`wlpTermSpec_route`): the cleaned cleared lift has a place of the marks away from the corners of the hub, or its
outer face is a bigon through the corner `P_z`; in both cases the move on records for the term of the aligned bigon
gives a record describing a clean state with the unmarked invariant and the value of the state. So, with the clearing
at the matrix of the datum (`concrete_wlpClearSpec`), the unshaded doubled leaf on records is a move of the run
(`concrete_unshadedLeaf`).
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

/-- **The unshaded doubled leaf for one term on records at the matrix of the datum** (Lemma 14.11, Lemma 14.23). -/
theorem wlpTermSpec_route (W : RouteWireSystem X) :
    WLPTermSpec (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      (fun s => (s.strip).clean₃ (concreteKt X)) (concreteFormOps X rk)
      (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) := by
  intro Dt _ _ st r₁ nm e ds c d lam laws hu hcl hp spot hoi hwl hD hI hFS hS hnr hsp htail hl hro hX
  have laws' : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := laws
  have hu' : UInv (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs (plane (routeBlocks X)) st := hu
  obtain ⟨huY, hpY, -⟩ := wlp_cleaned laws' hu' hp spot hwl
  obtain ⟨hmove, hwhite, -⟩ := wlp_cleaned_leaf laws' hu' hp spot hwl
  rcases exists_spot_wlp huY hpY hmove hwhite with ⟨c', spot', hcd, hki, hr⟩ | hres
  · exact wlp_route_spot X rk W st r₁ nm e ds c d lam hu' hp spot hwl hD hI hFS hS hsp htail hX hro spot' hcd hki hr
  · have hD' : DenotesE (kit (routeBlocks X)) (recordKit X rk) r₁ nm e
        ((((st.liftAt c).wlpClear d).strip).clean₃ (kit (routeBlocks X))) := hD
    have h₁ : r₁.wlpResidual (e d).val = true := wlpResidual_of_state hD' huY hI hpY hres
    rw [hnr] at h₁
    exact absurd h₁ Bool.false_ne_true

/-- **The unshaded doubled leaf at the matrix of the datum** (Lemma 14.11 with Lemma 14.23): the
record operation `wlpOp` with the emission of the kit and the normal form `normRec` is a move of the run at an
unshaded doubled leaf. -/
theorem concrete_unshadedLeaf (W : RouteWireSystem X)
    (hres : WLPResidualSpec D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec)
    (hdep : MoveSpecDepths D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .unshadedLeaf (wlpOp (concreteFormOps X rk)
        (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec)) :
    MoveSpec D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .unshadedLeaf (wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder)
        normRec) :=
  wlpOp_moveSpec D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
    (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec (concrete_wlpClearSpec X rk)
    (wlpTermSpec_route X rk W) (normRec_spec (recordKit_detachedLocal X rk)) hres (kitLaws W (routeBlocks X)) hdep

end Route

end SymPlGH.Paper.Section14Record
