module

public import SymPlGH.Paper.Section14CompositeSourcesWBStageMerge
public import SymPlGH.Paper.Section14CompositeSourcesConcrete
public import SymPlGH.Paper.Section14RecordRotSidesMoveWBConcrete

/-!
# The sources at the unshaded bigon, stage by stage (Theorem 14.10 on records; Section 14.10, Lemma 14.43)

The clearing writes no critical node and, with the hypotheses of the clearing on records (`WBClearSpec`), gives a
record with the invariants between the stages and sound forms; so it grows the record. The term grows the record
(`sGrow_wbTerm`), and so does the normal form of the trees. So the unshaded bigon checks the sources
(`ubOp_moveSpecSrc_stages`), and at the matrix of the datum it checks them from the clearing on records
(`concrete_unshadedBigon_moveSpecSrc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp) {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The unshaded bigon checks the sources** (Theorem 14.10 on records), when its clearing writes no critical node
and gives the records the clearing on records describes, and its term grows the record. -/
theorem ubOp_moveSpecSrc_stages (hK : K.DetachedLocal) (hbase : ∀ b, (K.base b).tgt = [K.wire b])
    (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {clear term : Record → ℕ → Record} (hclear : WBClearSpec Kt K letters decs PM clean ops₀ clear)
    (hgrow : ∀ r i, Record.CGrow r (clear r i)) (hterm : ∀ r i, Record.SGrow K r (term r i))
    (laws : KitLaws Kt letters decs) (hdimpos : ∀ c ∈ letters, 0 < Kt.dim c) (hrot : ops₀.rotInv = true)
    (PL : PassLaws Kt letters) (hmc : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f)) :
    MoveSpecSrc D K Kt letters decs PM .unshadedBigon (ubOp clear term normRec) := by
  intro x r r' d hH hA _ _ hop hrs'
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := id hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨x₀, hwb, hx₀⟩ := wbAt_of_applies hde hu hA
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false x₀
  obtain ⟨c, spot⟩ := exists_spot hu hp
  have hoi := OState.openInv_liftAt hu hp spot
  have hwbL : WBAt (st.liftAt c) x₀ := ⟨hwb.move, hwb.white, hwb.shoreL⟩
  have hbk : ∀ fm ∈ r.forms, OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false fm.left :=
    fun fm hfm => ⟨fun b hb => (hrun.formsInBanks fm hfm).1 b hb, fun b hb => (hrun.formsInBanks fm hfm).2 b hb⟩
  obtain ⟨nm₁, e₁, -, -, -, -, -, -, -, hs₁, hfs₁, -⟩ :=
    hclear st r nm e ds c x₀ laws hdimpos hrot PL hmc hbk hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp spot hoi
      hwbL
  have hC : Record.SGrow K r (clear r (ubDart r.graph d)) := by
    rw [← hx₀]; exact sGrow_of_cGrow hK hbase (hgrow r _) hs₁ hfs₁
  simp only [ubOp, Option.some.injEq] at hop
  subst hop
  have hG := hC.trans ((hterm _ (ubDart r.graph d)).trans (sGrow_normRec _))
  exact finish_sGrow (extends_refl r) rfl rfl hG rfl rfl (fun Rf h => fw_of_holds (r := r) D decs PM hK hbase hH h)
    hrs'

end Move

section Route

open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (p : ℕ)

/-- **The unshaded bigon at the matrix of the datum checks the sources of its critical nodes** (Theorem 14.10 with
Lemma 14.43), from the clearing on records. -/
theorem concrete_unshadedBigon_moveSpecSrc (W : RouteWireSystem X)
    (hclear : WBClearSpec (concreteKt X) (recordKit X p) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
      (concreteFormOps X p) (Record.wbClearRec (concreteFormOps X p))) :
    MoveSpecSrc D (recordKit X p) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .unshadedBigon (ubOp (Record.wbClearRec (concreteFormOps X p))
        (fun r₀ i => let v := Record.vacRec (concreteFormOps X p) r₀ i
          (Record.visitRec (concreteFormOps X p) v i).mergeCloseRoot (concreteFormOps X p) i (v.hasQ i))
        normRec) :=
  ubOp_moveSpecSrc_stages D (recordKit_detachedLocal X p) (fun b => (recordKit_base_vac X p b).2.1)
    (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X))
    (concreteFormOps X p) hclear (wbClearRec_cGrow (concreteFormOps X p))
    (sGrow_wbTerm (concreteFormOps X p) (recordKit_rotSrc X p))
    (kitLaws W (routeBlocks X)) (kit_letters_dim_pos (routeBlocks X)) (concreteFormOps_rotInv X p)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X p)

end Route

end SymPlGH.Paper.Section14Composite
