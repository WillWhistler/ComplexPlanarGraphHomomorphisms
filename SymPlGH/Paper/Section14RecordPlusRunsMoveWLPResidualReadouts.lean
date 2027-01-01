module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Readouts
public import SymPlGH.Paper.Section14RecordMoveWLPResidualSpec

/-!
# The unshaded doubled leaf in the residual configuration keeps the readout leaves split (Lemma 14.11, Lemma 14.23)

The subdivision keeps the trees and the program (`Record.readoutsSplit_subdivide`); the contraction keeps the readout
leaves split at a record that keeps the invariants of the run and describes a state of the run, where it applies
(`m2Op_readoutsSplit_of`); so at the matrix of the datum the clearing, the subdivision, the move for the term, the
normal form, the contraction and the normal form again keep them split (`concrete_wlpResidualReadouts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The subdivision keeps the readout leaves split.** -/
theorem Record.readoutsSplit_subdivide {r : Record} (j c : ℕ) (h : r.ReadoutsSplit) :
    (r.subdivide j c).ReadoutsSplit := by
  intro t ht
  show t.ReadoutsSplit r.program
  rw [Record.trees_eq] at ht
  simp only [Record.subdivide, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.flatMap_map] at ht
  rcases ht with (ht | ht | ht) | ht
  · exact h t (by rw [Record.trees_eq]; exact List.mem_append_left _ ht)
  · subst ht; intro o ho; simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
  · subst ht; intro o ho; simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
  · exact h t (by rw [Record.trees_eq]; exact List.mem_append_right _ ht)

section Move

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The contraction keeps the readout leaves split** at a record of the run that describes a state where it
applies. -/
theorem m2Op_readoutsSplit_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (hK : K.DetachedLocal)
    {r r' : Record} {d : ℕ} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt}
    (hrun : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hfs : r.FormsSound K Kt) (hden : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st)
    (hA : Applies r .contraction d) (hR : r.ReadoutsSplit) (hop : m2Op ops r d = some r') : r'.ReadoutsSplit := by
  obtain ⟨R⟩ := m2_record_run (letters := letters) (decs := decs) (PM := PM) hden hu hA
  have hAg := m2RotStage_agree ops r d
  have hC₁ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).1
  have hR₁ : (m2RotStage ops r d).ReadoutsSplit := Record.readoutsSplit_append hR hAg.trees hAg.program
  unfold m2Op at hop
  dsimp only at hop
  obtain ⟨r₂, hcore, rfl⟩ := Option.map_eq_some_iff.mp hop
  exact m2CloseStage_readoutsSplit _ _ _ _ (m2Core_readoutsSplit hu hrun R hAg hC₁ hR₁ hcore)

end Move

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ) {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **The unshaded doubled leaf in the residual configuration keeps the readout leaves split at the matrix of the
datum** (Lemma 14.11 with Lemma 14.23). -/
theorem concrete_wlpResidualReadouts (W : RouteWireSystem X) :
    WLPResidualReadouts D Cat (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) := by
  intro x r d hH hA hR _ _ hRS r' hop
  have laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := kitLaws W (routeBlocks X)
  obtain ⟨r₂, hstep, hb, hrun₂, hon₂, hfs₂, ⟨nm₂, E, _, _, Z, hden₂, hu₂, hZc, -⟩, hA₂, -⟩ :=
    wlp_residual_contractible X rk W x r d hH hA hR
  obtain ⟨hrun, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hon, -, -⟩ := hH
  have hR₁ : (wlpClear r d).ReadoutsSplit := Record.readoutsSplit_clearVertex _ (hrun.stageInv hon) hRS
  have hRsub := Record.readoutsSplit_subdivide ((wlpClear r d).wlpSubDart d) (wlpClear r d).subFresh hR₁
  obtain ⟨r₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hstep
  have hRd := readoutsSplit_wlpDeadStep hRsub h₀ (hb r₀ h₀)
  have hR₂ := Record.readoutsSplit_normRec (hb r₀ h₀) hRd
  unfold wlpResidualOp at hop
  rw [h₀, Option.map_some, Option.bind_some] at hop
  obtain ⟨r₄, h, rfl⟩ := Option.map_eq_some_iff.mp hop
  have hR₄ := m2Op_readoutsSplit_of (concreteFormOps X rk) (concreteFormOps_rotInv X rk) (recordKit_dim X rk)
    ⟨laws.magic, laws.mate⟩ (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) (recordKit_detachedLocal X rk)
    hrun₂ hon₂ hfs₂ hden₂ hu₂ hA₂ hR₂ h
  obtain ⟨R⟩ := m2_record_run (letters := (routeBlocks X).letters) (decs := (routeBlocks X).decs)
    (PM := concretePM X) hden₂ hu₂ hA₂
  obtain ⟨hrun₄, -⟩ := concrete_contraction_run W hden₂ hu₂ hZc hrun₂ hfs₂ hon₂ R h
  have hon₄ := R.m2Op_progOn (concreteFormOps X rk) hu₂ hrun₂ h hon₂
  exact Record.readoutsSplit_normRec (hrun₄.stageInv hon₄).treesBelow hR₄

end Route

end SymPlGH.Paper.Section14Record
