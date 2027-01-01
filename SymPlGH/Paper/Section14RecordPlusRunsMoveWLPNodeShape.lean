module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPResidualReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexNodeShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NodeShape

/-!
# The unshaded doubled leaf keeps the node shape of the readout leaves (Lemma 14.11, Lemma 14.23)

The move for one term keeps the node shape: the trees after it are trees of the cleared record, the tree of the leaf,
and the new tree of the hub, whose readout leaves are those of the further legs of the old one and the readout leaf
of (B2) without absorbed crossings (`readoutsNodeShape_wlpDeadStep`). With the clearing
(`Record.readoutsNodeShape_clearVertex`) and the normal form (`Record.readoutsNodeShape_normRec`) the unshaded doubled
leaf keeps the node shape outside the residual configuration; in it, the subdivision keeps the trees and the
program, and the contraction keeps the node shape (`m2Op_readoutsNodeShape_of`): `wlpOp_moveSpecNodeShape`,
`concrete_wlpResidualNodeShape`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
  FieldReaderCycle SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14OpenUnmarked

section Step

variable {K : RecordKit} {letters : List ℕ} {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- **The move for one term keeps the node shape of the readout leaves.** -/
theorem readoutsNodeShape_wlpDeadStep (h₁ : r.ReadoutsNodeShape) (hstep : wlpStep ops lk r d = some r') :
    (wlpDead r d r').ReadoutsNodeShape := by
  obtain ⟨U, cz, th, hs, -, -, -, ⟨more, hm⟩, -⟩ := wlpStep_parts hstep
  have hprog : (wlpDead r d r').program = r.program ++ more := by rw [wlpDead_fields.2.2.1, hm]
  intro t ht
  rw [hprog]
  rcases wlpDead_trees_sub ht with ht' | ht'
  · rcases wlpStep_trees_cases hstep hs t ht' with rfl | ht'' | rfl
    · intro o ho
      rw [hubAfter_readoutLeaves] at ho
      rcases List.mem_append.mp ho with ho | ho
      · cases hro : r.leafReadout lk d with
        | none => rw [hro] at ho; simp [wlpRoLeaves] at ho
        | some v =>
          obtain ⟨key, k, p⟩ := v
          rw [hro] at ho
          simp only [wlpRoLeaves, List.mem_singleton] at ho
          subst ho
          trivial
      · have hmem := r.mem_trees_of_vertex (hub_mem_trees hs)
        exact RTree.readoutsNodeShape_append more (h₁ _ hmem) o (hubSplit_readoutLeaves hs o ho)
    · exact RTree.readoutsNodeShape_append more (h₁ t ht'')
    · rcases r.vertexTreeAt_cases d with hl | hl
      · exact RTree.readoutsNodeShape_append more (h₁ _ (r.mem_trees_of_vertex hl))
      · rw [hl]; exact readoutsNodeShape_of_nil rfl
  · exact RTree.readoutsNodeShape_append more (h₁ t ht')

/-- **The subdivision keeps the node shape of the readout leaves.** -/
theorem Record.readoutsNodeShape_subdivide {r : Record} (j c : ℕ) (h : r.ReadoutsNodeShape) :
    (r.subdivide j c).ReadoutsNodeShape := by
  intro t ht
  show t.ReadoutsNodeShape r.program
  rw [Record.trees_eq] at ht
  simp only [Record.subdivide, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.flatMap_map] at ht
  rcases ht with (ht | ht | ht) | ht
  · exact h t (by rw [Record.trees_eq]; exact List.mem_append_left _ ht)
  · subst ht; intro o ho; simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
  · subst ht; intro o ho; simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
  · exact h t (by rw [Record.trees_eq]; exact List.mem_append_right _ ht)

end Step

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The unshaded doubled leaf in the residual configuration keeps the node shape of the readout leaves.** -/
def WLPResidualNodeShape {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .unshadedLeaf d →
    (wlpClear r d).wlpResidual d = true → PlusInv Cat K r → FaceCover Cat K r → r.ReadoutsSplit →
    r.ReadoutsNodeShape →
    ∀ r', (wlpResidualOp ops lk normRec (wlpClear r d) d).map normRec = some r' → r'.ReadoutsNodeShape

/-- **The unshaded doubled leaf keeps the node shape of the readout leaves** (Lemma 14.11 with Lemma 14.23). -/
theorem wlpOp_moveSpecNodeShape {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hclear : WLPClearSpec Kt K letters decs PM (fun s => (s.strip).clean₃ Kt))
    (hterm : WLPTermSpec K Kt letters decs PM (fun s => (s.strip).clean₃ Kt) ops lk)
    (laws : KitLaws Kt letters decs)
    (hresN : WLPResidualNodeShape D Cat K Kt letters decs PM ops lk) :
    MoveSpecNodeShape Cat K D Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec) := by
  intro x r d hH hA hP hC hR hN r' hop
  by_cases hres : (wlpClear r d).wlpResidual d = true
  · simp only [wlpOp, hres, ite_true] at hop
    exact hresN x r d hH hA hres hP hC hR hN r' hop
  refine (wlpOp_stages D Cat K Kt letters decs PM ops lk hF hCat hNew hK hclear hterm laws
    (fun r r₁ => r.ReadoutsSplit ∧ r.ReadoutsNodeShape → r₁.ReadoutsSplit ∧ r₁.ReadoutsNodeShape)
    (fun r₁ r₂ => r₁.ReadoutsSplit ∧ r₁.ReadoutsNodeShape → r₂.ReadoutsSplit ∧ r₂.ReadoutsNodeShape)
    (fun r₂ => r₂.ReadoutsSplit ∧ r₂.ReadoutsNodeShape → (normRec r₂).ReadoutsSplit ∧ (normRec r₂).ReadoutsNodeShape)
    (fun r r' => r.ReadoutsSplit ∧ r.ReadoutsNodeShape → r'.ReadoutsSplit ∧ r'.ReadoutsNodeShape)
    ?_ ?_ ?_ ?_ x r d hH hA (by simpa using hres) r' hop ⟨hR, hN⟩).2
  · intro _ _ _ _ Dt _ _ st r nm e ds c d _ _ _ hrun hon _ _ _ _ _ _ _ _ _ _ _ _ _ hr
    exact ⟨Record.readoutsSplit_clearVertex _ (hrun.stageInv hon) hr.1,
      Record.readoutsNodeShape_clearVertex _ (hrun.stageInv hon) hr.2⟩
  · intro _ _ _ _ Dt _ _ st r₁ nm e ds c d _ _ _ _ _ _ _ _ _ _ _ _ r₂ hstep E _ _ Z _ _ _ _ _ hs₂ _ hr
    obtain ⟨r'', h'', rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact ⟨readoutsSplit_wlpDeadStep hr.1 h'' fun t ht => hs₂.treesBelow t ht,
      readoutsNodeShape_wlpDeadStep hr.2 h''⟩
  · intro Dt _ _ st r nm e _ _ _ hs _ hr
    exact ⟨Record.readoutsSplit_normRec hs.treesBelow hr.1, Record.readoutsNodeShape_normRec hs.treesBelow hr.1 hr.2⟩
  · intro r r₁ r₂ q₁ q₂ q₃ hr
    exact q₃ (q₂ (q₁ hr))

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

/-- **The unshaded doubled leaf in the residual configuration keeps the node shape of the readout leaves at the
matrix of the datum** (Lemma 14.11 with Lemma 14.23). -/
theorem concrete_wlpResidualNodeShape (W : RouteWireSystem X) :
    WLPResidualNodeShape D Cat (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) := by
  intro x r d hH hA hR _ _ hRS hNS r' hop
  have laws : KitLaws (kit (routeBlocks X)) (routeBlocks X).letters (routeBlocks X).decs := kitLaws W (routeBlocks X)
  obtain ⟨r₂, hstep, hb, hrun₂, hon₂, hfs₂, ⟨nm₂, E, _, _, Z, hden₂, hu₂, hZc, -⟩, hA₂, -⟩ :=
    wlp_residual_contractible X rk W x r d hH hA hR
  obtain ⟨hrun, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hon, -, -⟩ := hH
  have hR₁ : (wlpClear r d).ReadoutsSplit := Record.readoutsSplit_clearVertex _ (hrun.stageInv hon) hRS
  have hN₁ : (wlpClear r d).ReadoutsNodeShape := Record.readoutsNodeShape_clearVertex _ (hrun.stageInv hon) hNS
  have hRsub := Record.readoutsSplit_subdivide ((wlpClear r d).wlpSubDart d) (wlpClear r d).subFresh hR₁
  have hNsub := Record.readoutsNodeShape_subdivide ((wlpClear r d).wlpSubDart d) (wlpClear r d).subFresh hN₁
  obtain ⟨r₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hstep
  have hRd := readoutsSplit_wlpDeadStep hRsub h₀ (hb r₀ h₀)
  have hNd := readoutsNodeShape_wlpDeadStep hNsub h₀
  have hR₂ := Record.readoutsSplit_normRec (hb r₀ h₀) hRd
  have hN₂ := Record.readoutsNodeShape_normRec (hb r₀ h₀) hRd hNd
  unfold wlpResidualOp at hop
  rw [h₀, Option.map_some, Option.bind_some] at hop
  obtain ⟨r₄, h, rfl⟩ := Option.map_eq_some_iff.mp hop
  have hR₄ := m2Op_readoutsSplit_of (concreteFormOps X rk) (concreteFormOps_rotInv X rk) (recordKit_dim X rk)
    ⟨laws.magic, laws.mate⟩ (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) (recordKit_detachedLocal X rk)
    hrun₂ hon₂ hfs₂ hden₂ hu₂ hA₂ hR₂ h
  have hN₄ := m2Op_readoutsNodeShape_of (concreteFormOps X rk) (concreteFormOps_rotInv X rk) (recordKit_dim X rk)
    ⟨laws.magic, laws.mate⟩ (recordKit_mapClosure X rk) (recordKit_bank_letters X rk) (recordKit_detachedLocal X rk)
    hrun₂ hon₂ hfs₂ hden₂ hu₂ hA₂ hR₂ hN₂ h
  obtain ⟨R⟩ := m2_record_run (letters := (routeBlocks X).letters) (decs := (routeBlocks X).decs)
    (PM := concretePM X) hden₂ hu₂ hA₂
  obtain ⟨hrun₄, -⟩ := concrete_contraction_run W hden₂ hu₂ hZc hrun₂ hfs₂ hon₂ R h
  have hon₄ := R.m2Op_progOn (concreteFormOps X rk) hu₂ hrun₂ h hon₂
  exact Record.readoutsNodeShape_normRec (hrun₄.stageInv hon₄).treesBelow hR₄ hN₄

end Route

end SymPlGH.Paper.Section14Record
