module

public import SymPlGH.Paper.Section14RecordNodesStagesWLP
public import SymPlGH.Paper.Section14RecordNodesCertWLPStage
public import SymPlGH.Paper.Section14RecordNodesClearVertex

/-!
# The unshaded doubled leaf at the matrix of the datum writes every node for consecutive items (Lemma 14.39 (b))

Outside the residual configuration the move is the clearing of the hub, the move for one term and the normal form of
the trees: the clearing writes every node for consecutive items of an intermediate diagram of its tree
(`Record.clearVertex_nodes`), the move for one term for items of the cleared record, of the record with the emitted
vector or of the record after it (`wlpStep_nodeWrittenFor`), and the normal form for items of the record before it
(`concrete_wlpMain_nodes`).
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

/-- **Outside the residual configuration the unshaded doubled leaf writes every node for consecutive items.** -/
theorem concrete_wlpMain_nodes (W : RouteWireSystem X) (x : Input D) (r : Record) (d : ℕ)
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedLeaf d) (hR : (wlpClear r d).wlpResidual d = false) (hT : ExprsTgtShape r.exprs)
    (hRS : r.RotSides) (hP : PlusInv (concreteCat X) (recordKit X rk) r)
    (hFC : FaceCover (concreteCat X) (recordKit X rk) r) {r' : Record}
    (hop : wlpOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec r d =
      some r') :
    Record.NodesConsecutive (concreteCat X) (recordKit X rk) r r' := by
  obtain ⟨R, -, hr', H, hst, hnorm⟩ := concrete_wlpMain_stages X rk W x r d hH hA hR hT hRS hP hFC hop
  set s₁ := wlpClear r d with hs₁d
  set R' := wlpDead s₁ d R with hR'd
  set E := s₁.wlpTrackEmit (concreteFormOps X rk) vacScalar routeDecoder d R' with hEd
  have hs₁ := hst s₁ (by simp)
  have hE := hst E (by simp)
  have hR' := hst R' (by simp)
  obtain ⟨p₁, q₁⟩ := r.clearVertex_nodes (r.graph.R (r.graph.L d))
  have hs₁c : s₁ = r.clearVertex (r.graph.R (r.graph.L d)) := rfl
  rw [← hs₁c] at p₁ q₁
  obtain ⟨p₂, q₂⟩ := wlpStep_nodeWrittenFor (Ls := r :: ([s₁, E] ++ [R'])) H (N := r.program.length) p₁.length_le
    (by simp) (by rw [← hEd]; simp) (by simp)
  have hEp : E.program = R'.program :=
    (Record.wlpTrackPre_fields (concreteFormOps X rk) vacScalar routeDecoder s₁ R' d).1
  have N₁ : Record.NodesConsecutive (concreteCat X) (recordKit X rk) r R' := by
    refine ⟨p₁.trans p₂, [s₁, E], fun s hs => ?_, fun q hq hq' hcd => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨hs₁.1, hs₁.2.1, p₂⟩
      · exact ⟨hE.1, hE.2.1, hEp ▸ List.prefix_refl _⟩
    · by_cases hlt : q < s₁.program.length
      · obtain ⟨L, hL, hTc⟩ := q₁ q hq hlt (hcd.of_prefix p₂ hlt)
        exact .inl ⟨L, hL.of_prefix p₂, .inr ⟨r, s₁, by simp, hTc.mono p₂ le_rfl⟩⟩
      · exact q₂ q (by omega) hq' hcd
  exact N₁.trans hnorm hR'.1 hR'.2.1

/-- **In the residual configuration the unshaded doubled leaf writes every node for consecutive items**: the clearing,
the subdivision, the move for one term, the normal form, the contraction and the normal form again. -/
theorem concrete_wlpResidual_nodes (W : RouteWireSystem X) (x : Input D) (r : Record) (d : ℕ)
    (hH : Holds D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x r)
    (hA : Applies r .unshadedLeaf d) (hR : (wlpClear r d).wlpResidual d = true) (hT : ExprsTgtShape r.exprs)
    (hRS : r.RotSides) (hP : PlusInv (concreteCat X) (recordKit X rk) r)
    (hFC : FaceCover (concreteCat X) (recordKit X rk) r) {r' : Record}
    (hop : (wlpResidualOp (concreteFormOps X rk) (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) normRec
      (wlpClear r d) d).map normRec = some r') :
    Record.NodesConsecutive (concreteCat X) (recordKit X rk) r r' := by
  obtain ⟨r₀, r₄, -, -, -, H, hst, hn₁, hm₂, hn₃⟩ :=
    concrete_wlpResidual_stages X rk W x r d hH hA hR hT hRS hP hFC hop
  set s₁ := wlpClear r d with hs₁d
  set sb := s₁.wlpSub d with hsbd
  set R' := wlpDead sb d r₀ with hR'd
  set E := sb.wlpTrackEmit (concreteFormOps X rk) vacScalar routeDecoder d R' with hEd
  have hs₁ := hst s₁ (by simp)
  have hsb := hst sb (by simp)
  have hE := hst E (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hR' := hst R' (by simp)
  have hnR := hst (normRec R') (by simp)
  have hr₄ := hst r₄ (by simp)
  obtain ⟨p₁, q₁⟩ := r.clearVertex_nodes (r.graph.R (r.graph.L d))
  have hs₁c : s₁ = r.clearVertex (r.graph.R (r.graph.L d)) := rfl
  rw [← hs₁c] at p₁ q₁
  have hsbp : sb.program = s₁.program := rfl
  obtain ⟨p₂, q₂⟩ := wlpStep_nodeWrittenFor (Ls := r :: ([s₁, sb, E] ++ [R'])) H (N := r.program.length)
    (by rw [hsbp]; exact p₁.length_le) (by simp) (by rw [← hEd]; simp) (by simp)
  rw [hsbp] at p₂ q₂
  have hEp : E.program = R'.program :=
    (Record.wlpTrackPre_fields (concreteFormOps X rk) vacScalar routeDecoder sb R' d).1
  have N₁ : Record.NodesConsecutive (concreteCat X) (recordKit X rk) r R' := by
    refine ⟨p₁.trans p₂, [s₁, sb, E], fun s hs => ?_, fun q hq hq' hcd => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨hs₁.1, hs₁.2.1, p₂⟩
      · exact ⟨hsb.1, hsb.2.1, hsbp ▸ p₂⟩
      · exact ⟨hE.1, hE.2.1, hEp ▸ List.prefix_refl _⟩
    · by_cases hlt : q < s₁.program.length
      · obtain ⟨L, hL, hTc⟩ := q₁ q hq hlt (hcd.of_prefix p₂ hlt)
        exact .inl ⟨L, hL.of_prefix p₂, .inr ⟨r, s₁, by simp, hTc.mono p₂ le_rfl⟩⟩
      · exact q₂ q (by omega) hq' hcd
  exact ((N₁.trans hn₁ hR'.1 hR'.2.1).trans hm₂ hnR.1 hnR.2.1).trans hn₃ hr₄.1 hr₄.2.1

end Route

section Final

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **At the matrix of the datum the unshaded doubled leaf writes every node for consecutive items** (Lemma 14.39
(b), along the run of Lemma 14.23). -/
theorem concrete_wlpNodes (W : RouteWireSystem X) :
    MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .unshadedLeaf (concreteOp X W Cp.tagPeriod .unshadedLeaf) := by
  intro x r d hH hA hp hT hRS r' hop
  by_cases hres : (wlpClear r d).wlpResidual d = true
  · have hop' : (wlpResidualOp (concreteFormOps X Cp.tagPeriod)
        (leafEmission (concreteFormOps X Cp.tagPeriod) vacScalar routeDecoder) normRec (wlpClear r d) d).map normRec =
        some r' := by
      simpa only [concreteOp, wlpOp, hres, ite_true] using hop
    exact concrete_wlpResidual_nodes X Cp.tagPeriod W x r d hH hA hres hT hRS hp.1 hp.2.1 hop'
  · exact concrete_wlpMain_nodes X Cp.tagPeriod W x r d hH hA (by simpa using hres) hT hRS hp.1 hp.2.1 hop

end Final

end SymPlGH.Paper.Section14Record
