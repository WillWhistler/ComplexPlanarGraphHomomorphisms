module

public import SymPlGH.Problem.TwoSorted.TwoSortedPhysicalBoundary
public import SymPlGH.Problem.Actual.ActualTwinIndicators
public import SymPlGH.Problem.VertexPathClassValue
public import SymPlGH.Problem.PinnedGraphPhaseMoments

/-!
# Native colour phases on split private vertices

The combined colour domain records the two shores in the class
map. A native twin test factors through that map, with a zero on
the opposite shore. Each split block has a positive core degree,
so its core incidences enforce the shore of its class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open SymPlGH.GHStatement SymPlGH.OrderedVertexPathRefinement SymPlGH.OrderedVertexPathRefinement.Blocks
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- The class of a physical colour. -/
abbrev physicalClass : Fin (l+r) → (Fin c ⊕ Fin d) :=
  phasedBlockClass D.leftClass D.rightClass

/-- The phase of a numbered colour. -/
def numberedPhysicalPhase (x : Fin (l+r)) : F.K :=
  D.physicalPhase (finSumFinEquiv.symm x)

/-- Every numbered physical phase is a root of unity of order dividing the period. -/
theorem numberedPhysicalPhase_pow_period (x : Fin (l+r)) : D.numberedPhysicalPhase x ^ D.period = 1 := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  cases x <;> simp [numberedPhysicalPhase,physicalPhase,D.leftPhase_pow,D.rightPhase_pow]

/-- The forward interaction on the union of the two class shores. -/
def forwardClassBlock : Fin c ⊕ Fin d → Fin c ⊕ Fin d → F.K
  | .inl i, .inr j => D.core i j
  | _, _ => 0

/-- A nonzero entry of the forward class block runs from a left colour to a right colour. -/
theorem forwardClassBlock_shores (x y : Fin c ⊕ Fin d)
    (live : D.forwardClassBlock x y ≠ 0) :
    shoreSide x = false ∧ shoreSide y = true := by
  cases x <;> cases y <;> simp_all [forwardClassBlock,shoreSide]

/-- The native oriented table at shore 0 is the forward class block of the physical classes,
    multiplied on both sides by the numbered physical phases. -/
theorem nativeOriented_zero_eq_phased (x y : Fin (l+r)) :
    D.nativeOrientedTable 0 x y = D.numberedPhysicalPhase x *
      D.forwardClassBlock (D.physicalClass x) (D.physicalClass y) * D.numberedPhysicalPhase y := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
  rcases x with (x | x) <;> rcases y with (y | y) <;>
    simp [numberedPhysicalPhase,physicalPhase,phasedBlockClass,nativeOrientedTable,nativeColourTag,
      forwardClassBlock,nativeTable,originalPresentation,Presentation.symmetricBlockPresentation,
      phasedPresentation,phasedBlock]

/-- The actual binary indicators, one for each shore. -/
def nativeTwinTest (side : Bool) : Matrix (Fin (l+r)) (Fin (l+r)) F.K :=
  if side then D.rightNativeTwinIndicator else D.leftNativeTwinIndicator

/-- The class twin test of a shore. -/
def classTwinTest (side : Bool) : Matrix (Fin c ⊕ Fin d) (Fin c ⊕ Fin d) F.K :=
  Matrix.of fun x y => if shoreSide x = side ∧ x = y then 1 else 0

/-- The native twin test is the class twin test of the physical classes. -/
theorem nativeTwinTest_eq_class (side : Bool) (x y : Fin (l+r)) :
    D.nativeTwinTest side x y = (classTwinTest (F := F) (c := c) (d := d) side)
      (D.physicalClass x) (D.physicalClass y) := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
  cases side <;> cases x <;> cases y <;>
    simp [nativeTwinTest,classTwinTest,phasedBlockClass,leftNativeTwinIndicator,
      rightNativeTwinIndicator,shoreSide]

/-- The moment of a class of a given degree. -/
def physicalClassMoment (x : Fin c ⊕ Fin d) (degree : ℕ) : F.K :=
  ∑ a : Fin (l+r), if D.physicalClass a = x then D.numberedPhysicalPhase a ^ degree else 0

/-- The physical class moment of a left colour is the class moment of the left classes and phases. -/
theorem physicalClassMoment_left (i : Fin c) (degree : ℕ) :
    D.physicalClassMoment (.inl i) degree = classMoment D.leftClass D.leftPhase i degree := by
  unfold physicalClassMoment
  rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl),Fintype.sum_sum_type]
  simp [numberedPhysicalPhase,physicalPhase,phasedBlockClass,classMoment]

/-- The physical class moment of a right colour is the class moment of the right classes and
    phases. -/
theorem physicalClassMoment_right (i : Fin d) (degree : ℕ) :
    D.physicalClassMoment (.inr i) degree = classMoment D.rightClass D.rightPhase i degree := by
  unfold physicalClassMoment
  rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl),Fintype.sum_sum_type]
  simp [numberedPhysicalPhase,physicalPhase,phasedBlockClass,classMoment]

section Split

variable {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    {G : MultiGraph (Fin n ⊕ V) E} {drawing : PlaneDrawing G} {radius : ℝ}
    (T : drawing.Trimming radius) {order : G.IncidenceOrdering} (B : Blocks order)

omit [Fintype V] in
/-- A nonzero product of the forward core factors forces the
declared shore at every private block. -/
private theorem physicalSplit_private_shore (side : Fin n ⊕ V → Bool)
    (source : ∀ e, side (G.src e) = false) (target : ∀ e, side (G.dst e) = true)
    (assign : B.Vertices → Fin c ⊕ Fin d)
    (live : (∏ e, D.forwardClassBlock (assign (B.coreGraph.src e)) (assign (B.coreGraph.dst e))) ≠ 0)
    (v : V) (i : Fin (B.count v)) : shoreSide (assign (.inr ⟨v,i⟩)) = side (.inr v) := by
  let site : B.Vertices := .inr ⟨v,i⟩
  have degree : 0 < B.coreGraph.selectedDegree Finset.univ site := by
    rw [B.coreGraph_private_degree]
    exact B.positive v i
  rw [MultiGraph.degree_eq_dartCard] at degree
  let _ : DecidablePred (fun a : E × Bool => B.coreGraph.dartVertex a = site) :=
    fun _ => Classical.propDecidable _
  let witness := Classical.choice (Fintype.card_pos_iff.mp degree)
  obtain ⟨⟨e,b⟩,hit⟩ := witness
  have edgeLive : D.forwardClassBlock (assign (B.coreGraph.src e)) (assign (B.coreGraph.dst e)) ≠ 0 :=
    fun zero => live (Finset.prod_eq_zero (Finset.mem_univ e) zero)
  have tags := D.forwardClassBlock_shores _ _ edgeLive
  cases b
  · change B.coreGraph.src e = site at hit
    have same : G.src e = Sum.inr v := by
      rw [← B.collapse_coreGraph_src,hit]
      rfl
    rw [← same,source]
    exact (congrArg (fun u => shoreSide (assign u)) hit).symm.trans tags.1
  · change B.coreGraph.dst e = site at hit
    have same : G.dst e = Sum.inr v := by
      rw [← B.collapse_coreGraph_dst,hit]
      rfl
    rw [← same,target]
    exact (congrArg (fun u => shoreSide (assign u)) hit).symm.trans tags.2

omit [Fintype E] in
private theorem nativeClassLinkProduct_eq (side : Fin n ⊕ V → Bool)
    (assign : B.Vertices → Fin c ⊕ Fin d)
    (privateShore : ∀ v i, shoreSide (assign (.inr ⟨v,i⟩)) = side (.inr v)) :
    B.classLinkProduct (fun v => classTwinTest (F := F) (side (.inr v))) assign =
      B.classLinkProduct (fun _ => linkTest) assign := by
  unfold classLinkProduct
  apply Finset.prod_congr rfl
  intro v _
  apply Finset.prod_congr rfl
  intro e _
  by_cases same : B.sameBlock v e
  · simp only [ite_eq_left same]
  · simp only [ite_eq_right same,atDart,classTwinTest,linkTest,Matrix.of_apply,privateShore,true_and]
    split <;> simp_all

/-- The physical split graph has the class-weighted sum of the
original graph, times the phase of each pinned physical colour. -/
theorem pinnedNativeSplit_eq_productMoments (side : Fin n ⊕ V → Bool)
    (source : ∀ e, side (G.src e) = false) (target : ∀ e, side (G.dst e) = true)
    (positive : ∀ v, 0 < B.count v) (pins : Fin n → Fin (l+r)) :
    pinnedPlaneGraphValue (graph T order)
      (B.labels T (fun _ => D.nativeOrientedTable 0) (fun v => D.nativeTwinTest (side (.inr v))))
      (boundary order) pins =
      (∏ i : Fin n, D.numberedPhysicalPhase (pins i) ^ B.coreGraph.selectedDegree Finset.univ (.inl i)) *
        ∑ f : V → Fin c ⊕ Fin d,
          let a := Sum.elim (D.physicalClass ∘ pins) f
          (∏ e, D.forwardClassBlock (a (G.src e)) (a (G.dst e))) *
            ∏ v, ∏ i : Fin (B.count v), D.physicalClassMoment (f v) (B.size v i) := by
  rw [B.pinnedPlaneGraphValue_splitBlocks]
  have tests (a : B.Vertices → Fin (l+r)) :
      B.classLinkProduct (fun v => D.nativeTwinTest (side (.inr v))) a =
        B.classLinkProduct (fun v => classTwinTest (F := F) (side (.inr v))) (D.physicalClass ∘ a) := by
    simp only [classLinkProduct, Function.comp_apply,D.nativeTwinTest_eq_class]
  simp_rw [D.nativeOriented_zero_eq_phased,tests]
  have phases := sum_phased_boundary_classMoments B.coreGraph D.physicalClass D.numberedPhysicalPhase
    (fun _ => D.forwardClassBlock)
    (B.classLinkProduct (fun v => classTwinTest (F := F) (side (.inr v)))) pins
  refine Eq.trans ?_ (phases.trans ?_)
  · refine Finset.sum_congr (Finset.ext fun a => by simp only [Finset.mem_univ]) ?_
    intro a _
    by_cases good : ∀ i, a (.inl i) = pins i
    · simp only [ite_eq_left good]
    · simp only [ite_eq_right good]
  congr 1
  trans ∑ u : (Σ v, Fin (B.count v)) → Fin c ⊕ Fin d,
      let a := Sum.elim (D.physicalClass ∘ pins) u
      ((∏ e, D.forwardClassBlock (a (B.coreGraph.src e)) (a (B.coreGraph.dst e))) *
        B.classLinkProduct (fun _ => linkTest) a) *
        ∏ x, D.physicalClassMoment (u x) (B.size x.1 x.2)
  · refine Finset.sum_congr (Finset.ext fun u => by simp only [Finset.mem_univ]) ?_
    intro u _
    dsimp only
    simp only [B.coreGraph_private_degree,physicalClassMoment]
    let a := Sum.elim (D.physicalClass ∘ pins) u
    by_cases zero : (∏ e, D.forwardClassBlock (a (B.coreGraph.src e)) (a (B.coreGraph.dst e))) = 0
    · change (∏ e, D.forwardClassBlock (a (B.coreGraph.src e)) (a (B.coreGraph.dst e))) * _ * _ =
        (∏ e, D.forwardClassBlock (a (B.coreGraph.src e)) (a (B.coreGraph.dst e))) * _ * _
      simp only [zero,zero_mul]
    · rw [nativeClassLinkProduct_eq B side a (D.physicalSplit_private_shore B side source target a zero)]
  · exact B.sum_splitClassWeights positive (D.physicalClass ∘ pins) (fun _ => D.forwardClassBlock)
      (fun x q => D.physicalClassMoment q (B.size x.1 x.2))

end Split
end SymPlGH.TwoSorted.TwinPhaseCompletionData
