module

public import SymPlGH.Problem.TwoSorted.TwoSortedActualPendantGraph

/-!
# Actual ordered assembly for framed pendant substitutions

Number the attached occurrence graph by its shores, with every
private field in the original palette. The unfolding of the pinned
sum gives exactly the required product of rooted readings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree nativeColourTag nativeColourTag_finSumFinEquiv)
open scoped Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool} {D : FramedProductData P R}
  {L : LeftFramedPendantShift D} {T : RightFramedPendantShift D}
  {H : ResidueBoundaryGadget D.residuePalette word}

namespace FramedPendantPlacement

variable (C : FramedPendantPlacement L T H)

set_option backward.isDefEq.respectTransparency false in
/-- Every legal private placement is one numbered original gadget. -/
def assemble : ResidueBoundaryGadget R word := by
  let G := C.occurrenceGraph
  let drawing := Classical.choice C.exists_orderedDrawing
  let ports := G.portNumber C.attachedPorts
  let input : FieldedInput P :=
    { graph := G.planeInput drawing.drawing
      leftMarks := fun v => C.leftRows (G.vertexNumber.symm (.inl v))
      rightMarks := fun v => C.rightRows (G.vertexNumber.symm (.inr v)) }
  refine ⟨input,ports,fun i => (G.vertexNumber_side (C.attachedPorts i)).trans (C.attachedPorts_typed i),
    G.planeInput_ordered drawing,?_⟩
  have private_old (v : C.Vertex) (off : G.vertexNumber v ∉ Set.range ports) :
      v ∉ Set.range C.attachedPorts := by
    rintro ⟨i,read⟩
    exact off ⟨i,congrArg G.vertexNumber read⟩
  constructor
  · intro v off
    let a := G.vertexNumber.symm (Sum.inl v)
    have place : G.vertexNumber a = .inl v := G.vertexNumber.apply_symm_apply _
    have left : C.side a = false := by
      have read := G.vertexNumber_side a
      rw [place] at read
      exact read.symm
    have privateVertex := private_old a (by rw [place]; exact off)
    have degree := G.vertexDegree_numbered a
    rw [place] at degree
    change input.graph.val.leftDegree v = C.graph.degree a at degree
    change ((C.leftRows a).map R.left_grade).sum % R.leftOrder =
      input.graph.val.leftDegree v % R.leftOrder
    rw [degree]
    exact C.leftRows_legal a left privateVertex
  · intro v off
    let a := G.vertexNumber.symm (Sum.inr v)
    have place : G.vertexNumber a = .inr v := G.vertexNumber.apply_symm_apply _
    have right : C.side a = true := by
      have read := G.vertexNumber_side a
      rw [place] at read
      exact read.symm
    have privateVertex := private_old a (by rw [place]; exact off)
    have degree := G.vertexDegree_numbered a
    rw [place] at degree
    change input.graph.val.rightDegree v = C.graph.degree a at degree
    change ((C.rightRows a).map R.right_grade).sum % R.rightOrder =
      input.graph.val.rightDegree v % R.rightOrder
    rw [degree]
    exact C.rightRows_legal a right privateVertex

/-- The assembled pendant gadget has unmarked terminals. -/
theorem assemble_unmarked : C.assemble.UnmarkedTerminals := by
  let G := C.occurrenceGraph
  constructor
  · rintro v ⟨i,read⟩
    change G.vertexNumber (C.attachedPorts i) = Sum.inl v at read
    change C.leftRows (G.vertexNumber.symm (.inl v)) = []
    have inverse := (congrArg G.vertexNumber.symm read).symm.trans (G.vertexNumber.symm_apply_apply _)
    exact (congrArg C.leftRows inverse).trans (C.leftRows_at_port i)
  · rintro v ⟨i,read⟩
    change G.vertexNumber (C.attachedPorts i) = Sum.inr v at read
    change C.rightRows (G.vertexNumber.symm (.inr v)) = []
    have inverse := (congrArg G.vertexNumber.symm read).symm.trans (G.vertexNumber.symm_apply_apply _)
    exact (congrArg C.rightRows inverse).trans (C.rightRows_at_port i)

/-- The embedding of the left host vertices into the left vertices of the assembly. -/
def embedLeft : Fin H.input.graph.val.leftVertices ↪ Fin C.assemble.input.graph.val.leftVertices :=
  ⟨fun v => C.occurrenceGraph.leftNumber ⟨.inl (.inl v),rfl⟩,
    fun _ _ eq => Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val (C.occurrenceGraph.leftNumber.injective eq)))⟩

/-- The embedding of the right host vertices into the right vertices of the assembly. -/
def embedRight : Fin H.input.graph.val.rightVertices ↪ Fin C.assemble.input.graph.val.rightVertices :=
  ⟨fun v => C.occurrenceGraph.rightNumber ⟨.inl (.inr v),rfl⟩,
    fun _ _ eq => Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val (C.occurrenceGraph.rightNumber.injective eq)))⟩

/-- The ports of the assembled pendant gadget are the embedded original ports. -/
theorem assemble_ports (i : Fin n) : Sum.map C.embedLeft C.embedRight (H.ports i) = C.assemble.ports i := by
  change Sum.map C.embedLeft C.embedRight (H.ports i) = C.occurrenceGraph.vertexNumber (.inl (H.ports i))
  rcases H.ports i with v | v
  · exact (C.occurrenceGraph.vertexNumber_left ⟨.inl (.inl v),rfl⟩).symm
  · exact (C.occurrenceGraph.vertexNumber_right ⟨.inl (.inr v),rfl⟩).symm

/-- The assembled pendant gadget keeps the boundary degrees of the ports. -/
theorem assemble_portDegree (i : Fin n) :
    boundaryVertexDegree H.input.graph.val (H.ports i) =
      boundaryVertexDegree C.assemble.input.graph.val (C.assemble.ports i) := by
  exact ((C.occurrenceGraph.vertexDegree_numbered (C.attachedPorts i)).trans
    (C.attached_port_degree i)).symm

private def rowWeight (v : C.Vertex) (x : Fin (l+r)) : P.field.K :=
  Sum.elim (gradedProductTable P.leftFields (C.leftRows v))
    (gradedProductTable P.rightFields (C.rightRows v)) (finSumFinEquiv.symm x)

private def hostWeight (v : HostVertex (H := H)) (x : Fin (l+r)) : P.field.K :=
  sideSupportedWeight (shoreSide v)
    (mergeShoreWeights (fun a => gradedProductTable P.leftFields (C.leftMarks a))
      (fun b => gradedProductTable P.rightFields (C.rightMarks b)) v) x

@[simp] theorem tag_castAdd (x : Fin l) : nativeColourTag (Fin.castAdd r x) = 0 :=
  nativeColourTag_finSumFinEquiv (.inl x)

@[simp] theorem tag_natAdd (y : Fin r) : nativeColourTag (Fin.natAdd l y) = 1 :=
  nativeColourTag_finSumFinEquiv (.inr y)

@[simp] theorem weight_castAdd {a b : ℕ} (left : Fin a → Fin l → P.field.K)
    (right : Fin b → Fin r → P.field.K) (v : Fin a) (x : Fin l) :
    mergeShoreWeights left right (Sum.inl v) (Fin.castAdd r x) = left v x :=
  mergeShoreWeights_left left right v x

@[simp] theorem weight_natAdd {a b : ℕ} (left : Fin a → Fin l → P.field.K)
    (right : Fin b → Fin r → P.field.K) (v : Fin b) (y : Fin r) :
    mergeShoreWeights left right (Sum.inr v) (Fin.natAdd l y) = right v y :=
  mergeShoreWeights_right left right v y

private theorem weight_cases :
    (fun v => sideSupportedWeight (C.side v) (C.rowWeight v)) =
      Sum.elim C.hostWeight (fun p : Sigma C.Private => (C.sitePiece p.1.1).oneRootPrivateWeight p.2) := by
  funext v x
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  rcases v with v | ⟨i,w⟩
  · rcases v with a | b <;> rcases z with x | y
    all_goals simp [rowWeight,hostWeight,sideSupportedWeight,side,leftRows,rightRows,
      shoreSide,boolShoreTag]
  · rcases read : w.val with a | b <;> rcases z with x | y
    all_goals
      simp [rowWeight,sideSupportedWeight,side,leftRows,rightRows,
        ResidueBoundaryGadget.oneRootPrivateWeight,ResidueBoundaryGadget.oneRootWeight,
        mergeShoreWeights,read,shoreSide,boolShoreTag]

private theorem effective_weights (v : HostVertex (H := H)) (x : Fin (l+r)) :
    C.hostWeight v x * rootedWeightedValue (C.sitePiece v).oneRootGraph (symmetricBlock P.block)
        (C.sitePiece v).oneRootPrivateWeight x ^ C.copyCount v =
      sideSupportedWeight (shoreSide v) (mergeShoreWeights C.effectiveLeft C.effectiveRight v) x := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  rcases v with a | b <;> rcases z with x | y
  · have root := L.pendant.oneRootedWeightedValue_eq_tensor L.unmarked (.inl x) rfl
    change _ * rootedWeightedValue L.pendant.oneRootGraph (symmetricBlock P.block)
        L.pendant.oneRootPrivateWeight (finSumFinEquiv (Sum.inl x)) ^ _ = _
    rw [root]
    simp [hostWeight,sideSupportedWeight,copyCount,shoreSide,boolShoreTag,effectiveLeft]
  · simp [hostWeight,sideSupportedWeight,shoreSide,boolShoreTag]
  · simp [hostWeight,sideSupportedWeight,shoreSide,boolShoreTag]
  · have root := T.pendant.oneRootedWeightedValue_eq_tensor T.unmarked (.inr y) rfl
    change _ * rootedWeightedValue T.pendant.oneRootGraph (symmetricBlock P.block)
        T.pendant.oneRootPrivateWeight (finSumFinEquiv (Sum.inr y)) ^ _ = _
    rw [root]
    simp [hostWeight,sideSupportedWeight,copyCount,shoreSide,boolShoreTag,effectiveRight]

set_option backward.isDefEq.respectTransparency false in
/-- The resulting tensor has exactly the weighted host reading
with each copied gadget summed at its identified root. -/
theorem assemble_tensor (colour : Fin n → Fin l ⊕ Fin r) :
    C.assemble.tensor colour = H.weightedRead P.block C.effectiveLeft C.effectiveRight colour := by
  let G := C.occurrenceGraph
  have left : G.leftWeight G.numbering C.rowWeight =
      fun v => gradedProductTable P.leftFields (C.assemble.input.leftMarks v) := by
    funext v x
    change C.rowWeight (G.vertexNumber.symm (.inl v)) (finSumFinEquiv (Sum.inl x)) = _
    simp only [rowWeight,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have right : G.rightWeight G.numbering C.rowWeight =
      fun v => gradedProductTable P.rightFields (C.assemble.input.rightMarks v) := by
    funext v y
    change C.rowWeight (G.vertexNumber.symm (.inr v)) (finSumFinEquiv (Sum.inr y)) = _
    simp only [rowWeight,Equiv.symm_apply_apply,Sum.elim_inr]
    rfl
  have tensorRead := G.weightedPinnedGraphValue_eq_numbered G.numbering G.vertexNumber_side
    P.block C.rowWeight C.attachedPorts word C.attachedPorts_typed colour
  rw [left,right] at tensorRead
  rw [C.assemble.tensor_eq_weightedRead]
  change C.assemble.weightedRead P.block _ _ colour = _
  refine tensorRead.symm.trans ?_
  change weightedPinnedGraphValue C.graph (symmetricBlock P.block)
    (fun v => sideSupportedWeight (C.side v) (C.rowWeight v)) C.attachedPorts (finSumFinEquiv ∘ colour) = _
  rw [C.weight_cases]
  change weightedPinnedGraphValue
      (C.oldGraph.attachFamily (fun p : C.CopySite => p.1) (fun p => (C.sitePiece p.1).oneRootGraph))
      (symmetricBlock P.block)
      (Sum.elim C.hostWeight (fun p => (C.sitePiece p.1.1).oneRootPrivateWeight p.2))
      (Sum.inl ∘ H.ports) (finSumFinEquiv ∘ colour) = _
  rw [weightedPinnedGraphValue_attachCopies C.oldGraph C.copyCount (fun v => (C.sitePiece v).oneRootGraph)
    (symmetricBlock P.block) C.hostWeight (fun v => (C.sitePiece v).oneRootPrivateWeight) H.ports
    (finSumFinEquiv ∘ colour)]
  simp_rw [C.effective_weights]
  exact H.occurrenceSum_eq_weightedRead P.block C.effectiveLeft C.effectiveRight colour

end FramedPendantPlacement

/-- The actual attachment resource for the framing theorem is supplied by all typed one-port residue
gadgets. -/
theorem ordered_private_pendant_assembly (L : LeftFramedPendantShift D)
    (T : RightFramedPendantShift D) :
    OrderedPrivatePendantAssembly L T word := by
  intro H _ C
  exact ⟨C.assemble,C.embedLeft,C.embedRight,C.assemble_unmarked,C.assemble_ports,
    C.assemble_portDegree,C.assemble_tensor⟩

open SymPlGH.TwoSorted.ResidueBoundaryGadget in
/-- With the actual rooted shift witnesses, framing and local-period
completion preserve finite type at every ordered boundary charge. -/
theorem FramedProductData.finite_localUnmarkedRays_iff_of_actualPendantShifts
    (L : LeftFramedPendantShift D) (T : RightFramedPendantShift D)
    (period : ℕ) (periodic : ∀ x y, D.presentation.block x y ^ period = 1) :
    (∀ charge : ChargeWord (D.residuePalette.phaseLoosened period) word,
      (unmarkedRaysAt (D.residuePalette.phaseLoosened period) word charge).Finite) ↔
    (unmarkedRays R word).Finite :=
  D.finite_localUnmarkedRays_iff_of_pendantShifts L T (ordered_private_pendant_assembly L T) period periodic

end SymPlGH.TwoSorted
