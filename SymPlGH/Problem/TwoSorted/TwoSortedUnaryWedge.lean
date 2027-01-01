module

public import SymPlGH.Problem.TwoSorted.TwoSortedRootedBoundaryRead
public import SymPlGH.Problem.Rooted.RootedFamilyDegree

/-!
# Root identification for actual unmarked unary gadgets

Attaching a finite family at a shared root multiplies its unary reads
and adds its root degrees. The private residue laws and the ordered
boundary are preserved. The empty family has one isolated root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree nativeColourTag_finSumFinEquiv)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- An actual ordered one-port gadget with no root marks. -/
structure UnmarkedUnary (R : ResiduePalette P) (side : Bool) where
  gadget : ResidueBoundaryGadget R (fun _ : Fin 1 => side)
  unmarked : gadget.UnmarkedTerminals

namespace UnmarkedUnary

/-- The degree of a unary gadget at its root. -/
def degree (U : UnmarkedUnary R side) : ℕ :=
  boundaryVertexDegree U.gadget.input.graph.val (U.gadget.ports 0)

/-- Use only colours of the root shore. -/
abbrev Colour (l r : ℕ) (side : Bool) := {x : Fin l ⊕ Fin r // shoreSide x = side}

/-- The value of a unary gadget at a root colour. -/
def value (U : UnmarkedUnary R side) (x : Colour l r side) : P.field.K :=
  U.gadget.tensor (fun _ => x.val)

def TwoSortedUnaryWedge.singletonPorts : Fin 1 ↪ PUnit.{1} :=
  ⟨fun _ => PUnit.unit,fun _ _ _ => Subsingleton.elim _ _⟩
open TwoSortedUnaryWedge

private def singletonDrawing : OrderedPortDrawing isolatedVertex singletonPorts where
  drawing := {
    point := fun _ => (0,0)
    point_injective := fun _ _ _ => Subsingleton.elim _ _
    curve := Empty.elim
    curve_zero := fun e => e.elim
    curve_one := fun e => e.elim
    interior_injective := fun e => e.elim
    interior_avoids := fun e => e.elim }
  nonnegative := fun _ => le_rfl
  curves := fun e => e.elim
  axis := fun _ => rfl
  order := fun i j lt => (lt.ne (Subsingleton.elim i j)).elim

variable {Sites : Type} (U : Sites → UnmarkedUnary R side)

abbrev TwoSortedUnaryWedge.Private (i : Sites) := (U i).gadget.OneRootPrivate
abbrev TwoSortedUnaryWedge.Vertex := PUnit.{1} ⊕ Sigma (Private U)
abbrev TwoSortedUnaryWedge.Edge := Empty ⊕ Σ i : Sites, Fin (U i).gadget.input.graph.val.edges.length

def graph : MultiGraph (Vertex U) (Edge U) :=
  isolatedVertex.attachFamily (fun _ => PUnit.unit) (fun i => (U i).gadget.oneRootGraph)

def TwoSortedUnaryWedge.vertexSide : Vertex U → Bool :=
  Sum.elim (fun _ => side) (fun v => shoreSide v.2.val)

theorem side_attach (i : Sites) (v : PUnit.{1} ⊕ Private U i) :
    vertexSide U (attachFamilyVertex (fun _ => PUnit.unit) i v) =
      shoreSide ((U i).gadget.oneRootIncidence.vertex.symm v) := by
  rcases v with u | v
  · cases u
    exact ((U i).gadget.typed 0).symm
  · rfl

def occGraph : ShoreOccurrenceGraph (Vertex U) (Edge U) where
  graph := graph U
  side := vertexSide U
  sourceLeft := by
    rintro (e | ⟨i,e⟩)
    · exact e.elim
    · change vertexSide U (attachFamilyVertex (fun _ => PUnit.unit) i
        ((U i).gadget.oneRootGraph.src e)) = false
      rw [side_attach]
      exact congrArg shoreSide (((U i).gadget.oneRootIncidence.symm.src_eq e).symm)
  targetRight := by
    rintro (e | ⟨i,e⟩)
    · exact e.elim
    · change vertexSide U (attachFamilyVertex (fun _ => PUnit.unit) i
        ((U i).gadget.oneRootGraph.dst e)) = true
      rw [side_attach]
      exact congrArg shoreSide (((U i).gadget.oneRootIncidence.symm.dst_eq e).symm)

def ports : Fin 1 ↪ Vertex U :=
  OrderedPortDrawing.renamedPorts singletonPorts Sum.inl Sum.inl_injective

variable [Fintype Sites]

theorem TwoSortedUnaryWedge.exists_drawing : Nonempty (OrderedPortDrawing (graph U) (ports U)) :=
  singletonDrawing.nonempty_attachFamily (fun _ => PUnit.unit) (fun i => (U i).gadget.oneRootGraph)
    (fun i => (U i).gadget.oneRootGraph_ordered)

def TwoSortedUnaryWedge.leftRows : Vertex U → List (Fin P.leftFields.length) :=
  Sum.elim (fun _ => []) fun v => Sum.elim (U v.1).gadget.input.leftMarks (fun _ => []) v.2.val

def TwoSortedUnaryWedge.rightRows : Vertex U → List (Fin P.rightFields.length) :=
  Sum.elim (fun _ => []) fun v => Sum.elim (fun _ => []) (U v.1).gadget.input.rightMarks v.2.val

private theorem privateDegree (i : Sites) (v : Private U i) :
    (graph U).degree (.inr ⟨i,v⟩) =
      boundaryVertexDegree (U i).gadget.input.graph.val v.val :=
  (attachFamily_degree_new isolatedVertex (fun _ => PUnit.unit)
    (fun i => (U i).gadget.oneRootGraph) i v).trans ((U i).gadget.oneRootGraph_degree (.inr v))

theorem leftLegal (v : Vertex U) (left : vertexSide U v = false)
    (off : v ∉ Set.range (ports U)) :
    ((leftRows U v).map R.left_grade).sum % R.leftOrder = (graph U).degree v % R.leftOrder := by
  rcases v with u | ⟨i,v⟩
  · exact (off ⟨0,congrArg Sum.inl (Subsingleton.elim PUnit.unit u)⟩).elim
  · rw [privateDegree]
    have prior := (U i).gadget.oneRootPrivate_offBoundary v
    rcases read : v.val with a | b
    · rw [read] at prior
      unfold leftRows
      rw [Sum.elim_inr,read]
      exact (U i).gadget.legal.1 a prior
    · change shoreSide v.val = false at left
      rw [read] at left
      cases left

theorem rightLegal (v : Vertex U) (right : vertexSide U v = true)
    (off : v ∉ Set.range (ports U)) :
    ((rightRows U v).map R.right_grade).sum % R.rightOrder = (graph U).degree v % R.rightOrder := by
  rcases v with u | ⟨i,v⟩
  · exact (off ⟨0,congrArg Sum.inl (Subsingleton.elim PUnit.unit u)⟩).elim
  · rw [privateDegree]
    have prior := (U i).gadget.oneRootPrivate_offBoundary v
    rcases read : v.val with a | b
    · change shoreSide v.val = true at right
      rw [read] at right
      cases right
    · rw [read] at prior
      unfold rightRows
      rw [Sum.elim_inr,read]
      exact (U i).gadget.legal.2 b prior

set_option backward.isDefEq.respectTransparency false in
def TwoSortedUnaryWedge.numbered : ResidueBoundaryGadget R (fun _ : Fin 1 => side) := by
  let G := occGraph U
  let drawing := Classical.choice (exists_drawing U)
  let input : FieldedInput P := {
    graph := G.planeInput drawing.drawing
    leftMarks := fun v => leftRows U (G.vertexNumber.symm (.inl v))
    rightMarks := fun v => rightRows U (G.vertexNumber.symm (.inr v)) }
  refine ⟨input,G.portNumber (ports U),fun _ => G.vertexNumber_side _,G.planeInput_ordered drawing,?_⟩
  have offNumbered (v : Vertex U) (off : G.vertexNumber v ∉ Set.range (G.portNumber (ports U))) :
      v ∉ Set.range (ports U) := by
    rintro ⟨i,read⟩
    exact off ⟨i,congrArg G.vertexNumber read⟩
  constructor
  · intro v off
    let a := G.vertexNumber.symm (Sum.inl v)
    have place : G.vertexNumber a = .inl v := G.vertexNumber.apply_symm_apply _
    have readSide := G.vertexNumber_side a
    have readDegree := G.vertexDegree_numbered a
    rw [place] at readSide readDegree
    have offRoot := offNumbered a (place ▸ off)
    change ((leftRows U a).map R.left_grade).sum % R.leftOrder = input.graph.val.leftDegree v % R.leftOrder
    change input.graph.val.leftDegree v = (graph U).degree a at readDegree
    rw [readDegree]
    exact leftLegal U a readSide.symm offRoot
  · intro v off
    let a := G.vertexNumber.symm (Sum.inr v)
    have place : G.vertexNumber a = .inr v := G.vertexNumber.apply_symm_apply _
    have readSide := G.vertexNumber_side a
    have readDegree := G.vertexDegree_numbered a
    rw [place] at readSide readDegree
    have offRoot := offNumbered a (place ▸ off)
    change ((rightRows U a).map R.right_grade).sum % R.rightOrder = input.graph.val.rightDegree v % R.rightOrder
    change input.graph.val.rightDegree v = (graph U).degree a at readDegree
    rw [readDegree]
    exact rightLegal U a readSide.symm offRoot

theorem numbered_unmarked : (numbered U).UnmarkedTerminals := by
  let G := occGraph U
  constructor
  · rintro v ⟨i,read⟩
    change G.vertexNumber (ports U i) = Sum.inl v at read
    change leftRows U (G.vertexNumber.symm (.inl v)) = []
    have rooted := (congrArg G.vertexNumber.symm read).symm.trans (G.vertexNumber.symm_apply_apply _)
    exact congrArg (leftRows U) rooted
  · rintro v ⟨i,read⟩
    change G.vertexNumber (ports U i) = Sum.inr v at read
    change rightRows U (G.vertexNumber.symm (.inr v)) = []
    have rooted := (congrArg G.vertexNumber.symm read).symm.trans (G.vertexNumber.symm_apply_apply _)
    exact congrArg (rightRows U) rooted

/-- Identify the unmarked exposed roots of an actual finite family. -/
def wedge : UnmarkedUnary R side := ⟨numbered U,numbered_unmarked U⟩

/-- The degree of a wedge of unary gadgets is the sum of their degrees. -/
theorem degree_wedge : (wedge U).degree = ∑ i, (U i).degree := by
  change boundaryVertexDegree (occGraph U).code ((occGraph U).vertexNumber (.inl PUnit.unit)) = _
  rw [(occGraph U).vertexDegree_numbered]
  change (graph U).degree (.inl PUnit.unit) = _
  have oldDegree : isolatedVertex.degree PUnit.unit = 0 := by simp [MultiGraph.degree]
  have added := attachFamily_degree_old isolatedVertex (fun _ => PUnit.unit)
    (fun i => (U i).gadget.oneRootGraph) PUnit.unit
  rw [show (graph U).degree (.inl PUnit.unit) = _ from added,oldDegree,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [ite_eq_left rfl]
  exact (U i).gadget.oneRootGraph_degree (.inl PUnit.unit)

private def rowWeight (v : Vertex U) (x : Fin (l+r)) : P.field.K :=
  Sum.elim (gradedProductTable P.leftFields (leftRows U v))
    (gradedProductTable P.rightFields (rightRows U v)) (finSumFinEquiv.symm x)

@[simp] theorem native_tag_left (x : Fin l) :
    TwinPhaseCompletionData.nativeColourTag (Fin.castAdd r x) = 0 :=
  nativeColourTag_finSumFinEquiv (.inl x)

@[simp] theorem native_tag_right (y : Fin r) :
    TwinPhaseCompletionData.nativeColourTag (Fin.natAdd l y) = 1 :=
  nativeColourTag_finSumFinEquiv (.inr y)

omit [Fintype Sites] in
private theorem weight_cases :
    (fun v => sideSupportedWeight (vertexSide U v) (rowWeight U v)) =
      Sum.elim (fun _ => sideSupportedWeight side (fun _ => 1))
        (fun p : Sigma (Private U) => (U p.1).gadget.oneRootPrivateWeight p.2) := by
  funext v x
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  rcases v with u | ⟨i,w⟩
  · change sideSupportedWeight side (rowWeight U (.inl u)) (finSumFinEquiv z) = _
    have rootWeight : rowWeight U (.inl u) = fun _ => 1 := by
      funext x
      unfold rowWeight
      cases finSumFinEquiv.symm x <;> rfl
    rw [rootWeight]
    rfl
  · rcases read : w.val with a | b <;> rcases z with x | y
    all_goals simp [rowWeight,vertexSide,leftRows,rightRows,sideSupportedWeight,shoreSide,boolShoreTag,
      ResidueBoundaryGadget.oneRootPrivateWeight,ResidueBoundaryGadget.oneRootWeight,mergeShoreWeights,read]

set_option backward.isDefEq.respectTransparency false in
/-- The unary value of the actual wedge is the pointwise product. -/
theorem value_wedge (x : Colour l r side) : (wedge U).value x = ∏ i, (U i).value x := by
  let G := occGraph U
  have left : G.leftWeight G.numbering (rowWeight U) =
      fun v => gradedProductTable P.leftFields ((numbered U).input.leftMarks v) := by
    funext v x
    change rowWeight U (G.vertexNumber.symm (.inl v)) (finSumFinEquiv (Sum.inl x)) = _
    simp only [rowWeight,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have right : G.rightWeight G.numbering (rowWeight U) =
      fun v => gradedProductTable P.rightFields ((numbered U).input.rightMarks v) := by
    funext v y
    change rowWeight U (G.vertexNumber.symm (.inr v)) (finSumFinEquiv (Sum.inr y)) = _
    simp only [rowWeight,Equiv.symm_apply_apply,Sum.elim_inr]
    rfl
  have read := G.weightedPinnedGraphValue_eq_numbered G.numbering G.vertexNumber_side
    P.block (rowWeight U) (ports U) (fun _ => side) (fun _ => rfl) (fun _ => x.val)
  rw [left,right] at read
  change (numbered U).tensor (fun _ => x.val) = _
  rw [(numbered U).tensor_eq_weightedRead]
  refine read.symm.trans ?_
  change weightedPinnedGraphValue (graph U) (symmetricBlock P.block)
    (fun v => sideSupportedWeight (vertexSide U v) (rowWeight U v))
    (ports U) (fun _ => finSumFinEquiv x.val) = _
  rw [weight_cases]
  change weightedPinnedGraphValue
    (isolatedVertex.attachFamily (fun _ => PUnit.unit) (fun i => (U i).gadget.oneRootGraph))
    (symmetricBlock P.block) (Sum.elim (fun _ => sideSupportedWeight side (fun _ => 1))
      (fun p => (U p.1).gadget.oneRootPrivateWeight p.2))
    (Sum.inl ∘ singletonPorts) (fun _ => finSumFinEquiv x.val) = _
  rw [weightedPinnedGraphValue_attachFamily isolatedVertex (fun _ : Sites => PUnit.unit)
    (fun i => (U i).gadget.oneRootGraph) (symmetricBlock P.block)
    (fun _ => sideSupportedWeight side (fun _ => 1))
    (fun i => (U i).gadget.oneRootPrivateWeight) singletonPorts (fun _ => finSumFinEquiv x.val)]
  let q := finSumFinEquiv x.val
  have rootOne : sideSupportedWeight side (fun _ => (1 : P.field.K)) q = 1 := by
    unfold sideSupportedWeight
    rw [nativeColourTag_finSumFinEquiv,x.property,ite_eq_left rfl]
  let pending (z : Fin (l+r)) := sideSupportedWeight side (fun _ => (1 : P.field.K)) z *
    ∏ i, rootedWeightedValue (U i).gadget.oneRootGraph (symmetricBlock P.block)
      (U i).gadget.oneRootPrivateWeight z
  calc
    _ = ∑ z : Fin (l+r), if z = q then pending z else 0 := by
      let _ : DecidableEq PUnit.{1} := fun a b => Classical.propDecidable (a = b)
      apply Fintype.sum_equiv (Equiv.funUnique PUnit.{1} (Fin (l+r)))
      intro a
      simp only [Fintype.prod_unique,Fintype.prod_empty,mul_one]
      change ((@ite P.field.K (a PUnit.unit = q) (Classical.propDecidable _) 1 0) *
        sideSupportedWeight side (fun _ => 1) (a PUnit.unit)) *
        (∏ i, rootedWeightedValue (U i).gadget.oneRootGraph (symmetricBlock P.block)
          (U i).gadget.oneRootPrivateWeight (a PUnit.unit)) =
          if a PUnit.unit = q then pending (a PUnit.unit) else 0
      by_cases hit : a PUnit.unit = q <;> simp [hit,pending]
    _ = pending q := by simp [Finset.sum_ite_eq']
    _ = _ := by
      simp only [pending,rootOne,one_mul]
      apply Finset.prod_congr rfl
      intro i _
      exact (U i).gadget.oneRootedWeightedValue_eq_tensor (U i).unmarked x.val x.property

end UnmarkedUnary

end SymPlGH.TwoSorted
