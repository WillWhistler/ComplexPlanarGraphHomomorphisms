module

public import SymPlGH.Problem.TwoSorted.TwoSortedVariableMacroDegree
public import SymPlGH.Problem.TwoSorted.TwoSortedVariableMacroValue
public import SymPlGH.Problem.TwoSorted.TwoSortedEffectiveProduct
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftFieldedValue

/-!
# Place degree-legal marks on rooted macros

Each rooted macro has a word at its attaching site and words at its
private vertices. The root law depends on the old incidence degree.
The private legality is a property of the fixed template.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The local rooted graph before its root is identified with the host. -/
def VariableRootedBipartiteMacro.oriented {same opposite : ℕ}
    (M : VariableRootedBipartiteMacro same opposite) (side : Bool) :
    PlanarHom.RootedGraph (Fin same ⊕ Fin opposite) (Fin M.1) :=
  if side then M.2.toRightRootedGraph else M.2.toLeftRootedGraph

/-- Marked private rows retain their exact incidence degree. -/
structure MarkedRootedMacro (R : ResiduePalette P) (side : Bool) (same opposite : ℕ) where
  code : VariableRootedBipartiteMacro same opposite
  rootMarks : List (ShoreMark P side)
  sameMarks : Fin same → List (ShoreMark P side)
  oppositeMarks : Fin opposite → List (ShoreMark P (!side))
  plane : (code.oriented side).Planar
  sameLegal : ∀ i, EffectiveProduct.markGrade R side (sameMarks i) % R.shoreOrder side =
    (code.oriented side).degree (.inr (.inl i)) % R.shoreOrder side
  oppositeLegal : ∀ i, EffectiveProduct.markGrade R (!side) (oppositeMarks i) % R.shoreOrder (!side) =
    (code.oriented side).degree (.inr (.inr i)) % R.shoreOrder (!side)

namespace MarkedRootedMacro

variable {side : Bool} {same opposite : ℕ} (M : MarkedRootedMacro R side same opposite)

/-- The code grade at the identified root includes its original degree. -/
def LegalAt (degree : ℕ) : Prop :=
  EffectiveProduct.markGrade R side M.rootMarks % R.shoreOrder side =
    (degree + (M.code.oriented side).degree (.inl PUnit.unit)) % R.shoreOrder side

end MarkedRootedMacro

/-- One fixed marked template selected at each old vertex. -/
structure MarkedMacroAssembly (R : ResiduePalette P) (base : PlaneInput) (same opposite : ℕ) where
  left : Fin base.val.leftVertices → MarkedRootedMacro R false same opposite
  right : Fin base.val.rightVertices → MarkedRootedMacro R true same opposite
  leftLegal : ∀ i, (left i).LegalAt (base.val.leftDegree i)
  rightLegal : ∀ i, (right i).LegalAt (base.val.rightDegree i)

namespace MarkedMacroAssembly

variable {base : PlaneInput} {same opposite : ℕ}
  (C : MarkedMacroAssembly R base same opposite)

/-- The macro code at a left base vertex. -/
abbrev leftCode (i : Fin base.val.leftVertices) := (C.left i).code

/-- The macro code at a right base vertex. -/
abbrev rightCode (i : Fin base.val.rightVertices) := (C.right i).code

/-- The base graph with the macro families attached. -/
abbrev graph := base.attachVariableMacroFamilies C.leftCode C.rightCode
  (fun i => (C.left i).plane) (fun i => (C.right i).plane)

/-- The left marks placed at a vertex of the assembled graph. -/
def placeLeft : VariableMacroWeights.Vertex base.val same opposite → List (Fin P.leftFields.length)
  | .inl (.inl i) => (C.left i).rootMarks
  | .inl (.inr _) => []
  | .inr ⟨.inl i,.inl j⟩ => (C.left i).sameMarks j
  | .inr ⟨.inl _,.inr _⟩ => []
  | .inr ⟨.inr _,.inl _⟩ => []
  | .inr ⟨.inr i,.inr j⟩ => (C.right i).oppositeMarks j

/-- The right marks placed at a vertex of the assembled graph. -/
def placeRight : VariableMacroWeights.Vertex base.val same opposite → List (Fin P.rightFields.length)
  | .inl (.inl _) => []
  | .inl (.inr i) => (C.right i).rootMarks
  | .inr ⟨.inl _,.inl _⟩ => []
  | .inr ⟨.inl i,.inr j⟩ => (C.left i).oppositeMarks j
  | .inr ⟨.inr i,.inl j⟩ => (C.right i).sameMarks j
  | .inr ⟨.inr _,.inr _⟩ => []

/-- The marks of the actual numbered macro query. -/
def input : FieldedInput P where
  graph := C.graph
  leftMarks v := C.placeLeft ((base.val.macroVertexEquiv same opposite).symm (.inl v))
  rightMarks v := C.placeRight ((base.val.macroVertexEquiv same opposite).symm (.inr v))

private def prescribedGrade (v : ShoreVertices C.graph.val) : ℕ :=
  Sum.elim (fun i => ((C.input.leftMarks i).map R.left_grade).sum % R.leftOrder)
    (fun i => ((C.input.rightMarks i).map R.right_grade).sum % R.rightOrder) v

private def incidenceGrade (v : ShoreVertices C.graph.val) : ℕ :=
  boundaryVertexDegree C.graph.val v % R.shoreOrder (shoreSide v)

set_option backward.isDefEq.respectTransparency false in
/-- The input of a marked macro assembly satisfies the residue law. -/
theorem input_legal : R.Law C.input := by
  let g := base.val
  let rename := g.macroVertexEquiv same opposite
  let Δ : VariableMacroWeights.Vertex g same opposite → ℕ := Sum.elim
    (fun v => boundaryVertexDegree g v +
      (g.variableMacroRooted C.leftCode C.rightCode v).degree (.inl PUnit.unit))
    (fun p => (g.variableMacroRooted C.leftCode C.rightCode p.1).degree (.inr p.2))
  have degree (v : VariableMacroWeights.Vertex g same opposite) :
      boundaryVertexDegree C.graph.val (rename v) = Δ v := by
    rcases v with v | ⟨root,site⟩
    · exact g.variableMacro_degree_old C.leftCode C.rightCode (Classical.choose base.property) v
    · exact g.variableMacro_degree_private C.leftCode C.rightCode (Classical.choose base.property) root site
  have leftLaw (v : VariableMacroWeights.Vertex g same opposite)
      (i : Fin C.graph.val.leftVertices) (number : rename v = .inl i)
      (atSite : ((C.placeLeft v).map R.left_grade).sum % R.leftOrder = Δ v % R.leftOrder) :
      C.prescribedGrade (rename v) = C.incidenceGrade (rename v) := by
    have oldSite := (congrArg rename.symm number).symm.trans (rename.symm_apply_apply v)
    calc
      _ = C.prescribedGrade (.inl i) := congrArg C.prescribedGrade number
      _ = ((C.placeLeft v).map R.left_grade).sum % R.leftOrder :=
        congrArg (fun site => ((C.placeLeft site).map R.left_grade).sum % R.leftOrder) oldSite
      _ = Δ v % R.leftOrder := atSite
      _ = _ := by unfold incidenceGrade; rw [degree,number]; rfl
  have rightLaw (v : VariableMacroWeights.Vertex g same opposite)
      (i : Fin C.graph.val.rightVertices) (number : rename v = .inr i)
      (atSite : ((C.placeRight v).map R.right_grade).sum % R.rightOrder = Δ v % R.rightOrder) :
      C.prescribedGrade (rename v) = C.incidenceGrade (rename v) := by
    have oldSite := (congrArg rename.symm number).symm.trans (rename.symm_apply_apply v)
    calc
      _ = C.prescribedGrade (.inr i) := congrArg C.prescribedGrade number
      _ = ((C.placeRight v).map R.right_grade).sum % R.rightOrder :=
        congrArg (fun site => ((C.placeRight site).map R.right_grade).sum % R.rightOrder) oldSite
      _ = Δ v % R.rightOrder := atSite
      _ = _ := by unfold incidenceGrade; rw [degree,number]; rfl
  have legal (v : ShoreVertices C.graph.val) : C.prescribedGrade v = C.incidenceGrade v := by
    obtain ⟨v,rfl⟩ := rename.surjective v
    rcases v with (i | i) | ⟨(i | i),(j | j)⟩
    · exact leftLaw _ _ (g.macroVertexEquiv_oldLeft same opposite i) (C.leftLegal i)
    · exact rightLaw _ _ (g.macroVertexEquiv_oldRight same opposite i) (C.rightLegal i)
    · exact leftLaw _ _ (g.macroVertexEquiv_leftSame same opposite i j) ((C.left i).sameLegal j)
    · exact rightLaw _ _ (g.macroVertexEquiv_leftOpposite same opposite i j) ((C.left i).oppositeLegal j)
    · exact rightLaw _ _ (g.macroVertexEquiv_rightSame same opposite i j) ((C.right i).sameLegal j)
    · exact leftLaw _ _ (g.macroVertexEquiv_rightOpposite same opposite i j) ((C.right i).oppositeLegal j)
  exact ⟨fun i => legal (.inl i),fun i => legal (.inr i)⟩

/-- The residue input of the assembly. -/
def query : ResidueInput R := ⟨C.input,C.input_legal⟩

/-- Weight arrays induced by the six kinds of marked row. -/
def weights : VariableMacroWeights base.val same opposite l r P.field.K where
  leftRoot i := gradedProductTable P.leftFields (C.left i).rootMarks
  rightRoot i := gradedProductTable P.rightFields (C.right i).rootMarks
  leftSame i j := gradedProductTable P.leftFields ((C.left i).sameMarks j)
  leftOpposite i j := gradedProductTable P.rightFields ((C.left i).oppositeMarks j)
  rightSame i j := gradedProductTable P.rightFields ((C.right i).sameMarks j)
  rightOpposite i j := gradedProductTable P.leftFields ((C.right i).oppositeMarks j)

set_option backward.isDefEq.respectTransparency false in
/-- The residue value of the assembled query is the weighted base value of the base input. -/
theorem query_value :
    residueValue R C.query = base.val.weightedBaseValue (Classical.choose base.property) P.block
      (C.weights.effectiveLeft C.leftCode C.rightCode P.block)
      (C.weights.effectiveRight C.leftCode C.rightCode P.block) := by
  have leftRead :
      (fun v => gradedProductTable P.leftFields (C.input.leftMarks v)) = C.weights.outputLeft := by
    funext v x
    unfold VariableMacroWeights.outputLeft
    change gradedProductTable P.leftFields (C.placeLeft ((base.val.macroVertexEquiv same opposite).symm (.inl v))) x =
      C.weights.weight ((base.val.macroVertexEquiv same opposite).symm (.inl v)) (finSumFinEquiv (.inl x))
    let rename := base.val.macroVertexEquiv same opposite
    have typed : VariableMacroWeights.side (rename.symm (.inl v)) = false :=
      (VariableMacroWeights.side_numbered (rename.symm (.inl v))).symm.trans
        (congrArg shoreSide (rename.apply_symm_apply _))
    change gradedProductTable _ (C.placeLeft (rename.symm (.inl v))) x =
      C.weights.weight (rename.symm (.inl v)) (finSumFinEquiv (.inl x))
    rcases place : rename.symm (.inl v) with (i | i) | ⟨(i | i),(j | j)⟩
    all_goals
      rw [place] at typed
      simp [VariableMacroWeights.side,VariableMacroWeights.privateSide,shoreSide] at typed
    all_goals
      simp [placeLeft,weights,VariableMacroWeights.weight,VariableMacroWeights.rootWeight,
        VariableMacroWeights.privateWeight,mergeShoreWeights]
  have rightRead :
      (fun v => gradedProductTable P.rightFields (C.input.rightMarks v)) = C.weights.outputRight := by
    funext v y
    unfold VariableMacroWeights.outputRight
    change gradedProductTable P.rightFields (C.placeRight ((base.val.macroVertexEquiv same opposite).symm (.inr v))) y =
      C.weights.weight ((base.val.macroVertexEquiv same opposite).symm (.inr v)) (finSumFinEquiv (.inr y))
    let rename := base.val.macroVertexEquiv same opposite
    have typed : VariableMacroWeights.side (rename.symm (.inr v)) = true :=
      (VariableMacroWeights.side_numbered (rename.symm (.inr v))).symm.trans
        (congrArg shoreSide (rename.apply_symm_apply _))
    change gradedProductTable _ (C.placeRight (rename.symm (.inr v))) y =
      C.weights.weight (rename.symm (.inr v)) (finSumFinEquiv (.inr y))
    rcases place : rename.symm (.inr v) with (i | i) | ⟨(i | i),(j | j)⟩
    all_goals
      rw [place] at typed
      simp [VariableMacroWeights.side,VariableMacroWeights.privateSide,shoreSide] at typed
    all_goals
      simp [placeRight,weights,VariableMacroWeights.weight,VariableMacroWeights.rootWeight,
        VariableMacroWeights.privateWeight,mergeShoreWeights]
  change fieldedValue P C.input = _
  rw [fieldedValue_eq_weightedBaseValue]
  simp only [← gradedProductTable_apply]
  rw [leftRead,rightRead]
  exact C.weights.closed_value C.leftCode C.rightCode P.block (Classical.choose base.property)

end MarkedMacroAssembly

end SymPlGH.TwoSorted
