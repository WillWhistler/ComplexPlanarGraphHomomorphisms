module

public import SymPlGH.Problem.TwoSorted.TwoSortedUnaryMacro
public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent

/-!
# A unary attachment retains the word at its root

The closed query attaches an ordered unary by its single root.
Its root word multiplies the private contraction and contributes
to the compensated grade of the attachment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree nativeColourTag_finSumFinEquiv)
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {side : Bool} (G : ResidueBoundaryGadget R (fun _ : Fin 1 => side))

/-- The literal word at the exposed root. -/
def unaryRootWord : List (ShoreMark P side) := by
  cases side
  · exact Sum.elim G.input.leftMarks (fun _ => []) (G.ports 0)
  · exact Sum.elim (fun _ => []) G.input.rightMarks (G.ports 0)

/-- If the terminal of a unary left-shore gadget is the left vertex `v`, its root word is the mark
    word of `v`. -/
theorem unaryRootWord_left
    (G : ResidueBoundaryGadget R (fun _ : Fin 1 => false))
    (v : Fin G.input.graph.val.leftVertices) (root : G.ports 0 = .inl v) :
    G.unaryRootWord = G.input.leftMarks v := by
  simp only [unaryRootWord,root]
  rfl

/-- If the terminal of a unary right-shore gadget is the right vertex `v`, its root word is the
    mark word of `v`. -/
theorem unaryRootWord_right
    (G : ResidueBoundaryGadget R (fun _ : Fin 1 => true))
    (v : Fin G.input.graph.val.rightVertices) (root : G.ports 0 = .inr v) :
    G.unaryRootWord = G.input.rightMarks v := by
  simp only [unaryRootWord,root]
  rfl

/-- Only the indicated root row is replaced. The private placement
and the actual ordered drawing are unchanged. -/
def replaceUnaryRootRows
    (left : List (Fin P.leftFields.length)) (right : List (Fin P.rightFields.length)) :
    ResidueBoundaryGadget R (fun _ : Fin 1 => side) where
  input := {
    graph := G.input.graph
    leftMarks := fun v => if .inl v = G.ports 0 then left else G.input.leftMarks v
    rightMarks := fun v => if .inr v = G.ports 0 then right else G.input.rightMarks v }
  ports := G.ports
  typed := G.typed
  ordered := G.ordered
  legal := by
    constructor
    · intro v off
      have outside : Sum.inl v ≠ G.ports 0 := fun equal => off ⟨0,equal.symm⟩
      change ((if Sum.inl v = G.ports 0 then left else G.input.leftMarks v).map R.left_grade).sum % R.leftOrder =
        G.input.graph.val.leftDegree v % R.leftOrder
      rw [ite_eq_right outside]
      exact G.legal.1 v off
    · intro v off
      have outside : Sum.inr v ≠ G.ports 0 := fun equal => off ⟨0,equal.symm⟩
      change ((if Sum.inr v = G.ports 0 then right else G.input.rightMarks v).map R.right_grade).sum % R.rightOrder =
        G.input.graph.val.rightDegree v % R.rightOrder
      rw [ite_eq_right outside]
      exact G.legal.2 v off

/-- Its charge is the incident degree minus the grade of its
actual root word, in the order of that shore. -/
def unaryCurrent : ZMod (R.shoreOrder side) :=
  (boundaryVertexDegree G.input.graph.val (G.ports 0) : ZMod (R.shoreOrder side)) -
    EffectiveProduct.markGrade R side G.unaryRootWord

/-- The unary current of a left unary gadget is the first component of the current at its port. -/
theorem unaryCurrent_left
    (G : ResidueBoundaryGadget R (fun _ : Fin 1 => false)) :
    G.unaryCurrent = (G.portCurrent 0).1 := by
  rcases root : G.ports 0 with v | v
  · unfold unaryCurrent portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
    rw [G.unaryRootWord_left v root,root]
    rfl
  · have typed := G.typed 0
    rw [root] at typed
    cases typed

/-- The unary current of a right unary gadget is the second component of the current at its port. -/
theorem unaryCurrent_right
    (G : ResidueBoundaryGadget R (fun _ : Fin 1 => true)) :
    G.unaryCurrent = (G.portCurrent 0).2 := by
  rcases root : G.ports 0 with v | v
  · have typed := G.typed 0
    rw [root] at typed
    cases typed
  · unfold unaryCurrent portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
    rw [G.unaryRootWord_right v root,root]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rootWeight_eq (x : Colour l r side) :
    sideSupportedWeight (shoreSide (G.ports 0)) (G.oneRootWeight (G.ports 0)) (finSumFinEquiv x.val) =
      shoreWordValue P side G.unaryRootWord x := by
  have typed := x.property.trans (G.typed 0).symm
  unfold sideSupportedWeight
  rw [nativeColourTag_finSumFinEquiv,ite_eq_left (congrArg boolShoreTag typed)]
  cases side
  · rcases root : G.ports 0 with i | i
    · rcases x with ⟨x,fits⟩
      rcases x with a | b
      · rw [G.unaryRootWord_left i root,shoreWordValue_left,oneRootWeight,mergeShoreWeights_left]
      · cases fits
    · have impossible := G.typed 0
      rw [root] at impossible
      cases impossible
  · rcases root : G.ports 0 with i | i
    · have impossible := G.typed 0
      rw [root] at impossible
      cases impossible
    · rcases x with ⟨x,fits⟩
      rcases x with a | b
      · cases fits
      · rw [G.unaryRootWord_right i root,shoreWordValue_right,oneRootWeight,mergeShoreWeights_right]

set_option backward.isDefEq.respectTransparency false in
private theorem replaceRoot_privateWeight
    (left : List (Fin P.leftFields.length)) (right : List (Fin P.rightFields.length))
    (v : G.OneRootPrivate) :
    (G.replaceUnaryRootRows left right).oneRootPrivateWeight v = G.oneRootPrivateWeight v := by
  rcases v with ⟨v,away⟩
  funext x
  obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective x
  let H := G.replaceUnaryRootRows left right
  rcases v with i | i <;> rcases c with a | b
  · have fixed : H.input.leftMarks i = G.input.leftMarks i := ite_eq_right away
    have readH : H.oneRootWeight (.inl i) (finSumFinEquiv (.inl a)) =
        gradedProductTable P.leftFields (H.input.leftMarks i) a := mergeShoreWeights_left _ _ _ _
    have readG : G.oneRootWeight (.inl i) (finSumFinEquiv (.inl a)) =
        gradedProductTable P.leftFields (G.input.leftMarks i) a := mergeShoreWeights_left _ _ _ _
    exact congrArg (fun z : P.field.K => if
      TwinPhaseCompletionData.nativeColourTag (finSumFinEquiv (.inl a : Fin l ⊕ Fin r)) = boolShoreTag false
      then z else 0) (readH.trans ((congrArg (fun marks => gradedProductTable P.leftFields marks a) fixed).trans readG.symm))
  · change sideSupportedWeight false (H.oneRootWeight (.inl i)) (finSumFinEquiv (.inr b)) =
      sideSupportedWeight false (G.oneRootWeight (.inl i)) (finSumFinEquiv (.inr b))
    simp [sideSupportedWeight,boolShoreTag]
  · change sideSupportedWeight true (H.oneRootWeight (.inr i)) (finSumFinEquiv (.inl a)) =
      sideSupportedWeight true (G.oneRootWeight (.inr i)) (finSumFinEquiv (.inl a))
    simp [sideSupportedWeight,boolShoreTag]
  · have fixed : H.input.rightMarks i = G.input.rightMarks i := ite_eq_right away
    have readH : H.oneRootWeight (.inr i) (finSumFinEquiv (.inr b)) =
        gradedProductTable P.rightFields (H.input.rightMarks i) b := mergeShoreWeights_right _ _ _ _
    have readG : G.oneRootWeight (.inr i) (finSumFinEquiv (.inr b)) =
        gradedProductTable P.rightFields (G.input.rightMarks i) b := mergeShoreWeights_right _ _ _ _
    exact congrArg (fun z : P.field.K => if
      TwinPhaseCompletionData.nativeColourTag (finSumFinEquiv (.inr b : Fin l ⊕ Fin r)) = boolShoreTag true
      then z else 0) (readH.trans ((congrArg (fun marks => gradedProductTable P.rightFields marks b) fixed).trans readG.symm))

set_option backward.isDefEq.respectTransparency false in
/-- Separate the actual root word from the pinned private sum. -/
theorem unary_tensor_eq_rootWord_mul (x : Colour l r side) :
    G.tensor (fun _ => x.val) = shoreWordValue P side G.unaryRootWord x *
      rootedWeightedValue G.oneRootGraph (symmetricBlock P.block) G.oneRootPrivateWeight
        (finSumFinEquiv x.val) := by
  let original (v : ShoreVertices G.input.graph.val) := sideSupportedWeight (shoreSide v) (G.oneRootWeight v)
  let root := original (G.ports 0)
  have mapped : original ∘ G.oneRootIncidence.vertex.symm =
      Sum.elim (fun _ => root) G.oneRootPrivateWeight := by
    funext v
    cases v <;> rfl
  have ports : G.oneRootIncidence.vertex ∘ G.ports = fun _ : Fin 1 => .inl PUnit.unit := by
    funext i
    have same : i = 0 := Subsingleton.elim _ _
    subst i
    exact rootEquiv_root (G.ports 0)
  have read := weightedPinnedGraphValue_reindex G.oneRootIncidence (symmetricBlock P.block)
    original G.ports (fun _ => finSumFinEquiv x.val)
  rw [mapped,ports,weightedPinnedGraphValue_atRoot] at read
  exact (G.occurrenceSum_eq_tensor (fun _ => x.val)).symm.trans
    (read.trans (congrArg (· * _) (G.rootWeight_eq x)))

/-- Place a marked word on the existing rooted geometry. -/
def withUnaryRootWord (marks : List (ShoreMark P side)) :
    ResidueBoundaryGadget R (fun _ : Fin 1 => side) := by
  cases side
  · exact G.replaceUnaryRootRows marks []
  · exact G.replaceUnaryRootRows [] marks

/-- Setting the root word gives that root word. -/
theorem withUnaryRootWord_rootWord (marks : List (ShoreMark P side)) :
    (G.withUnaryRootWord marks).unaryRootWord = marks := by
  cases side
  · rcases root : G.ports 0 with i | i
    · exact (unaryRootWord_left (G.withUnaryRootWord marks) i root).trans (ite_eq_left root.symm)
    · have typed := G.typed 0
      rw [root] at typed
      cases typed
  · rcases root : G.ports 0 with i | i
    · have typed := G.typed 0
      rw [root] at typed
      cases typed
    · exact (unaryRootWord_right (G.withUnaryRootWord marks) i root).trans (ite_eq_left root.symm)

/-- Replacing the root word of a unary gadget by `marks` makes its unary current the terminal's
    boundary degree minus the mark grade of `marks`. -/
theorem withUnaryRootWord_current (marks : List (ShoreMark P side)) :
    (G.withUnaryRootWord marks).unaryCurrent =
      (boundaryVertexDegree G.input.graph.val (G.ports 0) : ZMod (R.shoreOrder side)) -
        EffectiveProduct.markGrade R side marks := by
  unfold unaryCurrent
  rw [G.withUnaryRootWord_rootWord]
  cases side <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a gadget with unmarked terminals, setting the root word to `marks` multiplies the tensor at
    a constant colour `x` by the shore word value of `marks` at `x`. -/
theorem withUnaryRootWord_tensor (bare : G.UnmarkedTerminals) (marks : List (ShoreMark P side))
    (x : Colour l r side) :
    (G.withUnaryRootWord marks).tensor (fun _ => x.val) =
      shoreWordValue P side marks x * G.tensor (fun _ => x.val) := by
  have fact := (G.withUnaryRootWord marks).unary_tensor_eq_rootWord_mul x
  rw [G.withUnaryRootWord_rootWord] at fact
  have base := G.oneRootedWeightedValue_eq_tensor bare x.val x.property
  have read :
      rootedWeightedValue (G.withUnaryRootWord marks).oneRootGraph (symmetricBlock P.block)
        (G.withUnaryRootWord marks).oneRootPrivateWeight (finSumFinEquiv x.val) =
        rootedWeightedValue G.oneRootGraph (symmetricBlock P.block) G.oneRootPrivateWeight
          (finSumFinEquiv x.val) := by
    cases side
    · exact congrArg (fun weights => rootedWeightedValue G.oneRootGraph (symmetricBlock P.block) weights
        (finSumFinEquiv x.val)) (funext (G.replaceRoot_privateWeight marks []))
    · exact congrArg (fun weights => rootedWeightedValue G.oneRootGraph (symmetricBlock P.block) weights
        (finSumFinEquiv x.val)) (funext (G.replaceRoot_privateWeight [] marks))
  exact fact.trans (congrArg (_ * ·) (read.trans base))

end SymPlGH.TwoSorted.ResidueBoundaryGadget
