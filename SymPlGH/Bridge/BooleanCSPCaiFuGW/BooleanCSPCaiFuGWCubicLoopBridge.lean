module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicBridgeTransfer

/-!
# The cubic loop bridge

A single loop at EQ₃ leaves a left unary. A generator and a
second EQ₃ turn it into the diagonal factor in Gadget 7.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open SymPlGH.Statement SymPlGH.Diagram.HalfEdge SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval
open KowalczykQuartic (RightBoundary Transfer)
open scoped Matrix

variable {K : Type} [Field K] (a b : K)

abbrev BooleanCSPCaiFuGWCubicLoopBridge.palette := guoWilliamsF2Palette a b
open BooleanCSPCaiFuGWCubicLoopBridge

/-- The unary boundary obtained from a cap. -/
def capUnary (cap : RightBoundary a b) : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => true) :=
  PaletteFormalBoundary.attachOppositeBinaryCapLast 1 true (guoWilliamsF2EqThree a b)
    cap

/-- The unary obtained by capping a right boundary takes at `x` the boundary value at `(x, x)`. -/
theorem capUnary_value (cap : RightBoundary a b) (x : Fin 2) :
    (capUnary a b cap).sourceValue ![x] = cap.sourceValue ![x,x] := by
  rw [capUnary, PaletteFormalBoundary.sourceValue_attachOppositeBinaryCapLast,
    guoWilliamsF2EqThree_sourceValue]
  let term (mid : Fin 2 → Fin 2) :=
    (caiFuCopySignature (F := K) 3).table (rectangularOperatorAssignment 1 2 mid ![x]) *
      cap.sourceValue (rectangularOperatorAssignment 2 0 Fin.elim0 mid)
  change (∑ mid : Fin 2 → Fin 2, term mid) = _
  have reorder : (∑ mid : Fin 2 → Fin 2, term mid) = ∑ uv : Fin 2 × Fin 2, term ![uv.1,uv.2] := by
    apply Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
    intro mid
    change term mid = term (![mid 0, mid 1])
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [reorder, Fintype.sum_prod_type]
  fin_cases x <;> simp [term, Fin.sum_univ_two, rectangularOperatorAssignment,
    caiFuCopySignature, funext_iff, Fin.forall_fin_succ, Fin.append, Fin.addCases, Fin.revPerm, Fin.rev] <;>
    congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The capped unary has as many closed circles as its cap. -/
theorem capUnary_circles (cap : RightBoundary a b) :
    (capUnary a b cap).gadget.shape.circles = cap.gadget.shape.circles := by
  rw [capUnary, PaletteFormalBoundary.attachOppositeBinaryCapLast_circles,
    eqThree_circles, Nat.zero_add]

/-- The capped unary uses only allowed labels. -/
theorem capUnary_usesLabels (cap : RightBoundary a b) {allowed : Bool × ℕ → Prop}
    (copy : allowed (false, 3)) (used : cap.UsesLabels allowed) :
    (capUnary a b cap).UsesLabels allowed :=
  PaletteFormalBoundary.usesLabels_attachOppositeBinaryCapLast true (eqThree_usesLabels a b copy) used

def generatorUnaryPair
    (cap : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => true)) :=
  (guoWilliamsF2GeneratorBoundary a b).juxtapose cap

/-- The right unary boundary obtained from a unary cap. -/
def rightUnary (cap : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => false) :=
  ((generatorUnaryPair a b cap).closeAdjacentCanonical (1 : Fin 3) 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).relabelColour (by
      funext i
      fin_cases i
      rfl)

/-- The right unary built from a cap at `x` has value `∑ t, guoWilliamsGenerator a b x t * cap
    ![t]`. -/
theorem rightUnary_value (cap : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => true)) (x : Fin 2) :
    (rightUnary a b cap).sourceValue ![x] =
      ∑ t : Fin 2, guoWilliamsGenerator a b x t * cap.sourceValue ![t] := by
  rw [rightUnary, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro t _
  have assignment : extendBoundaryAssignment (1 : Fin 3) 2
      (![x] ∘ removeTwoEquivOfDistinct 1 2 (by decide)) t = ![x,t,t] := by
    funext i
    fin_cases i <;> rfl
  rw [assignment, generatorUnaryPair, PaletteFormalBoundary.sourceValue_juxtapose]
  change (guoWilliamsF2GeneratorBoundary a b).sourceValue (![x,t,t] ∘ Fin.castAdd 1) *
    cap.sourceValue (![x,t,t] ∘ Fin.natAdd 2) = _
  have left : (![x,t,t] ∘ Fin.castAdd 1 : Fin 2 → Fin 2) = ![x,t] := by
    funext i
    fin_cases i <;> rfl
  have right : (![x,t,t] ∘ Fin.natAdd 2 : Fin 1 → Fin 2) = ![t] := by
    funext i
    fin_cases i
    rfl
  rw [left, right, generator_value]

/-- The right unary built from a cap has as many closed circles as the cap. -/
theorem rightUnary_circles (cap : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => true)) :
    (rightUnary a b cap).gadget.shape.circles = cap.gadget.shape.circles := by
  have ended : (generatorUnaryPair a b cap).gadget.shape.BoundaryVertexEnded :=
    PaletteFormalBoundary.juxtapose_boundaryVertexEnded _ _
      (guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded cap.uniform_boundaryVertexEnded
  unfold rightUnary
  rw [PaletteFormalBoundary.relabelColour_circles,
    PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded _ _ _ _ _ _ _ _ _ _ ended,
    generatorUnaryPair, PaletteFormalBoundary.juxtapose_circles, generator_circles, Nat.zero_add]

/-- The right unary built from a cap uses only allowed labels. -/
theorem rightUnary_usesLabels (cap : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => true))
    {allowed : Bool × ℕ → Prop} (gen : allowed (true, 0)) (used : cap.UsesLabels allowed) :
    (rightUnary a b cap).UsesLabels allowed := by
  unfold rightUnary generatorUnaryPair
  apply PaletteFormalBoundary.usesLabels_relabelColour
  apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
  exact PaletteFormalBoundary.usesLabels_juxtapose (guoWilliamsF2GeneratorBoundary_usesLabels a b gen) used

def diagonalCapPair (cap : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => false)) :=
  (guoWilliamsF2EqThree a b).juxtapose cap

/-- One right cap on EQ₃ produces a left diagonal. -/
def diagonalCap (cap : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => false)) :
    PaletteFormalBoundary (palette a b) (fun _ : Fin 2 => true) :=
  ((diagonalCapPair a b cap).closeAdjacentCanonical (2 : Fin 4) 3 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).relabelColour (by
      funext i
      fin_cases i <;> rfl)

/-- The diagonal cap at `(x, y)` is `cap ![x]` when `x = y`, and `0` otherwise. -/
theorem diagonalCap_value (cap : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => false))
    (x y : Fin 2) :
    (diagonalCap a b cap).sourceValue ![x,y] = if x = y then cap.sourceValue ![x] else 0 := by
  rw [diagonalCap, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  have assignment (t : Fin 2) : extendBoundaryAssignment (2 : Fin 4) 3
      (![x,y] ∘ removeTwoEquivOfDistinct 2 3 (by decide)) t = ![x,y,t,t] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [assignment, diagonalCapPair, PaletteFormalBoundary.sourceValue_juxtapose]
  have left (t : Fin 2) : (![x,y,t,t] ∘ Fin.castAdd 1 : Fin 3 → Fin 2) = ![x,y,t] := by
    funext i
    fin_cases i <;> rfl
  have right (t : Fin 2) : (![x,y,t,t] ∘ Fin.natAdd 3 : Fin 1 → Fin 2) = ![t] := by
    funext i
    fin_cases i
    rfl
  simp_rw [juxtaposeBoundaryTensor, left, right, guoWilliamsF2EqThree_sourceValue]
  fin_cases x <;> fin_cases y <;> simp [caiFuCopySignature, funext_iff, Fin.forall_fin_succ]

/-- The diagonal cap has as many closed circles as its cap. -/
theorem diagonalCap_circles (cap : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => false)) :
    (diagonalCap a b cap).gadget.shape.circles = cap.gadget.shape.circles := by
  have ended : (diagonalCapPair a b cap).gadget.shape.BoundaryVertexEnded :=
    PaletteFormalBoundary.juxtapose_boundaryVertexEnded _ _
      (guoWilliamsF2EqThree a b).uniform_boundaryVertexEnded cap.uniform_boundaryVertexEnded
  unfold diagonalCap
  rw [PaletteFormalBoundary.relabelColour_circles,
    PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded _ _ _ _ _ _ _ _ _ _ ended,
    diagonalCapPair, PaletteFormalBoundary.juxtapose_circles, eqThree_circles, Nat.zero_add]

/-- The diagonal cap uses only allowed labels. -/
theorem diagonalCap_usesLabels (cap : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => false))
    {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3)) (used : cap.UsesLabels allowed) :
    (diagonalCap a b cap).UsesLabels allowed := by
  unfold diagonalCap diagonalCapPair
  apply PaletteFormalBoundary.usesLabels_relabelColour
  apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
  exact PaletteFormalBoundary.usesLabels_juxtapose (eqThree_usesLabels a b copy) used

/-- An EQ₃ with a generator loop, extended by a second generator. -/
def loopArm : PaletteFormalBoundary (palette a b) (fun _ : Fin 1 => false) :=
  rightUnary a b (capUnary a b (guoWilliamsF2GeneratorBoundary a b))

/-- The loop arm has value the diagonal of `diagonal7`. -/
theorem loopArm_value (x : Fin 2) : (loopArm a b).sourceValue ![x] = diagonal7 a b x x := by
  rw [loopArm, rightUnary_value]
  simp_rw [capUnary_value, generator_value]
  fin_cases x <;> simp [Fin.sum_univ_two, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator, pow_two]

/-- The loop arm has no closed circles. -/
theorem loopArm_circles : (loopArm a b).gadget.shape.circles = 0 := by
  rw [loopArm, rightUnary_circles, capUnary_circles, generator_circles]

/-- The loop arm uses only allowed labels. -/
theorem loopArm_usesLabels {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (loopArm a b).UsesLabels allowed :=
  rightUnary_usesLabels a b _ gen
    (capUnary_usesLabels a b _ copy (guoWilliamsF2GeneratorBoundary_usesLabels a b gen))

/-- The actual left diagonal factor of the cubic loop path. -/
def diagonalLoop : PaletteFormalBoundary (palette a b) (fun _ : Fin 2 => true) :=
  diagonalCap a b (loopArm a b)

/-- The diagonal loop at `(x, y)` has value `diagonal7 a b x y`. -/
theorem diagonalLoop_value (x y : Fin 2) :
    (diagonalLoop a b).sourceValue ![x,y] = diagonal7 a b x y := by
  rw [diagonalLoop, diagonalCap_value, loopArm_value]
  fin_cases x <;> fin_cases y <;> simp [diagonal7, guoWilliamsDiagonal]

/-- The diagonal loop has no closed circles. -/
theorem diagonalLoop_circles : (diagonalLoop a b).gadget.shape.circles = 0 := by
  rw [diagonalLoop, diagonalCap_circles, loopArm_circles]

/-- The diagonal loop uses only allowed labels. -/
theorem diagonalLoop_usesLabels {allowed : Bool × ℕ → Prop}
    (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (diagonalLoop a b).UsesLabels allowed :=
  diagonalCap_usesLabels a b _ copy (loopArm_usesLabels a b copy gen)

/-- The cubic loop bridge. -/
def loopBridge (P : Presentation 2) (a b : P.K) : RightBoundary a b :=
  let G := guoWilliamsF2GeneratorBoundary a b
  guoWilliamsPhysicalPrepend (guoWilliamsGeneratorPresentation P a b) G G (diagonalLoop a b)

/-- The loop bridge gadget at `(x, y)` has value `weight7 a b x y`. -/
theorem loopBridge_value (P : Presentation 2) (a b : P.K) (x y : Fin 2) :
    (loopBridge P a b).sourceValue ![x,y] = weight7 a b x y := by
  let G := guoWilliamsF2GeneratorBoundary a b
  let W := guoWilliamsGenerator a b
  have g (p : Fin 2 → Fin 2) : G.sourceValue p = W (p 0) (p 1) :=
    congrFun (guoWilliamsF2GeneratorBoundary_sourceValue a b) p
  have d (p : Fin 2 → Fin 2) : (diagonalLoop a b).sourceValue p = diagonal7 a b (p 0) (p 1) := by
    have order : (![p 0,p 1] : Fin 2 → Fin 2) = p := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg (diagonalLoop a b).sourceValue order.symm).trans (diagonalLoop_value a b (p 0) (p 1))
  have dsymm (i j : Fin 2) : diagonal7 a b i j = diagonal7 a b j i := by
    fin_cases i <;> fin_cases j <;> simp [diagonal7, guoWilliamsDiagonal]
  exact guoWilliamsPhysicalPrepend_value (guoWilliamsGeneratorPresentation P a b) G G
    (diagonalLoop a b) W W (diagonal7 a b) g g d (generator_symm a b) dsymm ![x,y]

/-- The loop bridge gadget has no closed circles. -/
theorem loopBridge_circles (P : Presentation 2) (a b : P.K) :
    (loopBridge P a b).gadget.shape.circles = 0 := by
  have circles := guoWilliamsPhysicalPrepend_circles (guoWilliamsGeneratorPresentation P a b)
    (guoWilliamsF2GeneratorBoundary a b) (guoWilliamsF2GeneratorBoundary a b) (diagonalLoop a b)
  simpa only [loopBridge, generator_circles, diagonalLoop_circles, Nat.zero_add] using circles

/-- The loop bridge gadget uses only allowed labels. -/
theorem loopBridge_usesLabels (P : Presentation 2) (a b : P.K)
    {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (loopBridge P a b).UsesLabels allowed := by
  have uses := guoWilliamsF2GeneratorBoundary_usesLabels a b gen
  exact guoWilliamsPhysicalPrepend_usesLabels (guoWilliamsGeneratorPresentation P a b) _ _ _
    uses uses (diagonalLoop_usesLabels a b copy gen)

/-- The seventh cubic transfer, built from the loop bridge. -/
def seventhTransfer (P : Presentation 2) (a b : P.K) : Transfer a b 3 :=
  transferOfBridge a b (loopBridge P a b) (weight7 a b) (loopBridge_value P a b)
    (by intro i j; fin_cases i <;> fin_cases j <;>
      simp [weight7, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
    (loopBridge_circles P a b) (loopBridge_usesLabels P a b)

end SymPlGH.Bridge.KowalczykCubic
