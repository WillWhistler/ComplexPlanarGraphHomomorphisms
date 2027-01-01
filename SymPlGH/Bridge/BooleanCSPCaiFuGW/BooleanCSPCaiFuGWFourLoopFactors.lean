module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF3M2ActualInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFinisherPhysicalChain
public import SymPlGH.Bridge.Palette.PaletteUniformMiddleCap
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterCircleFree
public import SymPlGH.Diagram.OrderedGadgetCircleFreeFoldSize

/-!
# Degree-four loop factors for the recursive starter

Two ports of an actual EQ₄ corolla meet a right binary cap. Equality
keeps only the cap's diagonal, in the literal order of the two free
ports. This realizes the local loops of Figure 5.3.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped Matrix

variable {K : Type} [Field K]

/-- With homogeneous opposite shores, the two glued wires end at
vertices. Their physical contraction adds no free circle. -/
theorem PaletteFormalBoundary.attachOppositeBinaryCapLast_circles
    {d n : ℕ} {palette : Palette K d} (side : Bool)
    (host : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => side))
    (cap : PaletteFormalBoundary palette (fun _ : Fin 2 => !side)) :
    (host.attachOppositeBinaryCapLast n side cap).gadget.shape.circles =
      host.gadget.shape.circles + cap.gadget.shape.circles := by
  let joined := host.gadget.juxtapose cap.gadget
  have ended : joined.shape.BoundaryVertexEnded :=
    OrderedGadget.juxtapose_boundaryVertexEnded host.gadget cap.gadget
      host.uniform_boundaryVertexEnded cap.uniform_boundaryVertexEnded
  unfold PaletteFormalBoundary.attachOppositeBinaryCapLast
  rw [OrderedGadget.castPortCount_circles]
  exact (OrderedGadget.middleFold_circles_of_boundaryVertexEnded n 0 2 joined ended).trans
    (PaletteFormalBoundary.juxtapose_circles host cap)

/-- Attach a right binary cap to the last two ports of EQ₄. -/
def guoWilliamsFourCopyCap (a b : K)
    (cap : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) :=
  PaletteFormalBoundary.attachOppositeBinaryCapLast 2 true (guoWilliamsF2DegreeFourEq a b) cap

/-- The four-copy cap is diagonal with the cap values on the diagonal. -/
theorem guoWilliamsFourCopyCap_value (a b : K)
    (cap : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (x y : Fin 2) :
    (guoWilliamsFourCopyCap a b cap).sourceValue ![x,y] =
      if x = y then cap.sourceValue ![x,x] else 0 := by
  rw [guoWilliamsFourCopyCap, PaletteFormalBoundary.sourceValue_attachOppositeBinaryCapLast]
  let term (mid : Fin 2 → Fin 2) :=
    (caiFuCopySignature (F := K) 4).table
      (rectangularOperatorAssignment 2 2 mid ![x,y]) *
      cap.sourceValue (rectangularOperatorAssignment 2 0 Fin.elim0 mid)
  rw [guoWilliamsF2DegreeFourEq_sourceValue]
  change (∑ mid : Fin 2 → Fin 2, term mid) = _
  have reindex : (∑ mid : Fin 2 → Fin 2, term mid) =
      ∑ uv : Fin 2 × Fin 2, term ![uv.1,uv.2] := by
    apply Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
    intro mid
    change term mid = term (![mid 0, mid 1])
    congr 1
    funext i
    fin_cases i <;> rfl
  have capOrder (mid : Fin 2 → Fin 2) :
      rectangularOperatorAssignment 2 0 Fin.elim0 mid = mid := by
    funext i
    exact rectangularOperatorAssignment_column 2 0 Fin.elim0 mid i
  rw [reindex, Fintype.sum_prod_type]
  dsimp only [term]
  simp_rw [capOrder]
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_two, rectangularOperatorAssignment, caiFuCopySignature,
      funext_iff, Fin.forall_fin_succ, Fin.append, Fin.addCases, Fin.revPerm, Fin.rev]

/-- One loop at EQ₄, with two left ports retained. -/
def guoWilliamsFourLoopDiagonal (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) :=
  guoWilliamsFourCopyCap a b (guoWilliamsF2GeneratorBoundary a b)

/-- The four-loop diagonal gadget has no circles. -/
theorem guoWilliamsFourLoopDiagonal_circles (a b : K) :
    (guoWilliamsFourLoopDiagonal a b).gadget.shape.circles = 0 := by
  rw [guoWilliamsFourLoopDiagonal, guoWilliamsFourCopyCap,
    PaletteFormalBoundary.attachOppositeBinaryCapLast_circles]
  have copy : (guoWilliamsF2DegreeFourEq a b).gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  have generator : (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  rw [copy, generator]

/-- The four-loop diagonal gadget has the values of the diagonal `diag(a, b)`. -/
theorem guoWilliamsFourLoopDiagonal_value (a b : K) (p : Fin 2 → Fin 2) :
    (guoWilliamsFourLoopDiagonal a b).sourceValue p = guoWilliamsDiagonal a b (p 0) (p 1) := by
  have order : (![p 0,p 1] : Fin 2 → Fin 2) = p := by
    funext i
    fin_cases i <;> rfl
  rw [← order, guoWilliamsFourLoopDiagonal, guoWilliamsFourCopyCap_value,
    guoWilliamsF2GeneratorBoundary_sourceValue]
  generalize p 0 = first
  generalize p 1 = second
  fin_cases first <;> fin_cases second <;> simp [guoWilliamsDiagonal, guoWilliamsGenerator]

private theorem m22_diagonal (a b : K) (x : Fin 2) :
    (guoWilliamsGenerator a b * guoWilliamsDiagonal a b * guoWilliamsGenerator a b) x x =
      guoWilliamsDiagonal (a ^ 3 + b) (b ^ 3 + a) x x := by
  fin_cases x <;>
    simp [guoWilliamsDiagonal, guoWilliamsGenerator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem diagonal_restrict (u v : K) (x y : Fin 2) :
    (if x = y then guoWilliamsDiagonal u v x x else 0) = guoWilliamsDiagonal u v x y := by
  fin_cases x <;> fin_cases y <;> simp [guoWilliamsDiagonal]

/-- Prepending a generator and a diagonal factor adds the circles of the parts and no new ones. -/
theorem guoWilliamsPhysicalPrepend_circles (Q : Presentation 2)
    (current generator : PaletteFormalBoundary Q.palette (fun _ : Fin 2 => false))
    (diagonal : PaletteFormalBoundary Q.palette (fun _ : Fin 2 => true)) :
    (guoWilliamsPhysicalPrepend Q current generator diagonal).gadget.shape.circles =
      current.gadget.shape.circles + diagonal.gadget.shape.circles + generator.gadget.shape.circles := by
  let first := current.attachTwoPortAtFirst diagonal (by decide)
  have firstEnded : first.gadget.shape.BoundaryVertexEnded :=
    attachFirst_boundaryVertexEnded Q.palette current diagonal _
      current.uniform_boundaryVertexEnded diagonal.uniform_boundaryVertexEnded
  unfold guoWilliamsPhysicalPrepend
  rw [PaletteFormalBoundary.relabelColour_circles]
  change (first.attachTwoPortAtFirst generator (by decide)).gadget.shape.circles = _
  rw [attachFirst_circles Q.palette first generator _ firstEnded generator.uniform_boundaryVertexEnded]
  exact congrArg (· + generator.gadget.shape.circles)
    (attachFirst_circles Q.palette current diagonal _
      current.uniform_boundaryVertexEnded diagonal.uniform_boundaryVertexEnded)

/-- Prepending a generator and a diagonal factor uses only labels used by the parts. -/
theorem guoWilliamsPhysicalPrepend_usesLabels (Q : Presentation 2)
    (current generator : PaletteFormalBoundary Q.palette (fun _ : Fin 2 => false))
    (diagonal : PaletteFormalBoundary Q.palette (fun _ : Fin 2 => true))
    {allowed : Bool × ℕ → Prop} (currentUses : current.UsesLabels allowed)
    (generatorUses : generator.UsesLabels allowed) (diagonalUses : diagonal.UsesLabels allowed) :
    (guoWilliamsPhysicalPrepend Q current generator diagonal).UsesLabels allowed :=
  PaletteFormalBoundary.usesLabels_relabelColour _
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst
      (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst currentUses diagonalUses (by decide))
      generatorUses (by decide))

private theorem copyCap_usesLabels (a b : K)
    {cap : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)}
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4))
    (capUses : cap.UsesLabels allowed) : (guoWilliamsFourCopyCap a b cap).UsesLabels allowed :=
  PaletteFormalBoundary.usesLabels_attachOppositeBinaryCapLast true
    (guoWilliamsF2DegreeFourEq_usesLabels a b eqFour) capUses

/-- The four-loop diagonal gadget uses only allowed labels. -/
theorem guoWilliamsFourLoopDiagonal_usesLabels (a b : K)
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4)) (generator : allowed (true, 0)) :
    (guoWilliamsFourLoopDiagonal a b).UsesLabels allowed :=
  copyCap_usesLabels a b eqFour (guoWilliamsF2GeneratorBoundary_usesLabels a b generator)

variable (P : Presentation 2) (a b : P.K)

abbrev generatorPresentation := guoWilliamsGeneratorPresentation P a b

/-- The left diagonal factor of (M_{2,2}), given by two parallel
generator paths into the single loop factor. -/
def guoWilliamsFourM22Factor :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) :=
  let G := guoWilliamsF2GeneratorBoundary a b
  guoWilliamsFourCopyCap a b
    (guoWilliamsPhysicalPrepend (generatorPresentation P a b) G G (guoWilliamsFourLoopDiagonal a b))

/-- The `M22` factor gadget uses only allowed labels. -/
theorem guoWilliamsFourM22Factor_usesLabels {allowed : Bool × ℕ → Prop}
    (eqFour : allowed (false, 4)) (generator : allowed (true, 0)) :
    (guoWilliamsFourM22Factor P a b).UsesLabels allowed := by
  have gen := guoWilliamsF2GeneratorBoundary_usesLabels a b generator
  exact copyCap_usesLabels a b eqFour (guoWilliamsPhysicalPrepend_usesLabels
    (generatorPresentation P a b) _ _ _ gen gen (guoWilliamsFourLoopDiagonal_usesLabels a b eqFour generator))

/-- The `M22` factor gadget has no closed circles. -/
theorem guoWilliamsFourM22Factor_circles :
    (guoWilliamsFourM22Factor P a b).gadget.shape.circles = 0 := by
  let G := guoWilliamsF2GeneratorBoundary a b
  let D := guoWilliamsFourLoopDiagonal a b
  let cap := guoWilliamsPhysicalPrepend (generatorPresentation P a b) G G D
  have generator : G.gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  have copy : (guoWilliamsF2DegreeFourEq a b).gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  have capFree : cap.gadget.shape.circles = 0 := by
    exact (guoWilliamsPhysicalPrepend_circles (generatorPresentation P a b) G G D).trans
      (by rw [generator, guoWilliamsFourLoopDiagonal_circles])
  change (guoWilliamsFourCopyCap a b cap).gadget.shape.circles = 0
  exact (PaletteFormalBoundary.attachOppositeBinaryCapLast_circles true
    (guoWilliamsF2DegreeFourEq a b) cap).trans (by rw [copy, capFree])

/-- The `M22` factor gadget is the diagonal with entries `a ^ 3 + b` and `b ^ 3 + a`. -/
theorem guoWilliamsFourM22Factor_value (x y : Fin 2) :
    (guoWilliamsFourM22Factor P a b).sourceValue ![x,y] =
      guoWilliamsDiagonal (a ^ 3 + b) (b ^ 3 + a) x y := by
  let Q := generatorPresentation P a b
  let G := guoWilliamsF2GeneratorBoundary a b
  let D := guoWilliamsFourLoopDiagonal a b
  let cap := guoWilliamsPhysicalPrepend Q G G D
  have generator (p : Fin 2 → Fin 2) :
      G.sourceValue p = guoWilliamsGenerator a b (p 0) (p 1) :=
    congrFun (guoWilliamsF2GeneratorBoundary_sourceValue a b) p
  have symmetricD (i j : Fin 2) : guoWilliamsDiagonal a b i j = guoWilliamsDiagonal a b j i := by
    fin_cases i <;> fin_cases j <;> simp [guoWilliamsDiagonal]
  have capValue : cap.sourceValue ![x,x] = guoWilliamsDiagonal (a ^ 3 + b) (b ^ 3 + a) x x :=
    (guoWilliamsPhysicalPrepend_value Q G G D _ _ _ generator generator
      (guoWilliamsFourLoopDiagonal_value a b) (guoWilliamsGenerator_symmetric Q a b) symmetricD ![x,x]).trans
      (m22_diagonal a b x)
  calc
    _ = if x = y then cap.sourceValue ![x,x] else 0 :=
      guoWilliamsFourCopyCap_value a b cap x y
    _ = _ := by
      rw [capValue]
      exact diagonal_restrict (a ^ 3 + b) (b ^ 3 + a) x y

def guoWilliamsFourClosedLoops (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 0 => true) :=
  PaletteFormalBoundary.attachOppositeBinaryCapLast 0 true
    (guoWilliamsFourLoopDiagonal a b) (guoWilliamsF2GeneratorBoundary a b)

private theorem guoWilliamsFourClosedLoops_value (a b : K) (p : Fin 0 → Fin 2) :
    (guoWilliamsFourClosedLoops a b).sourceValue p = a ^ 2 + b ^ 2 := by
  rw [guoWilliamsFourClosedLoops, PaletteFormalBoundary.sourceValue_attachOppositeBinaryCapLast]
  simp only [guoWilliamsF2GeneratorBoundary_sourceValue, guoWilliamsFourLoopDiagonal_value]
  let term (m : Fin 2 → Fin 2) :=
    guoWilliamsDiagonal a b
      (rectangularOperatorAssignment 0 2 m p 0) (rectangularOperatorAssignment 0 2 m p 1) *
    guoWilliamsGenerator a b
      (rectangularOperatorAssignment 2 0 Fin.elim0 m 0)
      (rectangularOperatorAssignment 2 0 Fin.elim0 m 1)
  change (∑ m : Fin 2 → Fin 2, term m) = _
  have reindex : (∑ m : Fin 2 → Fin 2, term m) =
      ∑ ij : Fin 2 × Fin 2, term ![ij.1, ij.2] := by
    apply Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
    intro m
    change term m = term (![m 0,m 1])
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [reindex, Fintype.sum_prod_type]
  simp [term, rectangularOperatorAssignment, Fin.append, Fin.addCases, Fin.revPerm, Fin.rev,
    guoWilliamsDiagonal, guoWilliamsGenerator, Fin.sum_univ_two]
  ring

/-- The disconnected double loop in (M_{4,0}) supplies its
common scalar to the open single loop. -/
def guoWilliamsFourM40Factor (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) :=
  ((guoWilliamsFourLoopDiagonal a b).juxtapose (guoWilliamsFourClosedLoops a b)).relabelColour (by
    funext i
    fin_cases i <;> rfl)

/-- The `M40` factor gadget uses only allowed labels. -/
theorem guoWilliamsFourM40Factor_usesLabels (a b : K)
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4)) (generator : allowed (true, 0)) :
    (guoWilliamsFourM40Factor a b).UsesLabels allowed := by
  have loop := guoWilliamsFourLoopDiagonal_usesLabels a b eqFour generator
  have closed : (guoWilliamsFourClosedLoops a b).UsesLabels allowed :=
    PaletteFormalBoundary.usesLabels_attachOppositeBinaryCapLast true loop
      (guoWilliamsF2GeneratorBoundary_usesLabels a b generator)
  unfold guoWilliamsFourM40Factor
  exact PaletteFormalBoundary.usesLabels_relabelColour _ (PaletteFormalBoundary.usesLabels_juxtapose loop closed)

/-- The `M40` factor gadget has no closed circles. -/
theorem guoWilliamsFourM40Factor_circles (a b : K) :
    (guoWilliamsFourM40Factor a b).gadget.shape.circles = 0 := by
  have generator : (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  rw [guoWilliamsFourM40Factor, PaletteFormalBoundary.relabelColour_circles,
    PaletteFormalBoundary.juxtapose_circles, guoWilliamsFourClosedLoops,
    PaletteFormalBoundary.attachOppositeBinaryCapLast_circles,
    guoWilliamsFourLoopDiagonal_circles, generator]

/-- The `M40` factor gadget is the diagonal with entries `a ^ 3 + a * b ^ 2` and `b ^ 3 + a ^ 2 *
    b`. -/
theorem guoWilliamsFourM40Factor_value (a b : K) (x y : Fin 2) :
    (guoWilliamsFourM40Factor a b).sourceValue ![x,y] =
      guoWilliamsDiagonal (a ^ 3 + a * b ^ 2) (b ^ 3 + a ^ 2 * b) x y := by
  rw [guoWilliamsFourM40Factor, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_juxtapose]
  unfold juxtaposeBoundaryTensor
  rw [guoWilliamsFourClosedLoops_value, guoWilliamsFourLoopDiagonal_value]
  fin_cases x <;> fin_cases y <;> simp [guoWilliamsDiagonal] <;> ring

end SymPlGH.Bridge
