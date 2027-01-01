module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicBridgeTransfer

/-!
# The cubic doubled-edge bridge

Two parallel generators join two EQ₃ vertices with one exposed port
each. Adding a leading generator on either side gives the right
bridge in Gadget 9.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open SymPlGH.Statement SymPlGH.Diagram.HalfEdge SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval
open KowalczykQuartic (RightBoundary Transfer doubledWeight)
open scoped Matrix

variable {K : Type} [Field K] (a b : K)

abbrev BooleanCSPCaiFuGWCubicParallelBridge.palette := guoWilliamsF2Palette a b
open BooleanCSPCaiFuGWCubicParallelBridge
abbrev BooleanCSPCaiFuGWCubicParallelBridge.G := guoWilliamsF2GeneratorBoundary a b

def parallelPrefix (p q : RightBoundary a b) :=
  wrapThreePair (twoBoxes a b p q) (guoWilliamsF2EqThree a b) rfl

/-- Two parallel right paths between the same exposed EQ₃ vertices. -/
def parallelPaths (p q : RightBoundary a b) :
    PaletteFormalBoundary (palette a b) (fun _ : Fin 2 => true) :=
  ((parallelPrefix a b p q).closeAdjacentCanonical (3 : Fin 4) 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).relabelColour (by
      funext i
      fin_cases i <;> rfl)

private theorem parallelPrefix_value (p q : RightBoundary a b) (r x y s : Fin 2) :
    (parallelPrefix a b p q).sourceValue ![r,x,y,s] =
      ∑ t : Fin 2, p.sourceValue ![x,t] * q.sourceValue ![x,r] *
        (caiFuCopySignature (F := K) 3).table ![y,s,t] := by
  have contraction := wrapThreePair_value (twoBoxes a b p q)
    (guoWilliamsF2EqThree a b) rfl r x y s
  change (parallelPrefix a b p q).sourceValue ![r,x,y,s] = _ at contraction
  simpa only [twoBoxes_value, guoWilliamsF2EqThree_sourceValue] using contraction

/-- The parallel paths gadget at `(x, y)` has value `p ![x, y] * q ![x, y]`. -/
theorem parallelPaths_value (p q : RightBoundary a b) (x y : Fin 2) :
    (parallelPaths a b p q).sourceValue ![x,y] = p.sourceValue ![x,y] * q.sourceValue ![x,y] := by
  rw [parallelPaths, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (parallelPrefix a b p q).sourceValue (wrapPairFirst 2) (wrapPairSecond 2)
    (![x,y] ∘ removeTwoEquivOfDistinct (wrapPairFirst 2) (wrapPairSecond 2) (wrapPair_distinct 2)) = _
  rw [wrapPair_contract_value]
  have ordered (s : Fin 2) : Fin.cons s (Fin.snoc ![x,y] s) = ![s,x,y,s] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [ordered, parallelPrefix_value]
  fin_cases y <;> simp [Fin.sum_univ_two, caiFuCopySignature, funext_iff, Fin.forall_fin_succ]

private theorem parallelPrefix_vertexEnded (p q : RightBoundary a b) :
    (parallelPrefix a b p q).gadget.shape.BoundaryVertexEnded := by
  let first := twoBoxes a b p q
  let second := guoWilliamsF2EqThree a b
  have leftEnded : first.gadget.shape.BoundaryVertexEnded := twoBoxes_vertexEnded a b p q
  have joinedEnded : (first.juxtapose second).gadget.shape.BoundaryVertexEnded :=
    first.juxtapose_boundaryVertexEnded second leftEnded second.uniform_boundaryVertexEnded
  unfold parallelPrefix wrapThreePair
  apply PaletteFormalBoundary.closeAdjacentCanonical_boundaryVertexEnded
  exact joinedEnded

/-- The parallel paths gadget has as many closed circles as its two paths together. -/
theorem parallelPaths_circles (p q : RightBoundary a b) :
    (parallelPaths a b p q).gadget.shape.circles = q.gadget.shape.circles + p.gadget.shape.circles := by
  have closed := wrapThreePair_circles (twoBoxes a b p q) (guoWilliamsF2EqThree a b) rfl
    (twoBoxes_vertexEnded a b p q) (guoWilliamsF2EqThree a b).uniform_boundaryVertexEnded
  unfold parallelPaths
  rw [PaletteFormalBoundary.relabelColour_circles,
    PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
      _ _ _ _ _ _ _ _ _ _ (parallelPrefix_vertexEnded a b p q)]
  simpa only [parallelPrefix, twoBoxes_circles, eqThree_circles, Nat.add_zero] using closed

/-- The parallel paths gadget uses only allowed labels. -/
theorem parallelPaths_usesLabels (p q : RightBoundary a b) {allowed : Bool × ℕ → Prop}
    (copy : allowed (false, 3)) (hp : p.UsesLabels allowed) (hq : q.UsesLabels allowed) :
    (parallelPaths a b p q).UsesLabels allowed := by
  have prefixUsed : (parallelPrefix a b p q).UsesLabels allowed :=
    wrapThreePair_usesLabels (twoBoxes a b p q) (guoWilliamsF2EqThree a b) rfl
      (twoBoxes_usesLabels a b _ _ copy hp hq) (eqThree_usesLabels a b copy)
  unfold parallelPaths
  exact PaletteFormalBoundary.usesLabels_relabelColour _
    (PaletteFormalBoundary.usesLabels_closeAdjacentCanonical prefixUsed _ _ _ _ _ _ _ _ _)

/-- The doubled edge: two parallel generator paths. -/
def doubledLeft : PaletteFormalBoundary (palette a b) (fun _ : Fin 2 => true) :=
  parallelPaths a b (G a b) (G a b)

/-- The doubled left gadget has value the doubled weight. -/
theorem doubledLeft_value (x y : Fin 2) :
    (doubledLeft a b).sourceValue ![x,y] = doubledWeight a b x y := by
  rw [doubledLeft, parallelPaths_value]
  simp [G, generator_value, doubledWeight, pow_two]

/-- The doubled left gadget has no closed circles. -/
theorem doubledLeft_circles : (doubledLeft a b).gadget.shape.circles = 0 := by
  simp only [doubledLeft, parallelPaths_circles, G, generator_circles, Nat.zero_add]

/-- The doubled left gadget uses only allowed labels. -/
theorem doubledLeft_usesLabels {allowed : Bool × ℕ → Prop}
    (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (doubledLeft a b).UsesLabels allowed := by
  have generator := guoWilliamsF2GeneratorBoundary_usesLabels a b gen
  exact parallelPaths_usesLabels a b _ _ copy generator generator

/-- The cubic doubled-edge bridge. -/
def parallelBridge (P : Presentation 2) (a b : P.K) : RightBoundary a b :=
  guoWilliamsPhysicalPrepend (guoWilliamsGeneratorPresentation P a b) (G a b) (G a b) (doubledLeft a b)

/-- The parallel bridge gadget at `(x, y)` has value `weight9 a b x y`. -/
theorem parallelBridge_value (P : Presentation 2) (a b : P.K) (x y : Fin 2) :
    (parallelBridge P a b).sourceValue ![x,y] = weight9 a b x y := by
  let W := guoWilliamsGenerator a b
  have g (p : Fin 2 → Fin 2) : (G a b).sourceValue p = W (p 0) (p 1) :=
    congrFun (guoWilliamsF2GeneratorBoundary_sourceValue a b) p
  have d (p : Fin 2 → Fin 2) : (doubledLeft a b).sourceValue p = doubledWeight a b (p 0) (p 1) := by
    have order : (![p 0,p 1] : Fin 2 → Fin 2) = p := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg (doubledLeft a b).sourceValue order.symm).trans (doubledLeft_value a b (p 0) (p 1))
  have dsymm (i j : Fin 2) : doubledWeight a b i j = doubledWeight a b j i := by
    unfold doubledWeight
    rw [generator_symm a b i j]
  exact guoWilliamsPhysicalPrepend_value (guoWilliamsGeneratorPresentation P a b) (G a b) (G a b)
    (doubledLeft a b) W W (doubledWeight a b) g g d (generator_symm a b) dsymm ![x,y]

/-- The parallel bridge gadget has no closed circles. -/
theorem parallelBridge_circles (P : Presentation 2) (a b : P.K) :
    (parallelBridge P a b).gadget.shape.circles = 0 := by
  have circles := guoWilliamsPhysicalPrepend_circles (guoWilliamsGeneratorPresentation P a b)
    (G a b) (G a b) (doubledLeft a b)
  simpa only [parallelBridge, G, generator_circles, doubledLeft_circles, Nat.zero_add] using circles

/-- The parallel bridge gadget uses only allowed labels. -/
theorem parallelBridge_usesLabels (P : Presentation 2) (a b : P.K)
    {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (parallelBridge P a b).UsesLabels allowed := by
  have generator := guoWilliamsF2GeneratorBoundary_usesLabels a b gen
  exact guoWilliamsPhysicalPrepend_usesLabels (guoWilliamsGeneratorPresentation P a b) _ _ _
    generator generator (doubledLeft_usesLabels a b copy gen)

/-- The ninth cubic transfer, built from the doubled-edge bridge. -/
def ninthTransfer (P : Presentation 2) (a b : P.K) : Transfer a b 3 :=
  transferOfBridge a b (parallelBridge P a b) (weight9 a b) (parallelBridge_value P a b)
    (by intro i j; fin_cases i <;> fin_cases j <;>
      simp [weight9, doubledWeight, guoWilliamsGenerator, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two] <;> ring)
    (parallelBridge_circles P a b) (parallelBridge_usesLabels P a b)

end SymPlGH.Bridge.KowalczykCubic
