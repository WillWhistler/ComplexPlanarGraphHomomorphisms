module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicOrbitMatrices
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticPhysicalOrbit

/-!
# A physical cubic transfer with a supplied binary bridge

Each exterior EQ₃ has one leading generator and one trailing port.
The supplied two-port box joins their remaining ports. The same
ordered join also constructs a pair of parallel edges.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open SymPlGH.Statement SymPlGH.Diagram.HalfEdge
open SymPlGH.Diagram.OrderedGadget SymPlGH.Encoding.FinRemoval
open KowalczykQuartic (Transfer TransferBoundary RightBoundary relabelColour_vertexEnded)
open scoped Matrix

variable {K : Type} [Field K] (a b : K)

abbrev BooleanCSPCaiFuGWCubicBridgeTransfer.palette := guoWilliamsF2Palette a b
open BooleanCSPCaiFuGWCubicBridgeTransfer

/-- The ternary equality gadget uses only allowed labels when the ternary copy label is allowed. -/
theorem eqThree_usesLabels {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3)) :
    (guoWilliamsF2EqThree a b).UsesLabels allowed := by
  unfold guoWilliamsF2EqThree
  exact PaletteFormalBoundary.usesLabels_corolla _ _ _ _ copy

/-- The ternary equality gadget has no closed circles. -/
theorem eqThree_circles : (guoWilliamsF2EqThree a b).gadget.shape.circles = 0 :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _

/-- The Guo–Williams generator boundary has no free circles. -/
theorem generator_circles : (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles = 0 :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _

/-- The Guo–Williams generator is a symmetric binary function. -/
theorem generator_symm (i j : Fin 2) : guoWilliamsGenerator a b i j = guoWilliamsGenerator a b j i := by
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsGenerator]

/-- The Guo–Williams generator boundary has the generator as its value. -/
theorem generator_value (i j : Fin 2) :
    (guoWilliamsF2GeneratorBoundary a b).sourceValue ![i,j] = guoWilliamsGenerator a b i j :=
  congrFun (guoWilliamsF2GeneratorBoundary_sourceValue a b) ![i,j]

/-- Two right boxes attached to adjacent ports of one EQ₃. -/
def twoBoxes (p q : RightBoundary a b) :
    PaletteFormalBoundary (palette a b) ![false,false,true] :=
  (((guoWilliamsF2EqThree a b).attachTwoPortAtLast q (by decide)).attachTwoPortAtLast
    p (by decide)).relabelColour (by
      funext i
      fin_cases i <;> decide)

/-- The two-box gadget at `![r, s, x]` has value `p ![x, r] * q ![x, s]`. -/
theorem twoBoxes_value (p q : RightBoundary a b) (r s x : Fin 2) :
    (twoBoxes a b p q).sourceValue ![r,s,x] = p.sourceValue ![x,r] * q.sourceValue ![x,s] := by
  simp only [twoBoxes, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtLast, PaletteFormalBoundary.twoPortLastContract,
    guoWilliamsF2EqThree_sourceValue]
  have ordered (i j : Fin 2) : Fin.cons i (fun _ : Fin 1 => j) = ![i,j] := by
    funext port
    fin_cases port <;> rfl
  fin_cases x <;>
    simp [Fin.sum_univ_two, caiFuCopySignature, funext_iff, Fin.forall_fin_succ, ordered, mul_comm]

/-- The two-box gadget uses only allowed labels. -/
theorem twoBoxes_usesLabels (p q : RightBoundary a b)
    {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3))
    (hp : p.UsesLabels allowed) (hq : q.UsesLabels allowed) :
    (twoBoxes a b p q).UsesLabels allowed := by
  unfold twoBoxes
  exact PaletteFormalBoundary.usesLabels_relabelColour _
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtLast
      (PaletteFormalBoundary.usesLabels_attachTwoPortAtLast (eqThree_usesLabels a b copy) hq (by decide))
      hp (by decide))

/-- Every boundary point of the two-box gadget ends at a vertex. -/
theorem twoBoxes_vertexEnded (p q : RightBoundary a b) :
    (twoBoxes a b p q).gadget.shape.BoundaryVertexEnded := by
  unfold twoBoxes
  rw [relabelColour_vertexEnded]
  let host := guoWilliamsF2EqThree a b
  let first := host.attachTwoPortAtLast q (by decide)
  have ended : first.gadget.shape.BoundaryVertexEnded :=
    attachLast_boundaryVertexEnded (palette a b) (n := 2) host q (by decide)
      host.uniform_boundaryVertexEnded q.uniform_boundaryVertexEnded
  exact attachLast_boundaryVertexEnded (palette a b) (n := 2) first p (by decide)
    ended p.uniform_boundaryVertexEnded

/-- The two-box gadget has as many closed circles as its two boxes together. -/
theorem twoBoxes_circles (p q : RightBoundary a b) :
    (twoBoxes a b p q).gadget.shape.circles = q.gadget.shape.circles + p.gadget.shape.circles := by
  let host := guoWilliamsF2EqThree a b
  let first := host.attachTwoPortAtLast q (by decide)
  have ended : first.gadget.shape.BoundaryVertexEnded :=
    attachLast_boundaryVertexEnded (palette a b) (n := 2) host q (by decide)
      host.uniform_boundaryVertexEnded q.uniform_boundaryVertexEnded
  unfold twoBoxes
  rw [PaletteFormalBoundary.relabelColour_circles,
    attachLast_circles (palette a b) first p (by decide) ended p.uniform_boundaryVertexEnded,
    attachLast_circles (palette a b) host q (by decide)
      host.uniform_boundaryVertexEnded q.uniform_boundaryVertexEnded]
  rw [show host.gadget.shape.circles = 0 from eqThree_circles a b, zero_add]

variable {a b}

/-- Glue the first port of the two-box branch to the last port
of another three-port boundary. -/
def wrapThreePair {word : Fin 3 → Bool}
    (first : PaletteFormalBoundary (palette a b) ![false,false,true])
    (second : PaletteFormalBoundary (palette a b) word) (last : word 2 = true) :=
  (first.juxtapose second).closeAdjacentCanonical
    (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by
      change word 2 ≠ false
      rw [last]
      decide)

/-- The ternary wrap at `![r, s, x, y]` has value `∑ t, first ![t, r, s] * second ![x, y, t]`. -/
theorem wrapThreePair_value {word : Fin 3 → Bool}
    (first : PaletteFormalBoundary (palette a b) ![false,false,true])
    (second : PaletteFormalBoundary (palette a b) word) (last : word 2 = true)
    (r s x y : Fin 2) :
    (wrapThreePair first second last).sourceValue ![r,s,x,y] =
      ∑ t : Fin 2, first.sourceValue ![t,r,s] * second.sourceValue ![x,y,t] := by
  rw [wrapThreePair, PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (first.juxtapose second).sourceValue (wrapPairFirst 4) (wrapPairSecond 4)
    (![r,s,x,y] ∘ removeTwoEquivOfDistinct (wrapPairFirst 4) (wrapPairSecond 4) (wrapPair_distinct 4)) = _
  rw [wrapPair_contract_value]
  simp only [PaletteFormalBoundary.sourceValue_juxtapose, juxtaposeBoundaryTensor]
  have left (t : Fin 2) :
      Fin.cons t (Fin.snoc ![r,s,x,y] t) ∘ Fin.castAdd 3 = ![t,r,s] := by
    funext i
    fin_cases i <;> rfl
  have right (t : Fin 2) :
      Fin.cons t (Fin.snoc ![r,s,x,y] t) ∘ Fin.natAdd 3 = ![x,y,t] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [left, right]

/-- For boundary-vertex-ended parts, the ternary wrap has as many closed circles as its two parts
    together. -/
theorem wrapThreePair_circles {word : Fin 3 → Bool}
    (first : PaletteFormalBoundary (palette a b) ![false,false,true])
    (second : PaletteFormalBoundary (palette a b) word) (last : word 2 = true)
    (hf : first.gadget.shape.BoundaryVertexEnded) (hs : second.gadget.shape.BoundaryVertexEnded) :
    (wrapThreePair first second last).gadget.shape.circles = first.gadget.shape.circles +
        second.gadget.shape.circles := by
  unfold wrapThreePair
  exact (PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
    _ _ _ _ _ _ _ _ _ _ (first.juxtapose_boundaryVertexEnded second hf hs)).trans
      (PaletteFormalBoundary.juxtapose_circles first second)

/-- The ternary wrap of a pair of boundaries uses only allowed labels. -/
theorem wrapThreePair_usesLabels {word : Fin 3 → Bool}
    (first : PaletteFormalBoundary (palette a b) ![false,false,true])
    (second : PaletteFormalBoundary (palette a b) word) (last : word 2 = true)
    {allowed : Bool × ℕ → Prop} (hf : first.UsesLabels allowed) (hs : second.UsesLabels allowed) :
    (wrapThreePair first second last).UsesLabels allowed := by
  unfold wrapThreePair
  exact PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
    (PaletteFormalBoundary.usesLabels_juxtapose hf hs) _ _ _ _ _ _ _ _ _

variable (a b)

private theorem reflected_value (x y t : Fin 2) :
    (m2ThreeReflectedBranch a b).sourceValue ![x,y,t] = if x = t then guoWilliamsGenerator a b x y else 0 := by
  rw [m2ThreeReflectedBranch, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate]
  change ((guoWilliamsF2EqThree a b).attachTwoPortAtFirst
    (guoWilliamsF2GeneratorBoundary a b) (by decide)).sourceValue (![x,y,t] ∘ finRotate 3) = _
  have ordered : (![x,y,t] ∘ finRotate 3 : Fin 3 → Fin 2) = ![y,t,x] := by
    funext i
    fin_cases i <;> rfl
  rw [ordered, PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  fin_cases x <;> fin_cases t <;>
    simp [guoWilliamsF2EqThree_sourceValue,
      guoWilliamsF2GeneratorBoundary_sourceValue, caiFuCopySignature, funext_iff, Fin.forall_fin_succ]

private theorem reflected_usesLabels {allowed : Bool × ℕ → Prop}
    (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (m2ThreeReflectedBranch a b).UsesLabels allowed := by
  unfold m2ThreeReflectedBranch
  exact PaletteFormalBoundary.usesLabels_relabelColour _ (PaletteFormalBoundary.usesLabels_rotate
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst (eqThree_usesLabels a b copy)
      (guoWilliamsF2GeneratorBoundary_usesLabels a b gen) (by decide)))

private theorem reflected_vertexEnded : (m2ThreeReflectedBranch a b).gadget.shape.BoundaryVertexEnded := by
  unfold m2ThreeReflectedBranch
  rw [relabelColour_vertexEnded]
  apply PaletteFormalBoundary.rotate_boundaryVertexEnded
  exact attachFirst_boundaryVertexEnded (palette a b) _ _ _
    (guoWilliamsF2EqThree a b).uniform_boundaryVertexEnded
    (guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded

private theorem reflected_circles : (m2ThreeReflectedBranch a b).gadget.shape.circles = 0 := by
  unfold m2ThreeReflectedBranch
  rw [PaletteFormalBoundary.relabelColour_circles, PaletteFormalBoundary.rotate_circles,
    attachFirst_circles (palette a b) _ _ _
      (guoWilliamsF2EqThree a b).uniform_boundaryVertexEnded
      (guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded,
    eqThree_circles, generator_circles]

theorem reflected_last : (![true,false,true] : Fin 3 → Bool) 2 = true := by decide

def bridgeCore (bridge : RightBoundary a b) :=
  wrapThreePair (twoBoxes a b bridge (guoWilliamsF2GeneratorBoundary a b))
    (m2ThreeReflectedBranch a b) reflected_last

/-- The transfer boundary obtained by rotating the core of a bridge. -/
def bridgeTransferBoundary (bridge : RightBoundary a b) : TransferBoundary a b :=
  ((bridgeCore a b bridge).rotate).relabelColour (by
      funext i
      fin_cases i <;> decide)

theorem bridgeTransferBoundary_value (bridge : RightBoundary a b)
    (W : Matrix (Fin 2) (Fin 2) K) (hbridge : ∀ i j : Fin 2, bridge.sourceValue ![i,j] = W i j)
    (symmetric : ∀ i j : Fin 2, W i j = W j i) (x y u v : Fin 2) :
    (bridgeTransferBoundary a b bridge).sourceValue ![x,y,v,u] =
      guoWilliamsGenerator a b x u * guoWilliamsGenerator a b y v * W u v := by
  unfold bridgeTransferBoundary
  rw [PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotate]
  have rotateValue (value : (Fin 4 → Fin 2) → K) :
      rotateBoundaryTensorLinear 4 value ![x,y,v,u] = value (![x,y,v,u] ∘ finRotate 4) := rfl
  have ordered : (![x,y,v,u] ∘ finRotate 4 : Fin 4 → Fin 2) = ![y,v,u,x] := by
    funext i
    fin_cases i <;> rfl
  rw [rotateValue, ordered]
  have coreValue := wrapThreePair_value (twoBoxes a b bridge (guoWilliamsF2GeneratorBoundary a b))
    (m2ThreeReflectedBranch a b) reflected_last y v u x
  change (bridgeCore a b bridge).sourceValue ![y,v,u,x] = _ at coreValue
  rw [coreValue]
  simp_rw [twoBoxes_value, hbridge, generator_value, reflected_value]
  calc
    _ = W v u * guoWilliamsGenerator a b v y * guoWilliamsGenerator a b u x := by
      fin_cases u <;> simp
    _ = _ := by
      rw [symmetric v u, generator_symm a b v y, generator_symm a b u x]
      ring

theorem bridgeCore_vertexEnded (bridge : RightBoundary a b) :
    (bridgeCore a b bridge).gadget.shape.BoundaryVertexEnded := by
  let first := twoBoxes a b bridge (guoWilliamsF2GeneratorBoundary a b)
  let second := m2ThreeReflectedBranch a b
  have leftEnded : first.gadget.shape.BoundaryVertexEnded := twoBoxes_vertexEnded a b bridge _
  have rightEnded : second.gadget.shape.BoundaryVertexEnded := reflected_vertexEnded a b
  have joinedEnded : (first.juxtapose second).gadget.shape.BoundaryVertexEnded :=
    first.juxtapose_boundaryVertexEnded second leftEnded rightEnded
  unfold bridgeCore wrapThreePair
  apply PaletteFormalBoundary.closeAdjacentCanonical_boundaryVertexEnded
  exact joinedEnded

theorem bridgeCore_circles (bridge : RightBoundary a b) (circles : bridge.gadget.shape.circles = 0) :
    (bridgeCore a b bridge).gadget.shape.circles = 0 := by
  have close := wrapThreePair_circles (a := a) (b := b) (twoBoxes a b bridge (guoWilliamsF2GeneratorBoundary a b))
    (m2ThreeReflectedBranch a b) reflected_last
    (twoBoxes_vertexEnded a b bridge (guoWilliamsF2GeneratorBoundary a b)) (reflected_vertexEnded a b)
  simpa only [bridgeCore, twoBoxes_circles, generator_circles, reflected_circles,
    circles, Nat.zero_add] using close

theorem bridgeCore_usesLabels (bridge : RightBoundary a b)
    {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3)) (gen : allowed (true, 0))
    (uses : bridge.UsesLabels allowed) : (bridgeCore a b bridge).UsesLabels allowed :=
  wrapThreePair_usesLabels (a := a) (b := b) (twoBoxes a b bridge (guoWilliamsF2GeneratorBoundary a b))
    (m2ThreeReflectedBranch a b) reflected_last
    (twoBoxes_usesLabels a b _ _ copy uses (guoWilliamsF2GeneratorBoundary_usesLabels a b gen))
    (reflected_usesLabels a b copy gen)

/-- A supplied symmetric binary bridge, with its literal EQ₃ label
and circle certificate, gives the exact cubic transfer. -/
def transferOfBridge (bridge : RightBoundary a b) (W : Matrix (Fin 2) (Fin 2) K)
    (value : ∀ i j : Fin 2, bridge.sourceValue ![i,j] = W i j)
    (symmetric : ∀ i j : Fin 2, W i j = W j i)
    (circles : bridge.gadget.shape.circles = 0)
    (labels : ∀ {allowed : Bool × ℕ → Prop}, allowed (false, 3) → allowed (true, 0) →
      bridge.UsesLabels allowed) : Transfer a b 3 where
  weight := W
  boundary := bridgeTransferBoundary a b bridge
  symmetric := symmetric
  value := bridgeTransferBoundary_value a b bridge W value symmetric
  vertexEnded := by
    unfold bridgeTransferBoundary
    apply PaletteFormalBoundary.relabelColour_boundaryVertexEnded
    exact (bridgeCore a b bridge).rotate_boundaryVertexEnded (bridgeCore_vertexEnded a b bridge)
  circle_free := by
    unfold bridgeTransferBoundary
    rw [PaletteFormalBoundary.relabelColour_circles, PaletteFormalBoundary.rotate_circles,
      bridgeCore_circles a b bridge circles]
  labels := by
    intro allowed copy gen
    have core := bridgeCore_usesLabels a b bridge (allowed := allowed) copy gen (labels copy gen)
    unfold bridgeTransferBoundary
    exact PaletteFormalBoundary.usesLabels_relabelColour _ (PaletteFormalBoundary.usesLabels_rotate core)

/-- The fourth cubic transfer, built from the generator bridge. -/
def fourthTransfer : Transfer a b 3 :=
  transferOfBridge a b (guoWilliamsF2GeneratorBoundary a b) (guoWilliamsGenerator a b)
    (generator_value a b) (generator_symm a b) (generator_circles a b)
    (fun _ gen => guoWilliamsF2GeneratorBoundary_usesLabels a b gen)

end SymPlGH.Bridge.KowalczykCubic
