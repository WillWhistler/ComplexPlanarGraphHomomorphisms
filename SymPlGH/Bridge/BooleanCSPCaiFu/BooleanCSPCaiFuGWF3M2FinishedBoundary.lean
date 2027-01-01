module

public import SymPlGH.Bridge.Palette.PaletteLabelledOpenBoundary
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryLabelProvenance
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM2DegreeFourGroupedOperator
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2DegreeFourActualBoundary

/-!
# The actual degree-four F₃M₂^j finishers

Each M₂ block consumes the current two right ports and returns two
right ports. The final F₃ block returns a left diagonal boundary.
The equations below track the named physical ports through all joins.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Matrix

variable {K : Type} [Field K]

/-- The three symmetric coordinates of a physical two-port boundary. -/
def guoWilliamsBoundaryCoordinates {palette : Palette K 2} {shore : Bool}
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => shore)) : Fin 3 → K :=
  ![source.sourceValue ![0,0], source.sourceValue ![0,1], source.sourceValue ![1,1]]

private theorem applyLastPair_coordinates {palette : Palette K 2} {inputShore outputShore : Bool}
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore))
    (tensor : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → K)
    (value : ∀ x y u v : Fin 2, block.sourceValue ![x,y,v,u] = tensor ![x,y] ![u,v])
    (symmetric : ∀ u v : Fin 2, source.sourceValue ![u,v] = source.sourceValue ![v,u]) :
    guoWilliamsBoundaryCoordinates (block.applyLastPair source) =
      guoWilliamsPortTransfer tensor *ᵥ guoWilliamsBoundaryCoordinates source := by
  funext port
  fin_cases port <;>
    simp [guoWilliamsBoundaryCoordinates, PaletteFormalBoundary.sourceValue_applyLastPair,
      value, symmetric 1 0, Fin.sum_univ_two, Fin.sum_univ_three, guoWilliamsPortTransfer, guoWilliamsPairBits,
      Matrix.mulVec, dotProduct] <;> ring

private theorem generator_symm (a b : K) (i j : Fin 2) :
    guoWilliamsGenerator a b i j = guoWilliamsGenerator a b j i := by
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsGenerator]

private theorem m2FourGrouped_value_for_applyLastPair (a b : K) (x y u v : Fin 2) :
    (m2FourGrouped a b).sourceValue ![x,y,v,u] = guoWilliamsM2PortTensor 4 a b ![x,y] ![u,v] := by
  rw [m2FourGrouped_value a b y x v u]
  simp only [guoWilliamsM2PortTensor, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [generator_symm a b v u]
  ring

/-- One actual M₂ transfer on a right two-port starter. -/
def guoWilliamsM2FourBoundaryAction (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false) :=
  (m2FourGrouped a b).applyLastPair source

/-- The degree-four `M2` action on a binary boundary contracts it with the `M2` port tensor. -/
theorem guoWilliamsM2FourBoundaryAction_value (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (x y : Fin 2) :
    (guoWilliamsM2FourBoundaryAction a b source).sourceValue ![x,y] =
      ∑ u : Fin 2, ∑ v : Fin 2, source.sourceValue ![u,v] *
        guoWilliamsM2PortTensor 4 a b ![x,y] ![u,v] := by
  rw [guoWilliamsM2FourBoundaryAction, PaletteFormalBoundary.sourceValue_applyLastPair]
  simp_rw [m2FourGrouped_value_for_applyLastPair]

/-- The degree-four `M2` action of a binary boundary is symmetric. -/
theorem guoWilliamsM2FourBoundaryAction_symmetric (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2, source.sourceValue ![u,v] = source.sourceValue ![v,u])
    (x y : Fin 2) :
    (guoWilliamsM2FourBoundaryAction a b source).sourceValue ![x,y] =
      (guoWilliamsM2FourBoundaryAction a b source).sourceValue ![y,x] := by
  simp only [guoWilliamsM2FourBoundaryAction_value]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [symmetric v u]
  simp only [guoWilliamsM2PortTensor, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [generator_symm a b v u]
  ring

/-- In boundary coordinates the degree-four `M2` action is multiplication by `M2`. -/
theorem guoWilliamsM2FourBoundaryAction_coordinates (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2, source.sourceValue ![u,v] = source.sourceValue ![v,u]) :
    guoWilliamsBoundaryCoordinates (guoWilliamsM2FourBoundaryAction a b source) =
      guoWilliamsM2 4 a b *ᵥ guoWilliamsBoundaryCoordinates source := by
  have tensors : guoWilliamsM2PortTensor 4 a b = guoWilliamsM2PhysicalSum 4 a b := by
    funext top bottom
    exact (guoWilliamsM2PhysicalSum_eq 4 a b top bottom).symm
  have action := applyLastPair_coordinates (inputShore := false) (outputShore := false)
    (m2FourGrouped a b) source (guoWilliamsM2PortTensor 4 a b)
    (m2FourGrouped_value_for_applyLastPair a b) symmetric
  rw [tensors, guoWilliamsM2PhysicalSum_degreeFour_matrix] at action
  exact action

def guoWilliamsF3ForPair (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) ![true,true,true,true] :=
  (guoWilliamsF2DegreeFourEq a b).relabelColour (by
    funext i
    fin_cases i <;> rfl)

private theorem guoWilliamsF3ForPair_value (a b : K) (x y v u : Fin 2) :
    (guoWilliamsF3ForPair a b).sourceValue ![x,y,v,u] =
      (guoWilliamsF3PortTensor (K := K)) ![x,y] ![v,u] := by
  rw [guoWilliamsF3ForPair, PaletteFormalBoundary.sourceValue_relabelColour,
    guoWilliamsF2DegreeFourEq_sourceValue]
  fin_cases x <;> fin_cases y <;> fin_cases v <;> fin_cases u <;>
    simp [caiFuCopySignature, guoWilliamsF3PortTensor, funext_iff, Fin.forall_fin_succ]

private theorem guoWilliamsF3PairAction_value (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (x y : Fin 2) :
    ((guoWilliamsF3ForPair a b).applyLastPair source).sourceValue ![x,y] =
      if x = y then source.sourceValue ![x,x] else 0 := by
  rw [PaletteFormalBoundary.sourceValue_applyLastPair]
  simp_rw [guoWilliamsF3ForPair_value]
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_two, guoWilliamsF3PortTensor]

def guoWilliamsM2FourBoundaryPower (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    ℕ → PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)
  | 0 => source
  | n + 1 => guoWilliamsM2FourBoundaryAction a b (guoWilliamsM2FourBoundaryPower a b source n)

private theorem guoWilliamsM2FourBoundaryPower_exact (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2, source.sourceValue ![u,v] = source.sourceValue ![v,u])
    (n : ℕ) :
    let result := guoWilliamsM2FourBoundaryPower a b source n
    (∀ u v : Fin 2, result.sourceValue ![u,v] = result.sourceValue ![v,u]) ∧
    guoWilliamsBoundaryCoordinates result =
      guoWilliamsM2 4 a b ^ n *ᵥ guoWilliamsBoundaryCoordinates source := by
  induction n with
  | zero => simpa only [guoWilliamsM2FourBoundaryPower, pow_zero, Matrix.one_mulVec] using
      And.intro symmetric (rfl : guoWilliamsBoundaryCoordinates source = guoWilliamsBoundaryCoordinates source)
  | succ n ih =>
      obtain ⟨hsym, coordinates⟩ := ih
      let current := guoWilliamsM2FourBoundaryPower a b source n
      change (∀ u v : Fin 2, (guoWilliamsM2FourBoundaryAction a b current).sourceValue ![u,v] =
          (guoWilliamsM2FourBoundaryAction a b current).sourceValue ![v,u]) ∧ _
      refine ⟨guoWilliamsM2FourBoundaryAction_symmetric a b current hsym, ?_⟩
      rw [guoWilliamsM2FourBoundaryPower, guoWilliamsM2FourBoundaryAction_coordinates a b current hsym,
        coordinates, Matrix.mulVec_mulVec, pow_succ']

/-- The actual three even-degree finishers. The final two ports
have the left shore and no mixed-colour entries. -/
def guoWilliamsF3M2FinishedBoundary (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) :=
  (guoWilliamsF3ForPair a b).applyLastPair (guoWilliamsM2FourBoundaryPower a b source label.val)

/-- The generator boundary uses only the generator label. -/
theorem guoWilliamsF2GeneratorBoundary_usesLabels (a b : K)
    {allowed : Bool × ℕ → Prop} (generator : allowed (true, 0)) :
    (guoWilliamsF2GeneratorBoundary a b).UsesLabels allowed := by
  unfold guoWilliamsF2GeneratorBoundary
  exact PaletteFormalBoundary.usesLabels_corolla _ _ _ _ generator

/-- The degree-four equality corolla uses only the `EQ₄` label. -/
theorem guoWilliamsF2DegreeFourEq_usesLabels (a b : K)
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4)) :
    (guoWilliamsF2DegreeFourEq a b).UsesLabels allowed := by
  unfold guoWilliamsF2DegreeFourEq
  exact PaletteFormalBoundary.usesLabels_corolla _ _ _ _ eqFour

/-- The degree-four boundary uses only allowed labels. -/
theorem guoWilliamsF2DegreeFourActualBoundary_usesLabels (a b : K)
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4))
    (generator : allowed (true, 0)) :
    (guoWilliamsF2DegreeFourActualBoundary a b).UsesLabels allowed := by
  have eq := guoWilliamsF2DegreeFourEq_usesLabels a b eqFour
  have gen := guoWilliamsF2GeneratorBoundary_usesLabels a b generator
  have branches := PaletteFormalBoundary.usesLabels_attachTwoPortAtLast
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtLast eq gen (by decide)) gen (by decide)
  unfold guoWilliamsF2DegreeFourActualBoundary guoWilliamsF2DegreeFourClosedSecond
    guoWilliamsF2DegreeFourClosedFirst guoWilliamsF2DegreeFourPair
  apply PaletteFormalBoundary.usesLabels_relabelColour
  apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
  apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
  exact PaletteFormalBoundary.usesLabels_juxtapose branches eq

/-- The grouped degree-four gadget uses only allowed labels. -/
theorem m2FourGrouped_usesLabels (a b : K)
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4))
    (generator : allowed (true, 0)) :
    (m2FourGrouped a b).UsesLabels allowed := by
  have eq := guoWilliamsF2DegreeFourEq_usesLabels a b eqFour
  have gen := guoWilliamsF2GeneratorBoundary_usesLabels a b generator
  have branch := PaletteFormalBoundary.usesLabels_attachTwoPortAtLast eq gen (by decide)
  have path := PaletteFormalBoundary.usesLabels_attachTwoPortAtLast
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtLast branch gen (by decide)) gen (by decide)
  have reflected : (m2FourReflectedBranch a b).UsesLabels allowed := by
    unfold m2FourReflectedBranch
    exact PaletteFormalBoundary.usesLabels_relabelColour _ (PaletteFormalBoundary.usesLabels_rotate
      (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst eq gen (by decide)))
  unfold m2FourGrouped m2FourGroupedRaw m2FourGroupedFirst m2FourGroupedPair
  refine PaletteFormalBoundary.usesLabels_relabelColour _ (PaletteFormalBoundary.usesLabels_rotate ?_)
  apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
  apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
  exact PaletteFormalBoundary.usesLabels_juxtapose path reflected

/-- The actual finisher uses the starter's labels, EQ₄ and the generator. -/
theorem guoWilliamsF3M2FinishedBoundary_usesLabels (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4))
    (generator : allowed (true, 0)) (uses : source.UsesLabels allowed) :
    (guoWilliamsF3M2FinishedBoundary a b label source).UsesLabels allowed := by
  have powerUses (n : ℕ) : (guoWilliamsM2FourBoundaryPower a b source n).UsesLabels allowed := by
    induction n with
    | zero => exact uses
    | succ n ih =>
        exact PaletteFormalBoundary.usesLabels_applyLastPair
          (m2FourGrouped_usesLabels a b eqFour generator) ih
  unfold guoWilliamsF3M2FinishedBoundary guoWilliamsF3ForPair
  exact PaletteFormalBoundary.usesLabels_applyLastPair
    (PaletteFormalBoundary.usesLabels_relabelColour _ (guoWilliamsF2DegreeFourEq_usesLabels a b eqFour))
    (powerUses label.val)

/-- For a symmetric source, the finished `F3`–`M2` boundary is the diagonal whose entries are the
    first two coordinates of the three-finisher family applied to the source's boundary
    coordinates. -/
theorem guoWilliamsF3M2FinishedBoundary_value (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2, source.sourceValue ![u,v] = source.sourceValue ![v,u])
    (x y : Fin 2) :
    let coords := (guoWilliamsThreeFinisherFamily guoWilliamsF3DegreeFour
      (guoWilliamsM2 4 a b) label) *ᵥ guoWilliamsBoundaryCoordinates source
    (guoWilliamsF3M2FinishedBoundary a b label source).sourceValue ![x,y] =
      guoWilliamsDiagonal (coords 0) (coords 1) x y := by
  dsimp only
  rw [guoWilliamsF3M2FinishedBoundary, guoWilliamsF3PairAction_value]
  let current := guoWilliamsM2FourBoundaryPower a b source label.val
  let F : Matrix (Fin 2) (Fin 3) K := guoWilliamsF3DegreeFour
  let M : Matrix (Fin 3) (Fin 3) K := guoWilliamsM2 4 a b
  let mul := @HMul.hMul (Matrix (Fin 2) (Fin 3) K) (Matrix (Fin 3) (Fin 3) K)
    (Matrix (Fin 2) (Fin 3) K) Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
  have matrices : guoWilliamsThreeFinisherFamily F M label = mul F (M ^ label.val) := by
    fin_cases label
    · change F = mul F (M ^ 0)
      exact (Matrix.mul_one F).symm
    · change mul F M = mul F (M ^ 1)
      rw [pow_one]
    · change mul (mul F M) M = mul F (M ^ 2)
      rw [pow_two]
      exact Matrix.mul_assoc F M M
  have vectors : (guoWilliamsThreeFinisherFamily guoWilliamsF3DegreeFour
      (guoWilliamsM2 4 a b) label) *ᵥ guoWilliamsBoundaryCoordinates source =
      guoWilliamsF3DegreeFour *ᵥ guoWilliamsBoundaryCoordinates current := by
    change (guoWilliamsThreeFinisherFamily F M label) *ᵥ guoWilliamsBoundaryCoordinates source =
      F *ᵥ guoWilliamsBoundaryCoordinates current
    rw [matrices]
    exact (Matrix.mulVec_mulVec (guoWilliamsBoundaryCoordinates source) F (M ^ label.val)).symm.trans
      (congrArg (fun coords => F *ᵥ coords)
        (guoWilliamsM2FourBoundaryPower_exact a b source symmetric label.val).2.symm)
  rw [vectors]
  change (if x = y then current.sourceValue ![x,x] else 0) = _
  fin_cases x <;> fin_cases y <;>
    simp [guoWilliamsF3DegreeFour, guoWilliamsBoundaryCoordinates, guoWilliamsDiagonal,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]


open SymPlGH.Diagram.HalfEdge

private abbrev CircleFreeVertexBoundary {palette : Palette K 2} {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) : Prop :=
  diagram.gadget.shape.BoundaryVertexEnded ∧ diagram.gadget.shape.circles = 0

private theorem relabel_circleFreeVertexBoundary
    {palette : Palette K 2} {n : ℕ} {old new : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette old) (colour : old = new)
    (safe : CircleFreeVertexBoundary diagram) : CircleFreeVertexBoundary (diagram.relabelColour colour) :=
  ⟨diagram.relabelColour_boundaryVertexEnded colour safe.1,
    (diagram.relabelColour_circles colour).trans safe.2⟩

private theorem juxtapose_circleFreeVertexBoundary
    {palette : Palette K 2} {m n : ℕ} {left : Fin m → Bool} {right : Fin n → Bool}
    (first : PaletteFormalBoundary palette left) (second : PaletteFormalBoundary palette right)
    (firstSafe : CircleFreeVertexBoundary first) (secondSafe : CircleFreeVertexBoundary second) :
    CircleFreeVertexBoundary (first.juxtapose second) :=
  ⟨first.juxtapose_boundaryVertexEnded second firstSafe.1 secondSafe.1, by
    rw [PaletteFormalBoundary.juxtapose_circles, firstSafe.2, secondSafe.2]⟩

private theorem close_circleFreeVertexBoundary
    {palette : Palette K 2} {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) (first second third : Fin n)
    (different : first ≠ second) (thirdFirst : third ≠ first) (thirdSecond : third ≠ second)
    (beforeFirst : (finRotate n).symm first = third) (beforeSecond : (finRotate n).symm second = first)
    (colour : word first ≠ word second) (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary
      (diagram.closeAdjacentCanonical first second third different thirdFirst thirdSecond
        beforeFirst beforeSecond colour) :=
  ⟨diagram.closeAdjacentCanonical_boundaryVertexEnded first second third different thirdFirst thirdSecond
      beforeFirst beforeSecond colour safe.1,
    (diagram.closeAdjacentCanonical_circles_of_boundaryVertexEnded first second third different
      thirdFirst thirdSecond beforeFirst beforeSecond colour safe.1).trans safe.2⟩

private theorem rotate_circleFreeVertexBoundary
    {palette : Palette K 2} {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) (safe : CircleFreeVertexBoundary diagram) :
    CircleFreeVertexBoundary diagram.rotate :=
  ⟨diagram.rotate_boundaryVertexEnded safe.1, diagram.rotate_circles.trans safe.2⟩

private theorem attachLast_circleFreeVertexBoundary
    {palette : Palette K 2} {n : ℕ} {left : Fin (n + 1) → Bool} {right : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette left) (box : PaletteFormalBoundary palette right)
    (colour : left (Fin.last n) ≠ right 0)
    (hostSafe : CircleFreeVertexBoundary host) (boxSafe : CircleFreeVertexBoundary box) :
    CircleFreeVertexBoundary (host.attachTwoPortAtLast box colour) := by
  have safe : CircleFreeVertexBoundary (host.attachTwoPortAtLastRaw box colour) := by
    unfold PaletteFormalBoundary.attachTwoPortAtLastRaw
    apply rotate_circleFreeVertexBoundary
    apply close_circleFreeVertexBoundary
    exact juxtapose_circleFreeVertexBoundary host box hostSafe boxSafe
  unfold PaletteFormalBoundary.attachTwoPortAtLast
  constructor
  · exact (host.attachTwoPortAtLastRaw box colour).gadget.castPortCount_boundaryVertexEnded
      (by omega) safe.1
  · rw [PaletteFormalBoundary.castPortCount_circles]
    exact safe.2

private theorem attachFirst_circleFreeVertexBoundary
    {palette : Palette K 2} {n : ℕ} {left : Fin (n + 1) → Bool} {right : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette left) (box : PaletteFormalBoundary palette right)
    (colour : left 0 ≠ right 0)
    (hostSafe : CircleFreeVertexBoundary host) (boxSafe : CircleFreeVertexBoundary box) :
    CircleFreeVertexBoundary (host.attachTwoPortAtFirst box colour) := by
  have turned : CircleFreeVertexBoundary host.rotateBack :=
    ⟨host.gadget.relabel_boundaryVertexEnded (finRotate (n + 1)).symm hostSafe.1, hostSafe.2⟩
  unfold PaletteFormalBoundary.attachTwoPortAtFirst
  apply relabel_circleFreeVertexBoundary
  exact attachLast_circleFreeVertexBoundary host.rotateBack box _ turned boxSafe

private theorem eqFour_circleFreeVertexBoundary (a b : K) :
    CircleFreeVertexBoundary (guoWilliamsF2DegreeFourEq a b) :=
  ⟨(guoWilliamsF2DegreeFourEq a b).uniform_boundaryVertexEnded,
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _⟩

private theorem generator_circleFreeVertexBoundary (a b : K) :
    CircleFreeVertexBoundary (guoWilliamsF2GeneratorBoundary a b) :=
  ⟨(guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded,
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _⟩

private theorem m2FourGrouped_circleFreeVertexBoundary (a b : K) :
    CircleFreeVertexBoundary (m2FourGrouped a b) := by
  have branch : CircleFreeVertexBoundary (guoWilliamsM2DegreeFourBranch a b) :=
    attachLast_circleFreeVertexBoundary _ _ _ (eqFour_circleFreeVertexBoundary a b)
      (generator_circleFreeVertexBoundary a b)
  have first : CircleFreeVertexBoundary (guoWilliamsM2DegreeFourPathOne a b) :=
    attachLast_circleFreeVertexBoundary _ _ _ branch (generator_circleFreeVertexBoundary a b)
  have second : CircleFreeVertexBoundary (guoWilliamsM2DegreeFourPathTwo a b) :=
    attachLast_circleFreeVertexBoundary _ _ _ first (generator_circleFreeVertexBoundary a b)
  have reflected : CircleFreeVertexBoundary (m2FourReflectedBranch a b) := by
    unfold m2FourReflectedBranch
    apply relabel_circleFreeVertexBoundary
    apply rotate_circleFreeVertexBoundary
    exact attachFirst_circleFreeVertexBoundary _ _ _ (eqFour_circleFreeVertexBoundary a b)
      (generator_circleFreeVertexBoundary a b)
  unfold m2FourGrouped m2FourGroupedRaw m2FourGroupedFirst m2FourGroupedPair
  apply relabel_circleFreeVertexBoundary
  apply rotate_circleFreeVertexBoundary
  apply close_circleFreeVertexBoundary
  apply close_circleFreeVertexBoundary
  exact juxtapose_circleFreeVertexBoundary _ _ second reflected

/-- Every boundary point of the grouped degree-four gadget ends at a vertex. -/
theorem m2FourGrouped_boundaryVertexEnded (a b : K) :
    (m2FourGrouped a b).gadget.shape.BoundaryVertexEnded :=
  (m2FourGrouped_circleFreeVertexBoundary a b).1

/-- The grouped degree-four gadget has no closed circles. -/
theorem m2FourGrouped_circles (a b : K) :
    (m2FourGrouped a b).gadget.shape.circles = 0 :=
  (m2FourGrouped_circleFreeVertexBoundary a b).2

/-- Finishing a circle-free right starter creates no free circles.
Every glued port ends at an actual vertex. -/
theorem guoWilliamsF3M2FinishedBoundary_circles (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (circle_free : source.gadget.shape.circles = 0) :
    (guoWilliamsF3M2FinishedBoundary a b label source).gadget.shape.circles = 0 := by
  have M := m2FourGrouped_circleFreeVertexBoundary a b
  have powered (power : ℕ) : (guoWilliamsM2FourBoundaryPower a b source power).gadget.shape.circles = 0 := by
    induction power with
    | zero => exact circle_free
    | succ i ih =>
      change ((m2FourGrouped a b).applyLastPair
        (guoWilliamsM2FourBoundaryPower a b source i)).gadget.shape.circles = 0
      rw [PaletteFormalBoundary.applyLastPair_circles _ _ M.1, ih, M.2]
  have F : CircleFreeVertexBoundary (guoWilliamsF3ForPair a b) :=
    relabel_circleFreeVertexBoundary _ _ (eqFour_circleFreeVertexBoundary a b)
  unfold guoWilliamsF3M2FinishedBoundary
  rw [PaletteFormalBoundary.applyLastPair_circles _ _ F.1, powered, F.2]

open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

abbrev BooleanCSPCaiFuGWF3M2FinishedBoundary.RightCode (a b : K) :=
  PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)
open BooleanCSPCaiFuGWF3M2FinishedBoundary

abbrev BooleanCSPCaiFuGWF3M2FinishedBoundary.LeftCode (a b : K) :=
  PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

abbrev BooleanCSPCaiFuGWF3M2FinishedBoundary.rightBits (a b : K) : BitEncoding (RightCode a b) :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)

abbrev BooleanCSPCaiFuGWF3M2FinishedBoundary.leftBits (a b : K) : BitEncoding (LeftCode a b) :=
  paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

def m2FourActionProgram (a b : K) :
    Program (RightCode a b) (RightCode a b) (rightBits a b) (rightBits a b) :=
  let palette := guoWilliamsF2Palette a b
  let fixedBlock := PaletteLabelledOpenBoundary.ofBoundary (m2FourGrouped a b)
  let blockBits := paletteLabelledOpenBoundaryEncoding palette ![false,false,true,true]
  (PaletteLabelledOpenBoundary.applyLastPairProgram palette false false).comp
    ((Program.identity (rightBits a b)).fanout (constant (rightBits a b) blockBits fixedBlock))

private theorem m2FourActionProgram_exact (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    (m2FourActionProgram a b).run (PaletteLabelledOpenBoundary.ofBoundary source) =
      PaletteLabelledOpenBoundary.ofBoundary (guoWilliamsM2FourBoundaryAction a b source) :=
  PaletteLabelledOpenBoundary.applyLastPairProgram_ofBoundary source (m2FourGrouped a b)

def f3ActionProgram (a b : K) :
    Program (RightCode a b) (LeftCode a b) (rightBits a b) (leftBits a b) :=
  let palette := guoWilliamsF2Palette a b
  let fixedBlock := PaletteLabelledOpenBoundary.ofBoundary (guoWilliamsF3ForPair a b)
  let blockBits := paletteLabelledOpenBoundaryEncoding palette ![true,true,true,true]
  (PaletteLabelledOpenBoundary.applyLastPairProgram palette false true).comp
    ((Program.identity (rightBits a b)).fanout (constant (rightBits a b) blockBits fixedBlock))

private theorem f3ActionProgram_exact (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    (f3ActionProgram a b).run (PaletteLabelledOpenBoundary.ofBoundary source) =
      PaletteLabelledOpenBoundary.ofBoundary ((guoWilliamsF3ForPair a b).applyLastPair source) :=
  PaletteLabelledOpenBoundary.applyLastPairProgram_ofBoundary source (guoWilliamsF3ForPair a b)

def finisherListProgram (a b : K) :
    Program (RightCode a b) (List (LeftCode a b)) (rightBits a b) (listBitEncoding (leftBits a b)) :=
  let F := f3ActionProgram a b
  let M := m2FourActionProgram a b
  listFixedPrograms (rightBits a b) (leftBits a b) [F, F.comp M, F.comp (M.comp M)]

/-- Apply one of the three fixed finishers to a supplied literal
right-boundary code, returning the actual labelled left boundary. -/
def guoWilliamsF3M2FinisherProgram (a b : K) :
    Program (ℕ × RightCode a b) (LeftCode a b)
      (prodBitEncoding natBitEncoding (rightBits a b)) (leftBits a b) :=
  let source := guoWilliamsF2GeneratorBoundary a b
  let fallback := PaletteLabelledOpenBoundary.ofBoundary (guoWilliamsF3M2FinishedBoundary a b 0 source)
  let label := projectFirst natBitEncoding (rightBits a b)
  let code := projectSecond natBitEncoding (rightBits a b)
  (selectFramedListGetD (leftBits a b) fallback).comp
    (label.fanout ((finisherListProgram a b).comp code))

/-- The paid finisher preserves the complete code of the geometric
composition, with literal labels and the same boundary order. -/
theorem guoWilliamsF3M2FinisherProgram_exact (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    (guoWilliamsF3M2FinisherProgram a b).run (label.val, PaletteLabelledOpenBoundary.ofBoundary source) =
      PaletteLabelledOpenBoundary.ofBoundary (guoWilliamsF3M2FinishedBoundary a b label source) := by
  unfold guoWilliamsF3M2FinisherProgram finisherListProgram
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, listFixedPrograms_run, List.map_cons, List.map_nil,
    m2FourActionProgram_exact, f3ActionProgram_exact]
  fin_cases label <;> rfl

end

end SymPlGH.Bridge
