module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM1ActualBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF3M2FinishedBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM1PortTensor
/-!
# Actual F₂ M₁^j diagonal finishers at degrees three and four

The grouped M₁ operator consumes a right two-port boundary and returns
another right two-port boundary. The F₂ cap then consumes that boundary
and returns the ordered left diagonal. All joins use the checked planar
two-port pair action, retaining the exact palette and port order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Matrix

variable {K : Type} [Field K]

private theorem m1FourGrouped_value_for_applyLastPair (a b : K)
    (x y u v : Fin 2) :
    (guoWilliamsM1FourGrouped a b).sourceValue ![x,y,v,u] =
      guoWilliamsM1PortTensor 4 a b ![x,y] ![u,v] := by
  have h := guoWilliamsM1FourGrouped_value a b ![y,x] ![v,u]
  simpa [guoWilliamsM1PortTensor, mul_comm] using h

/-- The action of the degree-three `M₁` on a two-port boundary. -/
def guoWilliamsM1ThreeBoundaryAction (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false) :=
  (guoWilliamsM1ThreeGrouped a b).applyLastPair source

/-- The action of the degree-four `M₁` on a two-port boundary. -/
def guoWilliamsM1FourBoundaryAction (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false) :=
  (guoWilliamsM1FourGrouped a b).applyLastPair source

/-- The degree-four `M1` action on a binary boundary contracts it with the `M1` port tensor. -/
theorem guoWilliamsM1FourBoundaryAction_value (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (x y : Fin 2) :
    (guoWilliamsM1FourBoundaryAction a b source).sourceValue ![x,y] =
      ∑ u : Fin 2, ∑ v : Fin 2, source.sourceValue ![u,v] *
        guoWilliamsM1PortTensor 4 a b ![x,y] ![u,v] := by
  rw [guoWilliamsM1FourBoundaryAction, PaletteFormalBoundary.sourceValue_applyLastPair]
  simp_rw [m1FourGrouped_value_for_applyLastPair]

private theorem m1PortTensor_swap (k : ℕ) (a b : K)
    (x y u v : Fin 2) :
    guoWilliamsM1PortTensor k a b ![x,y] ![u,v] =
      guoWilliamsM1PortTensor k a b ![y,x] ![v,u] := by
  simp [guoWilliamsM1PortTensor, mul_comm]

private theorem m1Action_symmetric_of_value (k : ℕ) (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (result : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (hvalue : ∀ x y : Fin 2,
      result.sourceValue ![x,y] =
        ∑ u : Fin 2, ∑ v : Fin 2, source.sourceValue ![u,v] *
          guoWilliamsM1PortTensor k a b ![x,y] ![u,v])
    (symmetric : ∀ u v : Fin 2,
      source.sourceValue ![u,v] = source.sourceValue ![v,u])
    (x y : Fin 2) : result.sourceValue ![x,y] = result.sourceValue ![y,x] := by
  simp only [hvalue]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [symmetric v u]
  rw [m1PortTensor_swap k a b y x v u]

/-- The degree-four `M1` action of a binary boundary is symmetric. -/
theorem guoWilliamsM1FourBoundaryAction_symmetric (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2,
      source.sourceValue ![u,v] = source.sourceValue ![v,u])
    (x y : Fin 2) :
    (guoWilliamsM1FourBoundaryAction a b source).sourceValue ![x,y] =
      (guoWilliamsM1FourBoundaryAction a b source).sourceValue ![y,x] :=
  m1Action_symmetric_of_value 4 a b source _
    (guoWilliamsM1FourBoundaryAction_value a b source) symmetric x y

private theorem m1_applyLastPair_coordinates
    {palette : Palette K 2} {inputShore outputShore : Bool}
    (block : PaletteFormalBoundary palette
      ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore))
    (tensor : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → K)
    (value : ∀ x y u v : Fin 2,
      block.sourceValue ![x,y,v,u] = tensor ![x,y] ![u,v])
    (symmetric : ∀ u v : Fin 2,
      source.sourceValue ![u,v] = source.sourceValue ![v,u]) :
    guoWilliamsBoundaryCoordinates (block.applyLastPair source) =
      guoWilliamsPortTransfer tensor *ᵥ guoWilliamsBoundaryCoordinates source := by
  funext port
  fin_cases port <;>
    simp [guoWilliamsBoundaryCoordinates, PaletteFormalBoundary.sourceValue_applyLastPair,
      value, symmetric 1 0, Fin.sum_univ_two, Fin.sum_univ_three, guoWilliamsPortTransfer,
      guoWilliamsPairBits, Matrix.mulVec, dotProduct] <;> ring

/-- In boundary coordinates the degree-four `M1` action is multiplication by `M1`. -/
theorem guoWilliamsM1FourBoundaryAction_coordinates (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2,
      source.sourceValue ![u,v] = source.sourceValue ![v,u]) :
    guoWilliamsBoundaryCoordinates (guoWilliamsM1FourBoundaryAction a b source) =
      guoWilliamsM1 4 a b *ᵥ guoWilliamsBoundaryCoordinates source := by
  have action := m1_applyLastPair_coordinates
    (inputShore := false) (outputShore := false)
    (guoWilliamsM1FourGrouped a b)
    source (guoWilliamsM1PortTensor 4 a b)
    (m1FourGrouped_value_for_applyLastPair a b) symmetric
  rw [guoWilliamsM1PortTensor_degreeFour_matrix] at action
  exact action

/-- Degree-three `F₂` with all four ports on the left. -/
def guoWilliamsF2ThreeForPair (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) ![true,true,true,true] :=
  (guoWilliamsF2ActualBoundary a b).relabelColour (by
    funext i
    fin_cases i <;> rfl)

/-- Degree-four `F₂` with all four ports on the left. -/
def guoWilliamsF2FourForPair (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) ![true,true,true,true] :=
  (guoWilliamsF2DegreeFourActualBoundary a b).relabelColour (by
    funext i
    fin_cases i <;> rfl)

/-- The degree-three `F2` pair gadget has the values of the `F2` port tensor. -/
theorem guoWilliamsF2ThreeForPair_value (a b : K)
    (x y v u : Fin 2) :
    (guoWilliamsF2ThreeForPair a b).sourceValue ![x,y,v,u] =
      guoWilliamsF2PortTensor 3 a b ![x,y] ![v,u] := by
  rw [guoWilliamsF2ThreeForPair, PaletteFormalBoundary.sourceValue_relabelColour]
  exact guoWilliamsF2ActualBoundary_value a b x y v u

/-- The degree-four `F2` pair gadget has the values of the `F2` port tensor. -/
theorem guoWilliamsF2FourForPair_value (a b : K)
    (x y v u : Fin 2) :
    (guoWilliamsF2FourForPair a b).sourceValue ![x,y,v,u] =
      guoWilliamsF2PortTensor 4 a b ![x,y] ![v,u] := by
  rw [guoWilliamsF2FourForPair, PaletteFormalBoundary.sourceValue_relabelColour]
  exact guoWilliamsF2DegreeFourActualBoundary_value a b x y v u

/-- The action of degree-three `F₂` on a two-port boundary. -/
def guoWilliamsF2ThreeBoundaryAction (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) :=
  (guoWilliamsF2ThreeForPair a b).applyLastPair source

/-- The action of degree-four `F₂` on a two-port boundary. -/
def guoWilliamsF2FourBoundaryAction (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) :=
  (guoWilliamsF2FourForPair a b).applyLastPair source

/-- The ternary boundary action is the diagonal whose entries are the first two coordinates of
    `guoWilliamsF2 3 a b` applied to the source's boundary coordinates. -/
theorem guoWilliamsF2ThreeBoundaryAction_value (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (x y : Fin 2) :
    let coords := guoWilliamsF2 3 a b *ᵥ guoWilliamsBoundaryCoordinates source
    (guoWilliamsF2ThreeBoundaryAction a b source).sourceValue ![x,y] =
      guoWilliamsDiagonal (coords 0) (coords 1) x y := by
  dsimp only
  rw [guoWilliamsF2ThreeBoundaryAction,
    PaletteFormalBoundary.sourceValue_applyLastPair]
  simp_rw [guoWilliamsF2ThreeForPair_value]
  fin_cases x <;> fin_cases y <;>
    simp [guoWilliamsF2PortTensor, guoWilliamsF2,
      guoWilliamsBoundaryCoordinates, guoWilliamsDiagonal,
      guoWilliamsGenerator, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-- The degree-four `F2` action on a binary boundary takes the value at `(x, y)` of the diagonal of
    the two coordinates of `F2` applied to the boundary coordinates. -/
theorem guoWilliamsF2FourBoundaryAction_value (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (x y : Fin 2) :
    let coords := guoWilliamsF2 4 a b *ᵥ guoWilliamsBoundaryCoordinates source
    (guoWilliamsF2FourBoundaryAction a b source).sourceValue ![x,y] =
      guoWilliamsDiagonal (coords 0) (coords 1) x y := by
  dsimp only
  rw [guoWilliamsF2FourBoundaryAction,
    PaletteFormalBoundary.sourceValue_applyLastPair]
  simp_rw [guoWilliamsF2FourForPair_value]
  fin_cases x <;> fin_cases y <;>
    simp [guoWilliamsF2PortTensor, guoWilliamsF2,
      guoWilliamsBoundaryCoordinates, guoWilliamsDiagonal,
      guoWilliamsGenerator, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-- The `j`-fold iterate of a boundary action. -/
def guoWilliamsM1BoundaryPower {palette : Palette K 2}
    (step : PaletteFormalBoundary palette (fun _ : Fin 2 => false) →
      PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    ℕ → PaletteFormalBoundary palette (fun _ : Fin 2 => false)
  | 0 => source
  | n + 1 => step (guoWilliamsM1BoundaryPower step source n)

/-- The value of an iterated boundary step is the matrix power. -/
theorem guoWilliamsM1BoundaryPower_exact {palette : Palette K 2}
    (step : PaletteFormalBoundary palette (fun _ : Fin 2 => false) →
      PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (M : Matrix (Fin 3) (Fin 3) K)
    (hsym : ∀ current : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      (∀ u v : Fin 2, current.sourceValue ![u,v] = current.sourceValue ![v,u]) →
      ∀ u v : Fin 2, (step current).sourceValue ![u,v] =
        (step current).sourceValue ![v,u])
    (hcoords : ∀ current : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      (∀ u v : Fin 2, current.sourceValue ![u,v] = current.sourceValue ![v,u]) →
      guoWilliamsBoundaryCoordinates (step current) =
        M *ᵥ guoWilliamsBoundaryCoordinates current)
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2, source.sourceValue ![u,v] = source.sourceValue ![v,u])
    (n : ℕ) :
    let result := guoWilliamsM1BoundaryPower step source n
    (∀ u v : Fin 2, result.sourceValue ![u,v] = result.sourceValue ![v,u]) ∧
      guoWilliamsBoundaryCoordinates result =
        M ^ n *ᵥ guoWilliamsBoundaryCoordinates source := by
  induction n with
  | zero =>
      simpa only [guoWilliamsM1BoundaryPower, pow_zero, Matrix.one_mulVec]
        using And.intro symmetric
          (rfl : guoWilliamsBoundaryCoordinates source =
            guoWilliamsBoundaryCoordinates source)
  | succ n ih =>
      obtain ⟨hcurrent, coordinates⟩ := ih
      let current := guoWilliamsM1BoundaryPower step source n
      change (∀ u v : Fin 2, (step current).sourceValue ![u,v] =
          (step current).sourceValue ![v,u]) ∧ _
      refine ⟨hsym current hcurrent, ?_⟩
      rw [guoWilliamsM1BoundaryPower, hcoords current hcurrent,
        coordinates, Matrix.mulVec_mulVec, pow_succ']

private theorem guoWilliamsThreeFinisherFamily_eq_mul
    (F : Matrix (Fin 2) (Fin 3) K)
    (M : Matrix (Fin 3) (Fin 3) K)
    (label : Fin 3) :
    guoWilliamsThreeFinisherFamily F M label = F * M ^ label.val := by
  fin_cases label
  · change F = F * M ^ 0
    exact (Matrix.mul_one F).symm
  · change F * M = F * M ^ 1
    rw [pow_one]
  · change (F * M) * M = F * M ^ 2
    rw [pow_two]
    exact Matrix.mul_assoc F M M

/-- The degree-three finisher `F₂ M₁^j` applied to a boundary. -/
def guoWilliamsF2M1ThreeFinishedBoundary (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) :=
  guoWilliamsF2ThreeBoundaryAction a b
    (guoWilliamsM1BoundaryPower (guoWilliamsM1ThreeBoundaryAction a b)
      source label.val)

/-- The degree-four finisher `F₂ M₁^j` applied to a boundary. -/
def guoWilliamsF2M1FourFinishedBoundary (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) :=
  guoWilliamsF2FourBoundaryAction a b
    (guoWilliamsM1BoundaryPower (guoWilliamsM1FourBoundaryAction a b)
      source label.val)

/-- The finished degree-four boundary uses only allowed labels. -/
theorem guoWilliamsF2M1FourFinishedBoundary_usesLabels (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4))
    (generator : allowed (true, 0)) (uses : source.UsesLabels allowed) :
    (guoWilliamsF2M1FourFinishedBoundary a b label source).UsesLabels allowed := by
  have f2 := guoWilliamsF2DegreeFourActualBoundary_usesLabels a b eqFour generator
  have gen := guoWilliamsF2GeneratorBoundary_usesLabels a b generator
  have half : (guoWilliamsM1FourHalf a b).UsesLabels allowed := by
    unfold guoWilliamsM1FourHalf guoWilliamsM1Half guoWilliamsM1HalfRaw
      guoWilliamsM1HalfFirstClosed guoWilliamsM1HalfAttached
    apply PaletteFormalBoundary.usesLabels_relabelColour
    apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
    apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
    exact PaletteFormalBoundary.usesLabels_juxtapose
      (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst f2 gen (by decide)) gen
  have group : (guoWilliamsM1FourGrouped a b).UsesLabels allowed := by
    unfold guoWilliamsM1FourGrouped guoWilliamsM1Grouped
    exact PaletteFormalBoundary.usesLabels_relabelColour _
      (PaletteFormalBoundary.usesLabels_rotate (PaletteFormalBoundary.usesLabels_juxtapose
        half (PaletteFormalBoundary.usesLabels_rotate half)))
  have powerUses (n : ℕ) : (guoWilliamsM1BoundaryPower
      (guoWilliamsM1FourBoundaryAction a b) source n).UsesLabels allowed := by
    induction n with
    | zero => exact uses
    | succ _ ih => exact PaletteFormalBoundary.usesLabels_applyLastPair group ih
  unfold guoWilliamsF2M1FourFinishedBoundary guoWilliamsF2FourBoundaryAction guoWilliamsF2FourForPair
  exact PaletteFormalBoundary.usesLabels_applyLastPair
    (PaletteFormalBoundary.usesLabels_relabelColour _ f2) (powerUses label.val)

/-- For a symmetric source, the finished degree-four boundary is the diagonal whose entries are the
    first two coordinates of the three-finisher family applied to the source's boundary
    coordinates. -/
theorem guoWilliamsF2M1FourFinishedBoundary_value (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2,
      source.sourceValue ![u,v] = source.sourceValue ![v,u])
    (x y : Fin 2) :
    let coords := (guoWilliamsThreeFinisherFamily (guoWilliamsF2 4 a b)
      (guoWilliamsM1 4 a b) label) *ᵥ guoWilliamsBoundaryCoordinates source
    (guoWilliamsF2M1FourFinishedBoundary a b label source).sourceValue ![x,y] =
      guoWilliamsDiagonal (coords 0) (coords 1) x y := by
  dsimp only
  let current := guoWilliamsM1BoundaryPower
    (guoWilliamsM1FourBoundaryAction a b) source label.val
  have hpower := guoWilliamsM1BoundaryPower_exact
    (guoWilliamsM1FourBoundaryAction a b) (guoWilliamsM1 4 a b)
    (guoWilliamsM1FourBoundaryAction_symmetric a b)
    (guoWilliamsM1FourBoundaryAction_coordinates a b)
    source symmetric label.val
  have hvec :
      (guoWilliamsThreeFinisherFamily (guoWilliamsF2 4 a b)
        (guoWilliamsM1 4 a b) label) *ᵥ guoWilliamsBoundaryCoordinates source =
      (guoWilliamsF2 4 a b) *ᵥ guoWilliamsBoundaryCoordinates current := by
    rw [guoWilliamsThreeFinisherFamily_eq_mul]
    exact (Matrix.mulVec_mulVec (guoWilliamsBoundaryCoordinates source)
      (guoWilliamsF2 4 a b) ((guoWilliamsM1 4 a b) ^ label.val)).symm.trans
      (congrArg (fun coords => (guoWilliamsF2 4 a b) *ᵥ coords) hpower.2.symm)
  rw [guoWilliamsF2M1FourFinishedBoundary,
    guoWilliamsF2FourBoundaryAction_value]
  exact congrArg (fun coords => guoWilliamsDiagonal (coords 0) (coords 1) x y)
    hvec.symm

private theorem m1Grouped_boundaryVertexEnded (a b : K)
    (half : PaletteFormalBoundary (guoWilliamsF2Palette a b) ![false,true])
    (hhalf : half.gadget.shape.BoundaryVertexEnded) :
    (guoWilliamsM1Grouped a b half).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsM1Grouped
  apply PaletteFormalBoundary.relabelColour_boundaryVertexEnded
  apply PaletteFormalBoundary.rotate_boundaryVertexEnded
  apply PaletteFormalBoundary.juxtapose_boundaryVertexEnded
  · exact hhalf
  · exact PaletteFormalBoundary.rotate_boundaryVertexEnded half hhalf

private theorem m1FourGrouped_boundaryVertexEnded (a b : K) :
    (guoWilliamsM1FourGrouped a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsM1FourGrouped guoWilliamsM1FourHalf
  exact m1Grouped_boundaryVertexEnded a b _
    (guoWilliamsM1Half_boundaryVertexEnded a b _
      (guoWilliamsF2DegreeFourActualBoundary a b).uniform_boundaryVertexEnded)

private theorem f2FourForPair_boundaryVertexEnded (a b : K) :
    (guoWilliamsF2FourForPair a b).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsF2FourForPair
  exact PaletteFormalBoundary.relabelColour_boundaryVertexEnded _ _
    (guoWilliamsF2DegreeFourActualBoundary a b).uniform_boundaryVertexEnded

/-- For a circle-free source, the finished degree-four boundary has no closed circles. -/
theorem guoWilliamsF2M1FourFinishedBoundary_circles (a b : K)
    (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (circle_free : source.gadget.shape.circles = 0) :
    (guoWilliamsF2M1FourFinishedBoundary a b label source).gadget.shape.circles = 0 := by
  have powered (power : ℕ) :
      (guoWilliamsM1BoundaryPower (guoWilliamsM1FourBoundaryAction a b)
        source power).gadget.shape.circles = 0 := by
    induction power with
    | zero => exact circle_free
    | succ n ih =>
        change ((guoWilliamsM1FourGrouped a b).applyLastPair
          (guoWilliamsM1BoundaryPower (guoWilliamsM1FourBoundaryAction a b)
            source n)).gadget.shape.circles = 0
        rw [PaletteFormalBoundary.applyLastPair_circles _ _
          (m1FourGrouped_boundaryVertexEnded a b), ih,
          guoWilliamsM1FourGrouped_circles_zero]
  unfold guoWilliamsF2M1FourFinishedBoundary guoWilliamsF2FourBoundaryAction
  rw [PaletteFormalBoundary.applyLastPair_circles _ _
    (f2FourForPair_boundaryVertexEnded a b), powered]
  unfold guoWilliamsF2FourForPair
  rw [PaletteFormalBoundary.relabelColour_circles,
    guoWilliamsF2DegreeFourActualBoundary_circles_zero]

end SymPlGH.Bridge
