module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicExceptionalMatrices
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicLoopBridge
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicParallelBridge

/-!
# Literal cubic factors for Gadgets 14, 15 and 16

The two-terminal factors expose only EQ₃ ports. One leading
generator attaches the first port to give the published mixed-shore
recursive gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open SymPlGH.Statement
open KowalczykQuartic (doubledWeight)
open scoped Matrix

abbrev LeftFactor {K : Type} [Field K] (a b : K) :=
  PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

variable (P : Presentation 2) (a b : P.K)

/-- The left factor of Gadget 14. -/
def factor14 : LeftFactor a b :=
  parallelPaths a b (guoWilliamsF2GeneratorBoundary a b) (parallelBridge P a b)

/-- The fourteenth factor gadget has value given by the core matrix `core14`. -/
theorem factor14_value (x y : Fin 2) : (factor14 P a b).sourceValue ![x,y] = core14 a b x y := by
  simp only [factor14, parallelPaths_value, generator_value, parallelBridge_value, core14]

/-- The fourteenth factor gadget has no closed circles. -/
theorem factor14_circles : (factor14 P a b).gadget.shape.circles = 0 := by
  simp only [factor14, parallelPaths_circles, parallelBridge_circles, generator_circles, Nat.zero_add]

/-- The fourteenth factor gadget uses only allowed labels. -/
theorem factor14_usesLabels {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (factor14 P a b).UsesLabels allowed :=
  parallelPaths_usesLabels a b _ _ copy (guoWilliamsF2GeneratorBoundary_usesLabels a b gen)
    (parallelBridge_usesLabels P a b copy gen)

/-- The left factor of Gadget 15. -/
def factor15 : LeftFactor a b :=
  parallelPaths a b (guoWilliamsF2GeneratorBoundary a b) (loopBridge P a b)

/-- The fifteenth factor gadget has value given by the core matrix `core15`. -/
theorem factor15_value (x y : Fin 2) : (factor15 P a b).sourceValue ![x,y] = core15 a b x y := by
  simp only [factor15, parallelPaths_value, generator_value, loopBridge_value, core15]

/-- The fifteenth factor gadget has no closed circles. -/
theorem factor15_circles : (factor15 P a b).gadget.shape.circles = 0 := by
  simp only [factor15, parallelPaths_circles, loopBridge_circles, generator_circles, Nat.zero_add]

/-- The fifteenth factor gadget uses only allowed labels. -/
theorem factor15_usesLabels {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (factor15 P a b).UsesLabels allowed :=
  parallelPaths_usesLabels a b _ _ copy (guoWilliamsF2GeneratorBoundary_usesLabels a b gen)
    (loopBridge_usesLabels P a b copy gen)

variable {K : Type} [Field K] (u v : K)

def parallelWithLead :=
  (doubledLeft u v).attachTwoPortAtFirst (guoWilliamsF2GeneratorBoundary u v) (by decide)

/-- The left factor of Gadget 16. -/
def factor16 : LeftFactor u v :=
  ((parallelWithLead u v).attachTwoPortAtFirst (diagonalLoop u v) (by decide)).relabelColour (by
    funext i
    fin_cases i <;> rfl)

private theorem ordered_first (t x y : Fin 2) :
    Fin.cons t (Fin.tail ![x,y]) = (![t,y] : Fin 2 → Fin 2) := by
  funext i
  fin_cases i <;> rfl

private theorem ordered_box (t x y : Fin 2) :
    Fin.cons t (fun _ : Fin 1 => (![x,y] : Fin 2 → Fin 2) 0) = (![t,x] : Fin 2 → Fin 2) := by
  funext i
  fin_cases i <;> rfl

private theorem parallelWithLead_value (x y : Fin 2) :
    (parallelWithLead u v).sourceValue ![x,y] = (guoWilliamsGenerator u v * doubledWeight u v) x y := by
  rw [parallelWithLead, PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst, Matrix.mul_apply]
  simp only [ordered_first, ordered_box, doubledLeft_value, generator_value]
  apply Finset.sum_congr rfl
  intro t _
  rw [generator_symm u v t x, mul_comm]

/-- The sixteenth factor gadget has value given by the core matrix `core16`. -/
theorem factor16_value (x y : Fin 2) : (factor16 u v).sourceValue ![x,y] = core16 u v x y := by
  rw [factor16, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [ordered_first, ordered_box, parallelWithLead_value, diagonalLoop_value]
  rw [core16, Matrix.mul_assoc, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro t _
  have symmetric : diagonal7 u v t x = diagonal7 u v x t := by
    fin_cases t <;> fin_cases x <;> simp [diagonal7, guoWilliamsDiagonal]
  rw [symmetric, mul_comm]

/-- The sixteenth factor gadget has no closed circles. -/
theorem factor16_circles : (factor16 u v).gadget.shape.circles = 0 := by
  let left := doubledLeft u v
  let generator := guoWilliamsF2GeneratorBoundary u v
  let diagonal := diagonalLoop u v
  have leftEnds := left.uniform_boundaryVertexEnded
  have generatorEnds := generator.uniform_boundaryVertexEnded
  have leadEnds : (parallelWithLead u v).gadget.shape.BoundaryVertexEnded :=
    attachFirst_boundaryVertexEnded (guoWilliamsF2Palette u v) left generator _ leftEnds generatorEnds
  unfold factor16
  rw [PaletteFormalBoundary.relabelColour_circles,
    attachFirst_circles _ _ _ _ leadEnds diagonal.uniform_boundaryVertexEnded]
  rw [parallelWithLead, attachFirst_circles _ _ _ _ leftEnds generatorEnds,
    doubledLeft_circles, generator_circles, diagonalLoop_circles]

/-- The sixteenth factor gadget uses only allowed labels. -/
theorem factor16_usesLabels {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (factor16 u v).UsesLabels allowed := by
  unfold factor16 parallelWithLead
  exact PaletteFormalBoundary.usesLabels_relabelColour _
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst
      (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst (doubledLeft_usesLabels u v copy gen)
        (guoWilliamsF2GeneratorBoundary_usesLabels u v gen) (by decide))
      (diagonalLoop_usesLabels u v copy gen) (by decide))

end SymPlGH.Bridge.KowalczykCubic
