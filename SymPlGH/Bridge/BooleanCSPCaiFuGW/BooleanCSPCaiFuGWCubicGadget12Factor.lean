module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicGadget12Spectrum
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicLoopBridge

/-!
# Literal cubic Gadget 12

Two loop arms meet at an EQ₃. A generator joins their exposed unary
to the EQ₃ at the bottom port of the recursive gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open SymPlGH.Statement
open KowalczykQuartic (RightBoundary)

variable {K : Type} [Field K] (a b : K)

def loopArms : RightBoundary a b :=
  ((loopArm a b).juxtapose (loopArm a b)).relabelColour (by
    funext i
    fin_cases i <;> rfl)

private theorem loopArms_value (x y : Fin 2) :
    (loopArms a b).sourceValue ![x,y] = diagonal7 a b x x * diagonal7 a b y y := by
  rw [loopArms, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_juxtapose]
  change (loopArm a b).sourceValue (![x,y] ∘ Fin.castAdd 1) *
    (loopArm a b).sourceValue (![x,y] ∘ Fin.natAdd 1) = _
  have first : (![x,y] ∘ Fin.castAdd 1 : Fin 1 → Fin 2) = ![x] := by
    funext i
    fin_cases i
    rfl
  have last : (![x,y] ∘ Fin.natAdd 1 : Fin 1 → Fin 2) = ![y] := by
    funext i
    fin_cases i
    rfl
  rw [first, last, loopArm_value, loopArm_value]

private theorem loopArms_circles : (loopArms a b).gadget.shape.circles = 0 := by
  rw [loopArms, PaletteFormalBoundary.relabelColour_circles,
    PaletteFormalBoundary.juxtapose_circles, loopArm_circles, Nat.zero_add]

private theorem loopArms_usesLabels {allowed : Bool × ℕ → Prop}
    (copy : allowed (false, 3)) (gen : allowed (true, 0)) : (loopArms a b).UsesLabels allowed := by
  have arm := loopArm_usesLabels a b copy gen
  exact PaletteFormalBoundary.usesLabels_relabelColour _ (PaletteFormalBoundary.usesLabels_juxtapose arm arm)

def doubleLoopRight := rightUnary a b (capUnary a b (loopArms a b))

private theorem doubleLoopRight_value (x : Fin 2) :
    (doubleLoopRight a b).sourceValue ![x] = doubleLoopWeight a b x := by
  rw [doubleLoopRight, rightUnary_value]
  simp only [capUnary_value, loopArms_value, doubleLoopWeight, pow_two]

/-- The boundary of Gadget 12: the diagonal cap of the double loop. -/
def factor12 : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true) :=
  diagonalCap a b (doubleLoopRight a b)

/-- The twelfth factor gadget has value given by the core matrix `core12`. -/
theorem factor12_value (x y : Fin 2) : (factor12 a b).sourceValue ![x,y] = core12 a b x y := by
  rw [factor12, diagonalCap_value, doubleLoopRight_value]
  fin_cases x <;> fin_cases y <;> simp [core12, guoWilliamsDiagonal]

/-- The twelfth factor gadget has no closed circles. -/
theorem factor12_circles : (factor12 a b).gadget.shape.circles = 0 := by
  rw [factor12, diagonalCap_circles, doubleLoopRight, rightUnary_circles, capUnary_circles, loopArms_circles]

/-- The twelfth factor gadget uses only allowed labels. -/
theorem factor12_usesLabels {allowed : Bool × ℕ → Prop} (copy : allowed (false, 3)) (gen : allowed (true, 0)) :
    (factor12 a b).UsesLabels allowed :=
  diagonalCap_usesLabels a b _ copy (rightUnary_usesLabels a b _ gen
    (capUnary_usesLabels a b _ copy (loopArms_usesLabels a b copy gen)))

end SymPlGH.Bridge.KowalczykCubic
