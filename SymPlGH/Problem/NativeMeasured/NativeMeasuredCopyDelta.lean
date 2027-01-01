module

public import SymPlGH.Problem.Degree.DegreeTwoPaidEndpointStems
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredFactor
public import SymPlGH.Problem.NativeSeam.NativeSeamWholeTileCut
public import SymPlGH.Problem.NativeSeam.NativeSeamCutContraction
public import SymPlGH.Core.LabelledCycleMatrixProduct
/-!
# Read the actual paid COPY and its adjoint on their measured sockets
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.CheckerboardEncoderControl

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

private theorem restrict_physical {a b : ℕ} {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]
    (enter : I ↪ (Fin a → X)) (leave : J ↪ (Fin b → X)) (M : Matrix J I ℂ) :
    (physicalPinChart leave * M * (physicalPinChart enter)ᴴ).submatrix leave enter = M := by
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id id Function.bijective_id,
    Matrix.submatrix_id_id,← Matrix.conjTranspose_submatrix,physicalPinChart_read,physicalPinChart_read,
    Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ Fin q ⊕ Fin q}
  {embed : P.field.K →+* ℂ} (host : CheckerboardEncoderControl R side colour embed)

local notation "Pins" => singleHostNumbering colour
local notation "Pair" => returnAppendPins (Pins) (Pins)

/-- The paid copy is its scale at triples of equal colours and zero otherwise. -/
theorem paidHostCopy_atPins (a b c : I) :
    host.paidHostCopy.placed.table ((Pair) (b,c)) ((Pins) a) =
      if b = a ∧ c = a then (host.paidHostCopy.scale : P.field.K) else 0 := by
  have value := host.paidHostCopy.read
  change host.paidHostCopy.placed.table.map embed =
    (embed (host.paidHostCopy.scale : P.field.K) * (↑(((1 : ℂˣ) * 1) / 1) : ℂ)) •
      (orderedProductChart (physicalPinChart (Pins)) (physicalPinChart (Pins)) * coordinateCopy *
          (physicalPinChart (Pins))ᴴ) at value
  rw [div_one,mul_one,Units.val_one,mul_one,← physicalPinChart_returnAppendPins] at value
  have table := congrArg (fun M => M.submatrix (Pair) (Pins)) value
  change _ = embed (host.paidHostCopy.scale : P.field.K) •
    (physicalPinChart (Pair) * coordinateCopy (C := I) * (physicalPinChart (Pins))ᴴ).submatrix (Pair) (Pins) at table
  rw [restrict_physical (Pins) (Pair) (coordinateCopy (C := I))] at table
  apply embed.injective
  have entry := congrFun (congrFun table (b,c)) a
  change embed (host.paidHostCopy.placed.table ((Pair) (b,c)) ((Pins) a)) = _ at entry
  by_cases both : b = a ∧ c = a
  · have same : (b,c) = (a,a) := Prod.ext both.1 both.2
    rw [ite_eq_left both,entry]
    simp only [Matrix.smul_apply,smul_eq_mul,coordinateCopy,ite_eq_left same,mul_one]
  · have neq : (b,c) ≠ (a,a) := fun same => both ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩
    rw [ite_eq_right both,entry]
    simp only [Matrix.smul_apply,smul_eq_mul,coordinateCopy,ite_eq_right neq,mul_zero,map_zero]

variable {socket : Fin q ↪ Fin q ⊕ Fin q} (control : CheckerboardEncoderControl R side socket embed)
  {Site Wire : Type} {Port : Site → Type} {A : NativeSeamPlacement R Port Wire} {s : Site}

private theorem all_equal_at_three (order : Fin 3 ≃ Port s) (pins : Port s → Fin q) (a b c : Fin 3)
    (covers : ∀ i, i = a ∨ i = b ∨ i = c) :
    (pins (order b) = pins (order a) ∧ pins (order c) = pins (order a)) ↔ ∀ p r, pins p = pins r := by
  constructor
  · intro both
    have forces (i : Fin 3) : pins (order i) = pins (order a) := by
      rcases covers i with rfl | rfl | rfl
      · rfl
      · exact both.1
      · exact both.2
    intro p r
    obtain ⟨i,rfl⟩ := order.surjective p
    obtain ⟨j,rfl⟩ := order.surjective r
    exact (forces i).trans (forces j).symm
  · intro all
    exact ⟨all _ _,all _ _⟩

/-- The measured split contributes its own paid scale exactly when
all three physical socket colours agree. -/
theorem measuredPaidHostCopy_delta (F : A.MeasuredFactor s control.paidHostCopy.placed.gadget)
    (typed : ∀ i, socket i = cyclicShoreColour side i) (pins : Port s → Fin q) :
    (A.pieces s).socketTensor (cyclicShoreColour side ∘ pins) =
      if ∀ p r, pins p = pins r then (control.paidHostCopy.scale : P.field.K) else 0 := by
  let atPin (i : Fin 3) := pins (F.order i)
  let one := singleHostNumbering socket
  let pair := returnAppendPins one one
  have mark : (cyclicShoreColour side ∘ pins) ∘ F.order = operatorContour (one (atPin 0)) (pair (atPin 1,atPin 2)) := by
    funext i
    fin_cases i
    all_goals exact (typed _).symm
  first | rw [F.tensor,mark] | (rw [F.tensor]; dsimp only; rw [mark])
  exact (control.paidHostCopy_atPins (atPin 0) (atPin 1) (atPin 2)).trans
    (if_congr (all_equal_at_three F.order pins 0 1 2 (by intro i; fin_cases i <;> simp)) rfl rfl)

/-- An actual neutral sleeve can be included in the connected COPY
region with its original paid wire scale. -/
theorem measuredHostWire_delta (F : A.MeasuredFactor s control.wire.gadget)
    (typed : ∀ i, socket i = cyclicShoreColour side i) (pins : Port s → Fin q) :
    (A.pieces s).socketTensor (cyclicShoreColour side ∘ pins) =
      if ∀ p r, pins p = pins r then (control.wireScale : P.field.K) else 0 := by
  let atPin (i : Fin 2) := pins (F.order i)
  let one := singleHostNumbering socket
  have mark : (cyclicShoreColour side ∘ pins) ∘ F.order = operatorContour (one (atPin 0)) (one (atPin 1)) := by
    funext i
    fin_cases i
    all_goals exact (typed _).symm
  have check : atPin 1 = atPin 0 ↔ ∀ p r, pins p = pins r := by
    constructor
    · intro same p r
      obtain ⟨i,rfl⟩ := F.order.surjective p
      obtain ⟨j,rfl⟩ := F.order.surjective r
      change atPin i = atPin j
      fin_cases i <;> fin_cases j
      · rfl
      · exact same.symm
      · exact same
      · rfl
    · exact fun equal => equal _ _
  first | rw [F.tensor,mark] | (rw [F.tensor]; dsimp only; rw [mark])
  exact (control.readWire (atPin 1) (atPin 0)).trans (if_congr check rfl rfl)

end SymPlGH.TwoSorted.CheckerboardEncoderControl
