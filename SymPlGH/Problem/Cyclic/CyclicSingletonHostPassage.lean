module

public import SymPlGH.Problem.Cyclic.CyclicSingletonHostChart
public import SymPlGH.Problem.Cyclic.CyclicFramedSignedReader
public import SymPlGH.Problem.Marked.MarkedRectangularConjugation
public import SymPlGH.Problem.Marked.MarkedLabelThroughTwoCarriers

/-!
# Carry a neutral label across the cyclic matrix host

Open the charged host rails through the actual chart mate.
Pass the code through the two physical shores in order, and
repack the host through the same chart. The label stays outside
the host block at the two ends.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Host" => Fin.append one[false] one[false]
local notation "HostGrade" => Fin.append one[1] one[-1]
local notation "K" => D.presentation.field.K
local notation "L" => one[false]
local notation "R'" => one[true]
local notation "zero[" m "]" => (0 : Fin m → ResiduePalette.PortCurrent (localPalette D entry))

variable {label : Fin n → Bool}
  (wire : MarkedRectangularOperator (localPalette D entry) label label 0 0)
  (leftPass : MarkedRectangularOperator (localPalette D entry)
    (Fin.append label (fun _ : Fin 1 => false)) (Fin.append (fun _ : Fin 1 => false) label)
    (Fin.append (0 : Fin n → (localPalette D entry).PortCurrent) (0 : Fin 1 → (localPalette D entry).PortCurrent))
    (Fin.append (0 : Fin 1 → (localPalette D entry).PortCurrent) (0 : Fin n → (localPalette D entry).PortCurrent)))
  (rightPass : MarkedRectangularOperator (localPalette D entry)
    (Fin.append label (fun _ : Fin 1 => true)) (Fin.append (fun _ : Fin 1 => true) label)
    (Fin.append (0 : Fin n → (localPalette D entry).PortCurrent) (0 : Fin 1 → (localPalette D entry).PortCurrent))
    (Fin.append (0 : Fin 1 → (localPalette D entry).PortCurrent) (0 : Fin n → (localPalette D entry).PortCurrent)))
  (M : MarkedMirrorPlacement (localPalette D entry))

private theorem neutral_host : Fin.append (0 : Fin 1 → (Local).PortCurrent) (0 : Fin 1 → (Local).PortCurrent) = 0 := by
  funext i
  fin_cases i <;> rfl

end SymPlGH.TwoSorted.FramedCyclicPresentation
