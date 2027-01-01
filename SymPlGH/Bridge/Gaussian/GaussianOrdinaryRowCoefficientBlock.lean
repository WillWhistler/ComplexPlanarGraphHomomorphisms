module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCompilerAuxiliarySizes
public import SymPlGH.Core.GaussianBorderedEvenBlock

/-!
# Exact ordinary row coefficient as a local even Pfaffian block

The official `rowValue` transports its public port list to the
signature's arity. A supported bordered chart coefficient has even
occupied-plus-auxiliary size and equals its scalar times the
Pfaffian of that exact local even block. No whole-matrix placement
identity is asserted here.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian

variable {P : Presentation 2}

/-- Read the edge assignment in one valid row's exact signature-port
order, including the definitional `Fin` cast used by `rowValue`. -/
def ordinaryRowLocalAssignment
    {e : ℕ} {s : Statement.Signature P.K 2}
    (row : Row e)
    (harity : row.ports.length = s.arity)
    (assignment : Fin e → Fin 2) : Fin s.arity → Fin 2 :=
  fun port => assignment
    (row.ports.get ⟨port.val, by simp [harity, port.isLt]⟩)

/-- The value of a row is the coefficient of its chart. -/
theorem ordinaryRowValue_eq_chartCoefficient
    (side : List (Statement.Signature P.K 2))
    (charts : ∀ i : Fin side.length,
      OrdinaryBorderedMatchgateChart P (side.get i))
    {e : ℕ} (row : Row e)
    (hvalid : row.Valid side)
    (assignment : Fin e → Fin 2) :
    let hlabel := hvalid.choose
    let i : Fin side.length := ⟨row.label, hlabel⟩
    let harity := hvalid.choose_spec
    rowValue side assignment row =
      borderedGaussianCoefficient
        (charts i).scalar
        (charts i).quadratic
        (charts i).linear
        (occupiedBooleanPorts
          (ordinaryRowLocalAssignment row harity assignment)) := by
  dsimp only
  have hlabel := hvalid.choose
  have harity := hvalid.choose_spec
  have hrow : rowValue side assignment row =
      (side.get ⟨row.label, hlabel⟩).table
        (ordinaryRowLocalAssignment row harity assignment) := by
    simp only [rowValue, dite_eq_left hlabel, dite_eq_left harity]
    rfl
  rw [hrow]
  exact (charts ⟨row.label, hlabel⟩).coefficients
    (ordinaryRowLocalAssignment row harity assignment)

/-- Even chart parity suffices for the exact row coefficient formula;
the coefficient and the scalar may both be zero. -/
theorem ordinaryEvenRow_value_eq_scalar_mul_occupiedPfaffian
    (side : List (Statement.Signature P.K 2))
    (charts : ∀ i : Fin side.length,
      OrdinaryBorderedMatchgateChart P (side.get i))
    {e : ℕ} (row : Row e)
    (hvalid : row.Valid side)
    (assignment : Fin e → Fin 2)
    (heven :
      let i : Fin side.length := ⟨row.label, hvalid.1⟩
      let occupied := occupiedBooleanPorts
        (ordinaryRowLocalAssignment row hvalid.2 assignment)
      (occupied.card + (charts i).auxiliaryCount) % 2 = 0) :
    let i : Fin side.length := ⟨row.label, hvalid.1⟩
    let occupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row hvalid.2 assignment)
    rowValue side assignment row =
      (charts i).scalar *
        pfaffian (borderedOccupiedQuadratic
          (charts i).quadratic (charts i).linear occupied) := by
  dsimp only at heven ⊢
  rw [ordinaryRowValue_eq_chartCoefficient
    side charts row hvalid assignment]
  rw [borderedGaussianCoefficient_eq_scalar_mul_evenBlock
    (charts ⟨row.label, hvalid.1⟩).scalar
    (charts ⟨row.label, hvalid.1⟩).quadratic
    (charts ⟨row.label, hvalid.1⟩).linear
    (charts ⟨row.label, hvalid.1⟩).skew
    (occupiedBooleanPorts
      (ordinaryRowLocalAssignment row hvalid.2 assignment)) heven]
  rw [borderedEvenOccupiedBlock_pfaffian]

end SymPlGH.Bridge.Gaussian
