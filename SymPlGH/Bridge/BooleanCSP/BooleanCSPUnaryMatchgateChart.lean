module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryHadamardParityCharacterization
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPGuoWilliamsUnaryObstruction
public import SymPlGH.Core.GaussianBorderedChart
public import SymPlGH.Core.GaussianBorderedVacuum
public import SymPlGH.Core.GaussianOrdinaryMatchgateChart

/-!
# Exact unary Hadamard-matchgate bridge

For an ordered Boolean unary, the parity condition is both necessary
and sufficient for a bordered-Pfaffian chart. This proves the arity-one
piece of the Cai–Fu `H₂M` semantic bridge, including zero signatures
and odd signatures. It does not assert a chart for arbitrary arity or
the fixed-language evaluator's whole-palette resource.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian

variable (P : Presentation 2)

/-- A vector read as a one-port ordinary Boolean signature. -/
def booleanUnarySignature (vector : Fin 2 → P.K) :
    SymPlGH.Statement.Signature P.K 2 where
  arity := 1
  table assignment := vector (assignment 0)

theorem occupiedUnary_zero
    (assignment : Fin 1 → Fin 2) (hzero : assignment 0 = 0) :
    occupiedBooleanPorts assignment = ∅ := by
  ext port
  fin_cases port
  simp [occupiedBooleanPorts, hzero]

theorem occupiedUnary_one
    (assignment : Fin 1 → Fin 2) (hone : assignment 0 = 1) :
    occupiedBooleanPorts assignment = {0} := by
  ext port
  fin_cases port
  simp [occupiedBooleanPorts, hone]

/-- An even unary has a zero-auxiliary bordered chart. -/
noncomputable def booleanUnaryEvenChart
    (vector : Fin 2 → P.K) (hone : vector 1 = 0) :
    OrdinaryBorderedMatchgateChart P (booleanUnarySignature P vector) where
  auxiliaryCount := 0
  scalar := vector 0
  quadratic := 0
  skew := by simp
  linear := fun _ aux => aux.elim0
  coefficients := by
    letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
    intro assignment
    change vector (assignment (0 : Fin 1)) =
      borderedGaussianCoefficient (vector 0)
        (0 : Matrix (Fin 1) (Fin 1) P.K)
        (fun (_ : Fin 1) (aux : Fin 0) => aux.elim0)
        (occupiedBooleanPorts (assignment : Fin 1 → Fin 2))
    by_cases hzero : assignment (0 : Fin 1) = 0
    · rw [occupiedUnary_zero assignment hzero]
      simp only [hzero, borderedGaussianCoefficient,
        Finset.card_empty, Nat.zero_add, Nat.reduceMod,
        Nat.zero_ne_one, ite_false]
      rw [borderedOccupiedQuadratic_empty_eq_zero]
      simp [pfaffian]
    · have hvalue : assignment (0 : Fin 1) = 1 := by omega
      rw [occupiedUnary_one assignment hvalue]
      simp [hvalue, hone,
        borderedGaussianCoefficient]

end SymPlGH.Bridge
