module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCopyParity
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalFactorWitness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalProductType
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialClass
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeParityRowsCorrect
public import SymPlGH.Problem.Binary.BinaryHolographicSymmetry

/-!
# Hadamard parity of generalized-equality factors

The algebraic core of Cai–Fu Proposition 7.12. A product-type
primitive has support on two antipodal words. The zero and singleton
Hadamard coefficients show that parity of its full Hadamard image
forces its two weights to differ by at most a sign.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem.CSP
open SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.Algorithm.Pfaffian
open scoped Classical BigOperators

variable {K : Type} [Field K]

/-- The unnormalized all-port Hadamard transform of a Boolean table. -/
noncomputable def caiFuFullHadamard {n : ℕ}
    (table : (Fin n → Fin 2) → K)
    (output : Fin n → Fin 2) : K :=
  ∑ bits : Fin n → Fin 2,
    table bits * ∏ port : Fin n,
      booleanHadamardEntry (bits port) (output port)

/-- A constant phase polynomial, used for equal antipodal weights. -/
def caiFuZeroPolynomial (n : ℕ) : CaiFuAffinePolynomial n where
  constant := 0
  unary := fun _ => 0
  cross := fun _ _ => 0

/-- The zero polynomial has exponent zero. -/
@[simp] theorem caiFuZeroPolynomial_exponent
    (n : ℕ) (bits : Fin n → ZMod 2) :
    (caiFuZeroPolynomial n).rawExponent bits = 0 := by
  simp [CaiFuAffinePolynomial.rawExponent,
    caiFuZeroPolynomial]

/-- Split an assignment on two consecutive ordered port blocks. -/
def caiFuTensorAssignmentEquiv (n m : ℕ) :
    (Fin (n + m) → Fin 2) ≃
      (Fin n → Fin 2) × (Fin m → Fin 2) where
  toFun bits :=
    (fun port => bits (port.castAdd m),
      fun port => bits (port.natAdd n))
  invFun pair := Fin.addCases pair.1 pair.2
  left_inv bits := by
    funext port
    refine Fin.addCases (fun i => ?_) (fun j => ?_) port <;>
      simp
  right_inv pair := by
    cases pair with
    | mk left right =>
        simp

/-- Tensor two ordered tables on consecutive port blocks. -/
def caiFuTableTensor {n m : ℕ}
    (left : (Fin n → Fin 2) → K)
    (right : (Fin m → Fin 2) → K)
    (bits : Fin (n + m) → Fin 2) : K :=
  left (fun port => bits (port.castAdd m)) *
    right (fun port => bits (port.natAdd n))

end SymPlGH.Bridge
