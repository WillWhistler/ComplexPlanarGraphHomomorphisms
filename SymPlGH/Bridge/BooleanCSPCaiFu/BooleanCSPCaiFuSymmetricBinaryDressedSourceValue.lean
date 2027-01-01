module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryUnaryDressing
public import SymPlGH.Problem.CSPPortwiseUnaryRewrite

/-!
# Exact source value of two-port unary dressing

The binary theorem of Guo–Williams is consumed on an all-binary
planar CSP source. Replacing each dressed binary row by the undressed
row and adding one named unary leaf at each ordered port preserves
the original variables and contributes exactly the square of the
projective scalar per binary row. The source-level identity handles
repeated variables and empty instances. A source-paid planar printer
is still required to use it as a reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- An all-binary source whose every occurrence has the same literal
dressed symmetric table. -/
structure CaiFuSymmetricBinaryDressedSource
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (x y z t : P.K) : Prop where
  arityEq : ∀ c : problem.Constraint, problem.arity c = 2
  tableEq : ∀ (c : problem.Constraint)
      (states : Fin (problem.arity c) → Fin 2),
    problem.signature c states =
      caiFuSymmetricBinaryMatrix x (y * t) (z * t ^ 2)
        (states (Fin.cast (arityEq c).symm 0))
        (states (Fin.cast (arityEq c).symm 1))

namespace CaiFuSymmetricBinaryDressedSource

variable {P : Presentation 2}
  {problem : WeightedInstance P.K 2} {x y z t : P.K}
  (source : CaiFuSymmetricBinaryDressedSource P problem x y z t)

/-- The undressed right row, with its original ordered scope. -/
def replacement (c : problem.Constraint) :
    SymPlGH.Signature P.K 2 (problem.arity c) :=
  fun states =>
    caiFuSymmetricBinaryMatrix x y z
      (states (Fin.cast (source.arityEq c).symm 0))
      (states (Fin.cast (source.arityEq c).symm 1))

/-- One original projective unary at every old port. -/
def probe
    (_source : CaiFuSymmetricBinaryDressedSource P problem x y z t)
    (scalar : P.K) (c : problem.Constraint)
    (_port : Fin (problem.arity c)) (state : Fin 2) : P.K :=
  scalar * (if state = 0 then 1 else t)

/-- Literal row identity, including repeated variables: they are
still distinct ordered ports at this local calculation. -/
theorem local_weight (scalar : P.K)
    (c : problem.Constraint)
    (states : Fin (problem.arity c) → Fin 2) :
    source.replacement c states *
        (∏ port : Fin (problem.arity c),
          source.probe scalar c port (states port)) =
      scalar ^ 2 * problem.signature c states := by
  let portEquiv := (finCongr (source.arityEq c)).symm
  have hprod :
      (∏ port : Fin (problem.arity c),
        source.probe scalar c port (states port)) =
      source.probe scalar c (portEquiv 0) (states (portEquiv 0)) *
        source.probe scalar c (portEquiv 1) (states (portEquiv 1)) := by
    calc
      _ = ∏ port : Fin 2,
          source.probe scalar c (portEquiv port)
            (states (portEquiv port)) := by
            symm
            apply Fintype.prod_equiv portEquiv
            intro port
            rfl
      _ = _ := by rw [Fin.prod_univ_two]
  rw [hprod, source.tableEq c states]
  simp only [replacement, probe]
  have hport (port : Fin 2) :
      portEquiv port = Fin.cast (source.arityEq c).symm port := by
    simp [portEquiv]
  rw [hport 0, hport 1, ← mul_assoc]
  exact caiFuSymmetricBinary_scaledDressed_entry x y z scalar t
    (states (Fin.cast (source.arityEq c).symm 0))
    (states (Fin.cast (source.arityEq c).symm 1))

/-- Each binary row contributes `scalar²` to the target partition
value, for any number of constraints and variable repetitions. -/
theorem partitionFunction (scalar : P.K) :
    (problem.portwiseUnaryRewrite source.replacement
        (source.probe scalar)).partitionFunction =
      (scalar ^ 2) ^ Fintype.card problem.Constraint *
        problem.partitionFunction := by
  rw [problem.portwiseUnaryRewrite_partitionFunction
    source.replacement (source.probe scalar)
    (fun _ => scalar ^ 2) (source.local_weight scalar)]
  simp

/-- The exact answer correction when the named projective unary has
nonzero scalar. -/
theorem recover (scalar : P.K) (hscalar : scalar ≠ 0) :
    problem.partitionFunction =
      ((scalar ^ 2) ^ Fintype.card problem.Constraint)⁻¹ *
        (problem.portwiseUnaryRewrite source.replacement
          (source.probe scalar)).partitionFunction := by
  rw [source.partitionFunction scalar, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hscalar)), one_mul]

end CaiFuSymmetricBinaryDressedSource
end SymPlGH.Bridge
