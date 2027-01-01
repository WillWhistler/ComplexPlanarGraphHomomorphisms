module

public import SymPlGH.Problem.ComputedRotationArithmeticTables
public import PlanarHom.PlanarityLRDirectMachines
public import PlanarHom.ListUnaryLengthMachine
public import PlanarHom.UnaryPolynomialMachines
public import PlanarHom.LocalListRecode
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Bit machines for computed LR map tables

The table writer enumerates the explicitly present edge occurrences and
computes each numeric dart successor by the LR program and binary
division by two. The two output rows use framed numeric-list encodings.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarHom.Complexity
open PlanarHom.PlanarityLRDirect
open PlanarHom.PlanarityRotationCode
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives
open PlanarHom.ListContextMachines

abbrev ComputedRotationArithmeticMachines.N := BitEncoding.nat
open ComputedRotationArithmeticMachines
abbrev ComputedRotationArithmeticMachines.B := BitEncoding.bool
abbrev ComputedRotationArithmeticMachines.D := N.prod B

/-- Binary division and remainder decode a numeric dart. -/
theorem fp_arithmeticDart : FP N D arithmeticDart := by
  have hindex := fp_id N
  have htwo := fp_const N N 2
  have hdivmod := (hindex.pair htwo).comp
    PlanarHom.BinaryArithmetic.fp_division
  have hquotient := hdivmod.comp (fp_fst N N)
  have hremainder := hdivmod.comp (fp_snd N N)
  have hodd := (hremainder.pair (fp_const N N 1)).comp
    PlanarHom.PfaffianList.fp_nat_eq
  exact (hquotient.pair hodd).congr
    (fun _ => rfl)

/-- Binary multiplication and one bit of selection encode a raw dart. -/
theorem fp_arithmeticDartIndex : FP D N arithmeticDartIndex := by
  have hedge := fp_fst N B
  have hside := fp_snd N B
  have htwo := fp_const D N 2
  have hdouble := (htwo.pair hedge).comp
    PlanarHom.BinaryArithmetic.fp_multiplication
  have hside' : FP D B (fun p => decide (p.2 = true)) :=
    hside.congr (fun p => by cases p.2 <;> rfl)
  have hflag := hside'.ite (fp_const D N 1) (fp_const D N 0)
  exact ((hdouble.pair hflag).comp
    PlanarHom.BinaryArithmetic.fp_addition).congr
      (fun _ => rfl)

/-- The raw LR program computes one numbered rotation successor. -/
theorem fp_arithmeticRotationEntry :
    FP (MixedCode.encoding.prod N) N
      (fun p => arithmeticRotationEntry p.1 p.2) := by
  have hgraph := fp_fst MixedCode.encoding N
  have hindex := fp_snd MixedCode.encoding N
  have hraw := (hgraph.pair (hindex.comp fp_arithmeticDart)).comp
    fp_decidedRotation
  exact (hraw.comp fp_arithmeticDartIndex).congr
    (fun _ => rfl)

/-- One numbered pairing successor is computed without graph access. -/
theorem fp_arithmeticPairingEntry :
    FP (MixedCode.encoding.prod N) N
      (fun p => arithmeticPairingEntry p.1 p.2) := by
  have hindex := fp_snd MixedCode.encoding N
  have hreverse := (hindex.comp fp_arithmeticDart).comp fp_reverse
  exact (hreverse.comp fp_arithmeticDartIndex).congr
    (fun _ => rfl)

/-- Produce precisely `2m` numeric indices, where `m` is paid for by the
actual edge-list encoding. -/
theorem fp_numericDartRange :
    FP MixedCode.encoding N.list
      (fun g => List.range (2 * g.edges.length)) := by
  have hlength : FP MixedCode.encoding BitEncoding.unaryNat
      (fun g => g.edges.length) :=
    MixedCode.fp_edges.comp
      (PlanarHom.ListUnaryLengthMachine.fp_length
        PlanarHom.PlanarityDepthFirstSearch.edgeCode)
  have hdouble := (hlength.pair hlength).comp
    PlanarHom.UnaryPolynomialMachines.fp_add
  exact (hdouble.comp PlanarHom.UnaryArithmeticMachines.fp_range).congr
    (fun g => by simp [two_mul])

/-- The complete LR rotation row is a polynomial-time source word. -/
theorem fp_arithmeticRotationTable :
    FP MixedCode.encoding N.list
      (fun g => (arithmeticTables g).1) := by
  have hmap := fp_mapWithContext MixedCode.encoding N N
    (fun p : MixedCode × ℕ => arithmeticRotationEntry p.1 p.2)
    fp_arithmeticRotationEntry
  exact ((fp_id MixedCode.encoding).pair fp_numericDartRange).comp
    hmap

/-- The complete occurrence pairing row is a polynomial-time source
word. -/
theorem fp_arithmeticPairingTable :
    FP MixedCode.encoding N.list
      (fun g => (arithmeticTables g).2) := by
  have hmap := fp_mapWithContext MixedCode.encoding N N
    (fun p : MixedCode × ℕ => arithmeticPairingEntry p.1 p.2)
    fp_arithmeticPairingEntry
  exact ((fp_id MixedCode.encoding).pair fp_numericDartRange).comp
    hmap

end SymPlGH.Medial
