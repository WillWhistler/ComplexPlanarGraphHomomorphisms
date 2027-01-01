module

public import SymPlGH.Problem.RootPrefixCappedRecovery
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import PlanarHom.FixedFieldPolynomialMachines
public import PlanarHom.ListMutationMachines

/-!
# Prepare the polynomial root state and cap from its encoded inputs

The power carries all its coefficients. The remaining controls are the known
constant, a unary coefficient bound, and one marker per further coefficient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines PlanarHom.CoefficientListAlgebra

variable {K : Type} [Field K] [Algebra ℚ K] {d : ℕ} (basis : Module.Basis (Fin d) ℚ K)

abbrev RootPrefixFromPowerProgram.FieldBits := (numberFieldEncoding basis).toFinEncoding
open RootPrefixFromPowerProgram
abbrev RootPrefixFromPowerProgram.Ticks := listBitEncoding unitBitEncoding
abbrev RootPrefixFromPowerProgram.Unary := unaryNatBitEncoding
abbrev powerBits := ((numberFieldEncoding basis).list.prod (numberFieldEncoding basis)).toFinEncoding
abbrev RootPrefixFromPowerProgram.stateBits := (rootPrefixInputEncoding basis).toFinEncoding

theorem fp_rootPrefixInitial (exponent : ℕ) :
    FP ((numberFieldEncoding basis).list.prod (numberFieldEncoding basis)) (rootPrefixInputEncoding basis)
      (fun p => rootPrefixInitial p.1 exponent p.2) := by
  let E := numberFieldEncoding basis
  have power := fp_fst E.list E
  have fixed := fp_snd E.list E
  have coefficient := fixed.comp (PlanarHom.FixedFieldPolynomialMachines.fp_fixedPower basis (exponent-1))
  have multiplier := fp_const (E.list.prod E) E (exponent : K)
  have divisor := (multiplier.pair coefficient).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication basis)
  have singleton := ((fp_id E).pair (fp_const E E.list [])).comp (PlanarHom.ListMutationMachines.fp_cons E)
  exact ((power.pair divisor).pair (fixed.comp singleton)).congr (fun _ => rfl)

/-- Compute the honest cap from the physical retained word length and the
supplied coefficient bound. Both the bound and the ticks have unary size. -/
def rootPrefixFromPowerProgram (exponent : ℕ) :
    Program ((List K × K) × (ℕ × List Unit)) K
      (prodBitEncoding (powerBits basis) (prodBitEncoding Unary Ticks)) (FieldBits basis) := by
  let E := numberFieldEncoding basis
  let Control := prodBitEncoding Unary Ticks
  let Input := prodBitEncoding (powerBits basis) Control
  let power := projectFirst (powerBits basis) Control
  let controls := projectSecond (powerBits basis) Control
  let initial := (Program.ofPolytime (powerBits basis) (stateBits basis) _ (fp_rootPrefixInitial basis exponent)).comp power
  let retained := (Program.ofPolytime (stateBits basis) (powerBits basis) Prod.fst
    (fp_fst (E.list.prod E) E.list)).comp initial
  let bits := (projectFirst Unary Ticks).comp controls
  let ticks := (projectSecond Unary Ticks).comp controls
  let n := successorUnary.comp ((framedListLengthUnary unitBitEncoding).comp ticks)
  let c := constant Input Unary
  let retainedCost := mulUnary.comp ((c 2).fanout ((physicalEncodingSizeUnary (powerBits basis)).comp retained))
  let slotCost := addUnary.comp ((mulUnary.comp ((c 2).fanout bits)).fanout (c 3))
  let prefixCost := mulUnary.comp (n.fanout slotCost)
  let cap := addUnary.comp ((addUnary.comp (retainedCost.fanout prefixCost)).fanout (c 4))
  exact (rootPrefixValueProgram basis exponent).comp ((cap.fanout initial).fanout ticks)

/-- The root prefix program computes the encoded cap from the derivative divisor `exponent
    c^(exponent - 1)` and then runs the root prefix iteration from the initial value. -/
@[simp] theorem rootPrefixFromPowerProgram_run (exponent : ℕ) (power : List K) (c : K)
    (bits : ℕ) (ticks : List Unit) :
    (rootPrefixFromPowerProgram basis exponent).run ((power,c),(bits,ticks)) =
      let divisor := (exponent : K) * c^(exponent-1)
      let cap := rootPrefixEncodedCap basis power divisor (ticks.length+1) bits
      (rootPrefixValueProgram basis exponent).run ((cap, rootPrefixInitial power exponent c),ticks) := by
  rfl

end SymPlGH.SheetSelector
