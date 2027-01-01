module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWStarterFromLeftFactor
public import SymPlGH.Bridge.PaletteActual.PaletteActualEqualityCapsCircleRemoval

/-!
# Source-paid powers of an actual right diagonal

The fixed transfer pairs one right diagonal with one left equality.
The width-one power program repeats that pair and retains
one final right diagonal, with the exact two diagonal entries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

variable (P : Presentation 2)
variable (diagonal : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
variable (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))

def diagonalPowerBits (arity : ℕ) :
    BitEncoding (SymPlGH.Signature P.K 2 arity) :=
  canonicalSignatureEncoding (valueBitEncoding P) 2 arity

/-- One physical chain with the number of internal transfer blocks
given by the source-paid markers. -/
def caiFuRightDiagonalPowerBoundary (markers : List Unit) :
    PaletteFormalBoundary P.palette (fun _ : Fin 2 => false) :=
  chosenWidthOneRightStarterBoundary P.palette diagonal
    (chosenWidthOneFactorTransfer P.palette diagonal wire) markers

/-- The standard TM2 writes the literal labelled chain. -/
def caiFuRightDiagonalPowerProgram :
    Program (List Unit) (PaletteLabelledOpenBoundary P.palette (fun _ : Fin 2 => false))
      (listBitEncoding unitBitEncoding)
      (paletteLabelledOpenBoundaryEncoding P.palette (fun _ : Fin 2 => false)) :=
  chosenWidthOneFactorStarterProgram P.palette diagonal wire (diagonalPowerBits P)

/-- The right diagonal power program writes the right diagonal power boundary. -/
theorem caiFuRightDiagonalPowerProgram_run (markers : List Unit) :
    (caiFuRightDiagonalPowerProgram P diagonal wire).run markers =
      PaletteLabelledOpenBoundary.ofBoundary (caiFuRightDiagonalPowerBoundary P diagonal wire markers) :=
  chosenWidthOneFactorStarterProgram_exact P.palette diagonal wire (diagonalPowerBits P) markers

/-- The entry sampled by `m` copies of the transfer and a final
right diagonal. -/
def caiFuRightDiagonalPowerEntry (wireScale weight : P.K) (m : ℕ) : P.K :=
  (weight * wireScale) ^ m * weight

/-- With a weight diagonal and a scalar wire, the right diagonal power boundary is diagonal, with
    entry at `u` the right diagonal power entry of the wire scale and `weight u` at the number of
    markers. -/
theorem caiFuRightDiagonalPowerBoundary_value
    (weight : Fin 2 → P.K) (wireScale : P.K)
    (diagonalValue : ∀ u v : Fin 2, diagonal.sourceValue ![u,v] = if u = v then weight u else 0)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then wireScale else 0)
    (markers : List Unit) (u v : Fin 2) :
    (caiFuRightDiagonalPowerBoundary P diagonal wire markers).sourceValue ![u,v] =
      if u = v then caiFuRightDiagonalPowerEntry P wireScale (weight u) markers.length else 0 := by
  let A : Matrix (Fin 2) (Fin 2) P.K := Matrix.diagonal weight
  let B : Matrix (Fin 2) (Fin 2) P.K := Matrix.diagonal (fun _ => wireScale)
  have Avalue (i j : Fin 2) : diagonal.sourceValue ![i,j] = A i j := by
    rw [diagonalValue]
    by_cases same : i = j <;> simp [A, Matrix.diagonal, same]
  have Bvalue (i j : Fin 2) : wire.sourceValue ![i,j] = B i j := by
    rw [wireValue]
    by_cases same : i = j <;> simp [B, Matrix.diagonal, same]
  have chain := chosenWidthOneFactorStarter_value P.palette diagonal wire (diagonalPowerBits P)
    A B (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _) Avalue Bvalue markers u v
  rw [caiFuRightDiagonalPowerBoundary, chain]
  unfold A B
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
  by_cases same : u = v <;> simp [same, Matrix.diagonal, caiFuRightDiagonalPowerEntry]

/-- The right diagonal power boundary has no closed circles when the diagonal and wire have none. -/
theorem caiFuRightDiagonalPowerBoundary_circleFree
    (diagonalFree : diagonal.gadget.shape.circles = 0)
    (wireFree : wire.gadget.shape.circles = 0)
    (markers : List Unit) :
    (caiFuRightDiagonalPowerBoundary P diagonal wire markers).gadget.shape.circles = 0 := by
  unfold caiFuRightDiagonalPowerBoundary
  rw [chosenWidthOneFactorStarter_circles P.palette diagonal wire (diagonalPowerBits P),
    chosenWidthOneFactorTransfer_circles, diagonalFree, wireFree]
  simp

/-- Removing free circles divides every entry by the same nonzero
scalar, so it retains the ratio used for diagonal interpolation. -/
theorem caiFuWithoutCircles_diagonal {shore : Bool}
    (actual : PaletteFormalBoundary P.palette (fun _ : Fin 2 => shore)) (weight : Fin 2 → P.K)
    (hvalue : ∀ u v : Fin 2, actual.sourceValue ![u,v] = if u = v then weight u else 0)
    (u v : Fin 2) :
    actual.withoutCircles.sourceValue ![u,v] =
      if u = v then weight u / (2 : P.K) ^ actual.gadget.shape.circles else 0 := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have multiplier := PaletteFormalBoundary.sourceValue_eq_circleFactor actual ![u,v]
  have nonzero : (2 : P.K) ^ actual.gadget.shape.circles ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hvalue] at multiplier
  by_cases same : u = v
  · rw [ite_eq_left same] at multiplier ⊢
    apply (eq_div_iff nonzero).mpr
    rw [mul_comm]
    exact multiplier.symm
  · rw [ite_eq_right same] at multiplier ⊢
    exact (mul_eq_zero.mp multiplier.symm).resolve_left nonzero

end

end SymPlGH.Bridge
