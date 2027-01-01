module

public import SymPlGH.Bridge.BoundedPositionalAntidiagonal
public import SymPlGH.Bridge.BoundedSplitFieldSumProgram
public import SymPlGH.Core.BoundedMonomialCoefficientConvolution

/-!
# Exact coefficient sums from the positional split machine

The physical split printer emits each fixed-length exponent pair once.
Its exact antidiagonal image therefore carries the same coefficient
sum as the symbolic `Finsupp` convolution. This file also states the
machine-client version: supplied costed coefficient programs yield
the symbolic convolution when their row outputs satisfy the indicated
coefficient specifications.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Statement

variable {C : Type} [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
/-- Both exponent rows printed by the bounded split machine have the
fixed palette-coordinate length. -/
theorem boundedPositionalSplit_rows_length
    (power : ℕ) (target : BoundedMonomialExponent C power)
    (pair : List ℕ × List ℕ)
    (hpair : pair ∈
      (boundedPositionalSplitsProgram (Fintype.card C)).run
        (boundedExponentBinaryCoordinates power target, power)) :
    pair.1.length = Fintype.card C ∧
      pair.2.length = Fintype.card C := by
  obtain ⟨candidate, hgrid, _, rfl⟩ :=
    (mem_boundedPositionalSplitsProgram_run_iff
      (Fintype.card C)
      (boundedExponentBinaryCoordinates power target)
      power pair).mp hpair
  constructor
  · exact fixedCountVectorGrid_tuple_length _ _ _ hgrid
  · simp [boundedExponentBinaryCoordinates]

omit [DecidableEq C] in
/-- Conversion from a printed positional pair to its symbolic
exponent pair is injective on the printed output. -/
theorem boundedPositionalSplitToFinsupp_injOn
    (power : ℕ) (target : BoundedMonomialExponent C power) :
    Set.InjOn (positionalSplitToFinsupp (C := C))
      ↑(((boundedPositionalSplitsProgram (Fintype.card C)).run
        (boundedExponentBinaryCoordinates power target,
          power)).toFinset) := by
  intro pair hpair other hother heq
  have hp := boundedPositionalSplit_rows_length
    power target pair (List.mem_toFinset.mp hpair)
  have ho := boundedPositionalSplit_rows_length
    power target other (List.mem_toFinset.mp hother)
  apply Prod.ext
  · have h := congrArg Prod.fst heq
    change positionalExponentFinsupp (C := C) pair.1 =
      positionalExponentFinsupp (C := C) other.1 at h
    calc
      pair.1 = finsuppExponentRow
          (positionalExponentFinsupp (C := C) pair.1) :=
        (finsuppExponentRow_positionalExponentFinsupp
          pair.1 hp.1).symm
      _ = finsuppExponentRow
          (positionalExponentFinsupp (C := C) other.1) :=
        congrArg finsuppExponentRow h
      _ = other.1 :=
        finsuppExponentRow_positionalExponentFinsupp
          other.1 ho.1
  · have h := congrArg Prod.snd heq
    change positionalExponentFinsupp (C := C) pair.2 =
      positionalExponentFinsupp (C := C) other.2 at h
    calc
      pair.2 = finsuppExponentRow
          (positionalExponentFinsupp (C := C) pair.2) :=
        (finsuppExponentRow_positionalExponentFinsupp
          pair.2 hp.2).symm
      _ = finsuppExponentRow
          (positionalExponentFinsupp (C := C) other.2) :=
        congrArg finsuppExponentRow h
      _ = other.2 :=
        finsuppExponentRow_positionalExponentFinsupp
          other.2 ho.2

/-- The list of physically printed, distinct pairs has exactly the
symbolic antidiagonal convolution sum. The input contains a unary
degree marker that pays for the bounded split grid. -/
theorem boundedPositionalSplits_sum_eq_convolution
    {F : Type} [Field F]
    (power : ℕ) (target : BoundedMonomialExponent C power)
    (left right : (C →₀ ℕ) → F) :
    (((boundedPositionalSplitsProgram (Fintype.card C)).run
      (boundedExponentBinaryCoordinates power target,
        power)).map (fun rows =>
      left (positionalExponentFinsupp (C := C) rows.1) *
        right (positionalExponentFinsupp (C := C) rows.2))).sum =
    directCoefficientConvolution left right
      (boundedExponentFinsupp C power target) := by
  let rows := (boundedPositionalSplitsProgram
    (Fintype.card C)).run
      (boundedExponentBinaryCoordinates power target, power)
  let value : (C →₀ ℕ) × (C →₀ ℕ) → F :=
    fun pair => left pair.1 * right pair.2
  let decode := positionalSplitToFinsupp (C := C)
  have hnodup : rows.Nodup :=
    boundedPositionalSplitsProgram_nodup _ _ _
  have hinj : Set.InjOn decode ↑rows.toFinset :=
    boundedPositionalSplitToFinsupp_injOn power target
  calc
    (rows.map (fun row => value (decode row))).sum =
        rows.toFinset.sum (fun row => value (decode row)) :=
      (List.sum_toFinset _ hnodup).symm
    _ = (rows.toFinset.image decode).sum value :=
      (Finset.sum_image hinj).symm
    _ = directCoefficientConvolution left right
        (boundedExponentFinsupp C power target) := by
      rw [boundedPositionalSplits_image_eq_antidiagonal]
      rfl

end SymPlGH.Bridge
