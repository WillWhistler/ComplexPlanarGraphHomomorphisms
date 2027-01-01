module

public import SymPlGH.Bridge.Challenge.ChallengeFieldArithmetic
public import SymPlGH.Statement.CoordinateBoundArithmetic
public import SymPlGH.Statement.CoordinateVariableProductSize
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Exact three-coordinate matrix powers with unary input

The three field coordinates are updated by a fixed matrix. At every
length, their rational coordinates have a shared denominator.
Denominator and numerator bounds are fixed-base powers, so each
intermediate exact field vector has linearly bounded bit size.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Matrix

noncomputable section

variable {d : ℕ} (P : Presentation d)

abbrev MatrixThree := Matrix (Fin 3) (Fin 3) P.K
abbrev VectorThree := Fin 3 → P.K

def orbitWeights (M : MatrixThree P) (v : VectorThree P) : Finset P.K := by
  classical
  exact Finset.univ.image (fun ij : Fin 3 × Fin 3 => M ij.1 ij.2) ∪ Finset.univ.image v

abbrev commonOrbitDen (M : MatrixThree P) (v : VectorThree P) :=
  commonDenominator (P.heightValues (orbitWeights P M v))

abbrev commonOrbitNum (M : MatrixThree P) (v : VectorThree P) :=
  commonNumeratorBound (P.heightValues (orbitWeights P M v))

abbrev orbitInitialNum (M : MatrixThree P) (v : VectorThree P) :=
  commonOrbitNum P M v * (P.dimension * commonOrbitNum P M v)

abbrev orbitNumFactor (M : MatrixThree P) (v : VectorThree P) :=
  3 * (P.dimension * commonOrbitNum P M v)

private theorem orbitWeight_matrix (M : MatrixThree P) (v : VectorThree P) (i j : Fin 3) :
    M i j ∈ orbitWeights P M v := by
  classical
  unfold orbitWeights
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩)

private theorem orbitWeight_initial (M : MatrixThree P) (v : VectorThree P) (i : Fin 3) :
    v i ∈ orbitWeights P M v := by
  classical
  unfold orbitWeights
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

private theorem orbit_coordinate_bound (M : MatrixThree P) (v : VectorThree P) (n : ℕ) (i : Fin 3) :
    P.CoordinateBound
      (commonOrbitDen P M v ^ (n + 2))
      (orbitInitialNum P M v * orbitNumFactor P M v ^ n)
      ((M ^ n *ᵥ v) i) := by
  induction n generalizing i with
  | zero =>
    have bound := P.coordinateBound_listProd (orbitWeights P M v) [v i] (by
      intro x member
      simp only [List.mem_singleton] at member
      subst x
      exact orbitWeight_initial P M v i)
    simpa [orbitInitialNum] using bound
  | succ n ih =>
    let E := commonOrbitDen P M v
    let B := commonOrbitNum P M v
    let C := orbitNumFactor P M v
    let I := orbitInitialNum P M v
    let bound := P.dimension * (I * C ^ n) * B
    have term (j : Fin 3) :
        P.CoordinateBound (E ^ (n + 2) * E) bound (M i j * (M ^ n *ᵥ v) j) :=
      Presentation.CoordinateBound.mul_left P (orbitWeights P M v)
        (orbitWeight_matrix P M v i j) (ih j)
    have combined := Presentation.CoordinateBound.add_same_denominator P
      (Presentation.CoordinateBound.add_same_denominator P (term 0) (term 1)) (term 2)
    have denom : E ^ (n + 2) * E = E ^ (n + 1 + 2) := by
      rw [← pow_succ]
    have numer : bound + bound + bound = I * C ^ (n + 1) := by
      dsimp [bound, C, B]
      rw [pow_succ]
      ring
    rw [denom, numer] at combined
    rw [pow_succ' M n, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact combined

def orbitHeightBits (M : MatrixThree P) (v : VectorThree P) : ℕ :=
  Nat.size (orbitInitialNum P M v) + Nat.size (orbitNumFactor P M v) +
    Nat.size (commonOrbitDen P M v) + 3

private def orbitCoordinateCap (M : MatrixThree P) (v : VectorThree P) (n : ℕ) : ℕ :=
  2 * (P.dimension * (3 * (orbitHeightBits P M v * (n + 2)) + 4) + 1)

private theorem orbitCoordinate_size_le (M : MatrixThree P) (v : VectorThree P)
    (n : ℕ) (i : Fin 3) :
    P.bitEncoding.size ((M ^ n *ᵥ v) i) ≤ orbitCoordinateCap P M v n := by
  let I := orbitInitialNum P M v
  let C := orbitNumFactor P M v
  let E := commonOrbitDen P M v
  have mulBits := natBitEncoding_size_mul_le I (C ^ n)
  simp only [natBitEncoding_size_eq_natSize] at mulBits
  have numerBits := natSize_pow_le C n
  have denomBits := natSize_pow_le E (n + 2)
  have height : Nat.size (I * C ^ n) + Nat.size (E ^ (n + 2)) + 1 ≤
      orbitHeightBits P M v * (n + 2) := by
    change _ ≤ (Nat.size I + Nat.size C + Nat.size E + 3) * (n + 2)
    simp only [Nat.add_mul, Nat.mul_add] at denomBits ⊢
    rw [Nat.mul_comm n (Nat.size C)] at numerBits
    rw [Nat.mul_comm n (Nat.size E)] at denomBits
    omega
  have size := P.fieldSize_le_of_coordinateBound (orbit_coordinate_bound P M v n i)
  exact size.trans (by
    unfold orbitCoordinateCap
    gcongr)

/-- The physical three-coordinate state over the original field. -/
abbrev ThreeOrbitState := P.K × P.K × P.K

/-- The bit encoding of `ThreeOrbitState P`. -/
abbrev threeOrbitStateBits : BitEncoding (ThreeOrbitState P) :=
  prodBitEncoding P.bitEncoding (prodBitEncoding P.bitEncoding P.bitEncoding)

/-- A three-coordinate vector as an orbit state. -/
def threeOrbitState (v : VectorThree P) : ThreeOrbitState P := (v 0, v 1, v 2)

private def orbitStateCap (M : MatrixThree P) (v : VectorThree P) (n : ℕ) : ℕ :=
  5 * orbitCoordinateCap P M v n + 2

private theorem orbitState_size_le (M : MatrixThree P) (v : VectorThree P)
    (n limit : ℕ) (within : n ≤ limit) :
    (threeOrbitStateBits P).size (threeOrbitState P (M ^ n *ᵥ v)) ≤ orbitStateCap P M v limit := by
  have bound (i : Fin 3) : P.bitEncoding.size ((M ^ n *ᵥ v) i) ≤ orbitCoordinateCap P M v limit :=
    (orbitCoordinate_size_le P M v n i).trans (by unfold orbitCoordinateCap; gcongr)
  unfold threeOrbitStateBits threeOrbitState orbitStateCap
  simp only [prodBitEncoding_size]
  have first := bound 0
  have second := bound 1
  have third := bound 2
  omega

abbrev BooleanCSPCaiFuGWThreeCoordinateOrbitProgram.Markers := List Unit
open BooleanCSPCaiFuGWThreeCoordinateOrbitProgram
abbrev BooleanCSPCaiFuGWThreeCoordinateOrbitProgram.markerBits := listBitEncoding unitBitEncoding

/-- Exact readout by one fixed three-coordinate row. -/
def threeOrbitReadProgram (row : VectorThree P) :
    Program (ThreeOrbitState P) P.K (threeOrbitStateBits P) P.bitEncoding := by
  let bits := threeOrbitStateBits P
  let tail := projectSecond P.bitEncoding (prodBitEncoding P.bitEncoding P.bitEncoding)
  let first := projectFirst P.bitEncoding (prodBitEncoding P.bitEncoding P.bitEncoding)
  let second := (projectFirst P.bitEncoding P.bitEncoding).comp tail
  let third := (projectSecond P.bitEncoding P.bitEncoding).comp tail
  let scale (c : P.K) (program : Program (ThreeOrbitState P) P.K bits P.bitEncoding) :=
    P.multiplicationProgram.comp ((constant bits P.bitEncoding c).fanout program)
  let add (first second : Program (ThreeOrbitState P) P.K bits P.bitEncoding) :=
    P.additionProgram.comp (first.fanout second)
  exact add (add (scale (row 0) first) (scale (row 1) second)) (scale (row 2) third)

/-- The orbit read program reads one row against a three-coordinate vector. -/
theorem threeOrbitReadProgram_exact (row v : VectorThree P) :
    (threeOrbitReadProgram P row).run (threeOrbitState P v) = row ⬝ᵥ v := by
  simp [threeOrbitReadProgram, threeOrbitState, dotProduct, Fin.sum_univ_three]

def BooleanCSPCaiFuGWThreeCoordinateOrbitProgram.orbitStepProgram (M : MatrixThree P) :
    Program (ThreeOrbitState P × Unit) (ThreeOrbitState P)
      (prodBitEncoding (threeOrbitStateBits P) unitBitEncoding) (threeOrbitStateBits P) :=
  let read (i : Fin 3) := threeOrbitReadProgram P (M i)
  ((read 0).fanout ((read 1).fanout (read 2))).comp (projectFirst (threeOrbitStateBits P) unitBitEncoding)

private theorem orbitStep_exact (M : MatrixThree P) (v : VectorThree P) :
    (orbitStepProgram P M).run (threeOrbitState P v, ()) = threeOrbitState P (M *ᵥ v) := by
  simp only [orbitStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    threeOrbitReadProgram_exact]
  rfl

private theorem orbitStateAfter (M : MatrixThree P) (v : VectorThree P) (markers : Markers) :
    stateAfter (orbitStepProgram P M).run (threeOrbitState P v) markers =
      threeOrbitState P (M ^ markers.length *ᵥ v) := by
  induction markers generalizing v with
  | nil => simp
  | cons marker markers ih =>
    cases marker
    change stateAfter (orbitStepProgram P M).run
      ((orbitStepProgram P M).run (threeOrbitState P v, ())) markers = _
    rw [orbitStep_exact, ih, Matrix.mulVec_mulVec]
    simp only [List.length_cons, pow_succ]

def orbitStateCapProgram (M : MatrixThree P) (v : VectorThree P) :
    Program Markers ℕ markerBits unaryNatBitEncoding := by
  let fixed := constant markerBits unaryNatBitEncoding
  let add (p q : Program Markers ℕ markerBits unaryNatBitEncoding) := addUnary.comp (p.fanout q)
  let mul (p q : Program Markers ℕ markerBits unaryNatBitEncoding) := mulUnary.comp (p.fanout q)
  let length := framedListLengthUnary unitBitEncoding
  let height := mul (fixed (orbitHeightBits P M v)) (add length (fixed 2))
  let coordinate := mul (fixed 2)
    (add (mul (fixed P.dimension) (add (mul (fixed 3) height) (fixed 4))) (fixed 1))
  exact add (mul (fixed 5) coordinate) (fixed 2)

private theorem orbitStateCapProgram_exact (M : MatrixThree P) (v : VectorThree P) (markers : Markers) :
    (orbitStateCapProgram P M v).run markers = orbitStateCap P M v markers.length := by
  simp [orbitStateCapProgram, orbitStateCap, orbitCoordinateCap]

/-- One unary marker pays for each exact matrix multiplication. -/
def threeCoordinateOrbitProgram (M : MatrixThree P) (v : VectorThree P) :
    Program Markers (ThreeOrbitState P) markerBits (threeOrbitStateBits P) :=
  let bits := threeOrbitStateBits P
  let initial := threeOrbitState P v
  let fold := cappedThreadFold bits unitBitEncoding (orbitStepProgram P M) initial
  let input := ((orbitStateCapProgram P M v).fanout (constant markerBits bits initial)).fanout
    (Program.identity markerBits)
  ((projectSecond unaryNatBitEncoding bits).comp fold).comp input

/-- The three-coordinate orbit program computes the orbit vectors. -/
theorem threeCoordinateOrbitProgram_exact (M : MatrixThree P) (v : VectorThree P) (markers : Markers) :
    (threeCoordinateOrbitProgram P M v).run markers = threeOrbitState P (M ^ markers.length *ᵥ v) := by
  let bits := threeOrbitStateBits P
  let step := orbitStepProgram P M
  let initial := threeOrbitState P v
  change ((cappedThreadFold bits unitBitEncoding step initial).run
    (((orbitStateCapProgram P M v).run markers, initial), markers)).2 = _
  rw [orbitStateCapProgram_exact]
  have prefixBound (consumed remaining : Markers) (split : markers = consumed ++ remaining) :
      bits.size (stateAfter step.run initial consumed) ≤ orbitStateCap P M v markers.length := by
    change bits.size (stateAfter (orbitStepProgram P M).run (threeOrbitState P v) consumed) ≤ _
    rw [orbitStateAfter]
    exact orbitState_size_le P M v _ _ (by simp [split])
  rw [cappedThreadFold_run_of_prefixBound bits unitBitEncoding step initial initial
    (orbitStateCap P M v markers.length) markers prefixBound]
  exact orbitStateAfter P M v markers

end

end SymPlGH.Bridge
