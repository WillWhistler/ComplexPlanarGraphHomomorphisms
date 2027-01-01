module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedSourceBounds

/-!
# Polynomial size of a repeated-scope physical factor

The repeated factor has a quartic structural bound. The coefficient
depends only on the fixed palette resources; the variable argument is
the bit length of the public CSP instance.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- The route step budget, uniform across the shrinking fold, is
cubic in an upper bound for its source width. -/
theorem FixedActualCSPRoutingResources.routedUniformItemBudget_le_sourceCube
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (width sourceSize : ℕ) (hwidth : width ≤ sourceSize) :
    R.routedUniformItemBudget width ≤
      (40 + 4 * R.crossing.val.itemCount +
        3 * R.inverseCrossing.val.itemCount +
        R.inverseCurl.val.itemCount) * (sourceSize + 1) ^ 3 := by
  let S := sourceSize + 1
  let a := R.crossing.val.itemCount
  let b := R.inverseCrossing.val.itemCount
  let c := R.inverseCurl.val.itemCount
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hw : width ≤ S := by dsimp [S]; omega
  have hlinear : width ≤ S ^ 3 := by
    have hpow : S ≤ S ^ 3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right
        hS (by omega : 1 ≤ 3)
    omega
  have hword : width * (2 * width + 1) ≤ S * (3 * S) :=
    Nat.mul_le_mul hw (by omega : 2 * width + 1 ≤ 3 * S)
  have hlocal (k : ℕ) : 4 * width + k ≤ (4 + k) * S := by
    have hk := Nat.mul_le_mul_left 4 hw
    have hkS := Nat.mul_le_mul_left k hS
    nlinarith
  have hroute (k : ℕ) :
      width * (2 * width + 1) * (4 * width + k) ≤
        3 * (4 + k) * S ^ 3 := by
    calc
      _ ≤ (S * (3 * S)) * ((4 + k) * S) :=
        Nat.mul_le_mul hword (hlocal k)
      _ = 3 * (4 + k) * S ^ 3 := by ring
  have hcross := hroute a
  have hinverse := hroute b
  have hone : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS
  change
    (4 * width + width * (2 * width + 1) * (4 * width + a)) +
    (4 * width + width * (2 * width + 1) * (4 * width + b)) +
    8 * width + a + c ≤
      (40 + 4 * a + 3 * b + c) * S ^ 3
  nlinarith

/-- One fixed quartic coefficient for a complete repeated-scope
factor, including both global routes and the shrinking fold. -/
noncomputable def FixedActualCSPRoutingResources.repeatedGeneratorCoefficient
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) : ℕ :=
  108 + R.seedItemBudget +
    10 * R.crossing.val.itemCount +
    9 * R.inverseCrossing.val.itemCount +
    R.inverseCurl.val.itemCount

/-- The two-width generator budget is quartic in any common upper
bound on the global and occurrence widths. -/
theorem FixedActualCSPRoutingResources.repeatedGeneratorBudget_le_sourceFourth
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (globalWidth occurrenceWidth sourceSize : ℕ)
    (hglobal : globalWidth ≤ sourceSize)
    (hoccurrence : occurrenceWidth ≤ sourceSize) :
    R.repeatedGeneratorBudget globalWidth occurrenceWidth ≤
      R.repeatedGeneratorCoefficient * (sourceSize + 1) ^ 4 := by
  let S := sourceSize + 1
  let cube := S ^ 3
  let fourth := S ^ 4
  let a := R.crossing.val.itemCount
  let b := R.inverseCrossing.val.itemCount
  let c := R.inverseCurl.val.itemCount
  let seed := R.seedItemBudget
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hcube : cube ≤ fourth := by
    dsimp [cube, fourth]
    exact Nat.pow_le_pow_right hS (by omega : 3 ≤ 4)
  have hone : 1 ≤ fourth := Nat.one_le_pow 4 S hS
  have hwidth : globalWidth ≤ fourth := by
    have hlinear : S ≤ fourth := by
      simpa only [pow_one] using Nat.pow_le_pow_right
        hS (by omega : 1 ≤ 4)
    dsimp [S] at hlinear
    omega
  have hocc : occurrenceWidth ≤ S := by dsimp [S]; omega
  have hrouteA := actualTableRouteItemBound_le_sourceCube
    globalWidth a sourceSize hglobal
  have hrouteB := actualTableRouteItemBound_le_sourceCube
    globalWidth b sourceSize hglobal
  change actualTableRouteItemBound globalWidth a ≤
    (16 + 3 * a) * cube at hrouteA
  change actualTableRouteItemBound globalWidth b ≤
    (16 + 3 * b) * cube at hrouteB
  have huniform := R.routedUniformItemBudget_le_sourceCube
    occurrenceWidth sourceSize hoccurrence
  change R.routedUniformItemBudget occurrenceWidth ≤
    (40 + 4 * a + 3 * b + c) * cube at huniform
  have hfold := Nat.mul_le_mul hocc huniform
  have hfold' :
      occurrenceWidth * R.routedUniformItemBudget occurrenceWidth ≤
        (40 + 4 * a + 3 * b + c) * fourth := by
    calc
      _ ≤ S * ((40 + 4 * a + 3 * b + c) * cube) := hfold
      _ = (40 + 4 * a + 3 * b + c) * fourth := by
        dsimp [cube, fourth]
        ring
  change
    actualTableRouteItemBound globalWidth a +
      (seed + occurrenceWidth *
        R.routedUniformItemBudget occurrenceWidth +
        (16 + 3 * a) * (occurrenceWidth + 1) ^ 3 +
        (16 + 3 * b) * (occurrenceWidth + 1) ^ 3) +
      4 * globalWidth +
      actualTableRouteItemBound globalWidth b ≤
        (108 + seed + 10 * a + 9 * b + c) * fourth
  have hoccCube : (occurrenceWidth + 1) ^ 3 ≤ cube := by
    exact Nat.pow_le_pow_left (by omega : occurrenceWidth + 1 ≤ S) 3
  nlinarith [Nat.mul_le_mul_left (16 + 3 * a) hoccCube,
    Nat.mul_le_mul_left (16 + 3 * b) hoccCube,
    Nat.mul_le_mul_left (16 + 3 * a) hcube,
    Nat.mul_le_mul_left (16 + 3 * b) hcube,
    Nat.mul_le_mul_left seed hone,
    Nat.mul_le_mul_left 4 hwidth,
    Nat.mul_le_mul_left (16 + 3 * a) hcube,
    Nat.mul_le_mul_left (16 + 3 * b) hcube]

end SymPlGH.Bridge
