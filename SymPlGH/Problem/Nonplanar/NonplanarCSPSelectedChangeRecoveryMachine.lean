module

public import SymPlGH.Bridge.Challenge.ChallengePositiveMomentRecoveryVector
public import SymPlGH.Bridge.Challenge.ChallengeFieldListSum
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Core.Finite.FinitePowerSums
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
/-!
# Fixed-field changed-value recovery from positive moments

The input supplies distinct nonzero candidate nodes, the equally
ordered positive-moment oracle answers, and the value change evaluated
on those nodes. A physical list of images pays for the final products.
Missing moments or images receive the total fallback zero.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- Source-paid fixed-field recovery of a changed partition sum from
positive moments and an aligned list of changed candidate values. -/
noncomputable def selectedChangeRecoveryProgram
    (P : Presentation d) :
    Program ((List P.K × List P.K) × List P.K) P.K
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding (valueBitEncoding P))
          (listBitEncoding (valueBitEncoding P)))
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let V := valueBitEncoding P
  let R := listBitEncoding V
  let context := prodBitEncoding R R
  let nodesAndMoments := projectFirst context R
  let images := projectSecond context R
  let counts := (bitizedPositiveMomentCountRecoveryProgram P).comp
    nodesAndMoments
  let pairs := (zipFramedListsWithDefault V V 0).comp
    (images.fanout counts)
  exact (bitizedFieldListSumProgram P).comp
    ((mapFramedList (bitizedFieldMultiplicationProgram P)).comp pairs)

/-- The selected change recovery program weights each changed image by the corresponding
    coefficient recovered from the positive moments. -/
@[simp] theorem selectedChangeRecoveryProgram_run
    (P : Presentation d)
    (nodes moments images : List P.K) :
    (selectedChangeRecoveryProgram P).run
        ((nodes, moments), images) =
      (images.mapIdx fun index image =>
        image *
          ((bitizedPositiveMomentCountRecoveryProgram P).run
            (nodes, moments))[index]?.getD 0).sum := by
  simp [selectedChangeRecoveryProgram]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  apply congrArg List.sum
  apply List.ofFn_inj.mpr
  funext i
  exact bitizedFieldMultiplicationProgram_run P _ _

end SymPlGH.Problem
