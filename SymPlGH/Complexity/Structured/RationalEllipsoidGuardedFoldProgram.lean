module

public import SymPlGH.Complexity.Structured.RationalEllipsoidGuardedStepProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Costed fold of guarded rational ellipsoid cuts

Each supplied cut-normal row drives the source-paid guarded central
step, while a physical unit marker records completion. A generic
unary cap makes the complete fold a standard polynomial-time TM2
on every encoded input. Exactness is proved separately from the
geometric and state-size invariants of valid cut sequences.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalEllipsoidGuardedFoldProgram.QL := listBitEncoding ratBitEncoding
open RationalEllipsoidGuardedFoldProgram
abbrev RationalEllipsoidGuardedFoldProgram.QLL := listBitEncoding QL
abbrev RationalEllipsoidGuardedFoldProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidGuardedFoldProgram.Shape := prodBitEncoding QL QLL
abbrev RationalEllipsoidGuardedFoldProgram.State := prodBitEncoding Shape UL
abbrev RationalEllipsoidGuardedFoldProgram.Source := inputEncoding State QL

/-- One physically framed cut-normal row advances the rational
center and shape and appends one completion marker. -/
noncomputable def rationalEllipsoidGuardedFoldClient :
    Program
      (((List ℚ × List (List ℚ)) × List Unit) ×
        List ℚ)
      ((List ℚ × List (List ℚ)) × List Unit)
      (prodBitEncoding State QL) State := by
  let old := projectFirst State QL
  let normal := projectSecond State QL
  let shape := (projectFirst Shape UL).comp old
  let completed := (projectSecond Shape UL).comp old
  let update := rationalEllipsoidGuardedStepProgram.comp
    (shape.fanout (normal.fanout completed))
  let one := constant (prodBitEncoding State QL) UL [()]
  let nextCompleted :=
    (appendFramedList unitBitEncoding).comp
      (completed.fanout one)
  exact update.fanout nextCompleted

/-- The client performs one guarded central cut along the normal and records one completed marker. -/
@[simp] theorem rationalEllipsoidGuardedFoldClient_run
    (center : List ℚ) (shape : List (List ℚ))
    (completed : List Unit) (normal : List ℚ) :
    rationalEllipsoidGuardedFoldClient.run
        (((center, shape), completed), normal) =
      (rationalEllipsoidGuardedStepProgram.run
        ((center, shape), (normal, completed)),
        completed ++ [()]) := by
  simp [rationalEllipsoidGuardedFoldClient]

/-- A total standard-TM2 guarded-cut fold under a supplied unary
payload cap. Malformed or oversized states trigger the capped host's
fixed reset payload. -/
noncomputable def rationalEllipsoidGuardedCappedFold :
    Program
      ((ℕ × ((List ℚ × List (List ℚ)) ×
        List Unit)) × List (List ℚ))
      (ℕ × ((List ℚ × List (List ℚ)) ×
        List Unit))
      (inputEncoding
        (cappedThreadStateEncoding State) QL)
      (cappedThreadStateEncoding State) :=
  cappedThreadFold State QL
    rationalEllipsoidGuardedFoldClient
    (([], []), [])

/-- The cap is printed in unary from the complete initial state
and supplied normal schedule before invoking the costed fold. -/
noncomputable def rationalEllipsoidGuardedSourceFold
    (capConstant capExponent : ℕ) :
    Program
      (((List ℚ × List (List ℚ)) × List Unit) ×
        List (List ℚ))
      ((List ℚ × List (List ℚ)) × List Unit)
      Source State := by
  let initial := projectFirst State (listBitEncoding QL)
  let normals := projectSecond State (listBitEncoding QL)
  let cap := physicalMonomialBudget Source
    capConstant capExponent
  let input := (cap.fanout initial).fanout normals
  exact (projectSecond unaryNatBitEncoding State).comp
    (rationalEllipsoidGuardedCappedFold.comp input)

/-- The source-paid fold runs the guarded capped fold with the cap printed from the input size. -/
@[simp] theorem rationalEllipsoidGuardedSourceFold_run
    (capConstant capExponent : ℕ)
    (initial : (List ℚ × List (List ℚ)) × List Unit)
    (normals : List (List ℚ)) :
    (rationalEllipsoidGuardedSourceFold
      capConstant capExponent).run
        (initial, normals) =
      (rationalEllipsoidGuardedCappedFold.run
        ((capConstant *
            (Source.size (initial, normals) + 1) ^
              capExponent,
          initial), normals)).2 := by
  change (rationalEllipsoidGuardedCappedFold.run
      (((physicalMonomialBudget Source
        capConstant capExponent).run
          (initial, normals), initial), normals)).2 = _
  rw [physicalMonomialBudget_run]

end SymPlGH.Complexity.Structured
