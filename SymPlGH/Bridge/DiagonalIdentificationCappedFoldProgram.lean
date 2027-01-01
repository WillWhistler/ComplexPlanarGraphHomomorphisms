module

public import SymPlGH.Bridge.DiagonalIdentificationFoldStepProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Costed bounded repetition of the identification step

The input scope suffix after the target-width prefix supplies exactly
one unit marker per required identification.
A unary cap bounds the complete evolving encoded state; the generic
capped threaded-list host resets on malformed runs exceeding that cap.
Exactness on a valid public scope follows once a source-paid prefix
bound is supplied.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev DiagonalIdentificationCappedFoldProgram.N := natBitEncoding
open DiagonalIdentificationCappedFoldProgram
abbrev DiagonalIdentificationCappedFoldProgram.L := listBitEncoding N
abbrev DiagonalIdentificationCappedFoldProgram.LL := listBitEncoding L
abbrev DiagonalIdentificationCappedFoldProgram.State := prodBitEncoding (prodBitEncoding N L) LL
abbrev DiagonalIdentificationCappedFoldProgram.Input :=
  prodBitEncoding unaryNatBitEncoding (prodBitEncoding N L)

/-- One marker is copied from every physical source-row frame. -/
noncomputable def numericIdentificationMarkersProgram :
    Program (List ℕ) (List Unit)
      L (listBitEncoding unitBitEncoding) :=
  mapFramedList (constant N unitBitEncoding ())

/-- The markers program lists one marker per entry of the row. -/
@[simp] theorem numericIdentificationMarkersProgram_run
    (row : List ℕ) :
    numericIdentificationMarkersProgram.run row =
      List.replicate row.length () := by
  simp only [numericIdentificationMarkersProgram,
    mapFramedList_run]
  induction row with
  | nil => rfl
  | cons value tail ih =>
      simpa [List.replicate_succ] using congrArg (List.cons ()) ih

/-- Standard-TM2 capped fold directly from a source row, target width,
and physically supplied unary cap. Its result is the complete state,
including all route tables and the current shortened row. -/
noncomputable def numericIdentificationCappedFoldProgram :
    Program (ℕ × (ℕ × List ℕ))
      ((ℕ × List ℕ) × List (List ℕ))
      Input State := by
  let cap : Program _ ℕ Input unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding (prodBitEncoding N L)
  let source : Program _ (ℕ × List ℕ) Input
      (prodBitEncoding N L) :=
    projectSecond unaryNatBitEncoding (prodBitEncoding N L)
  let target : Program _ ℕ Input N :=
    (projectFirst N L).comp source
  let row : Program _ (List ℕ) Input L :=
    (projectSecond N L).comp source
  let initial : Program _ ((ℕ × List ℕ) × List (List ℕ))
      Input State :=
    source.fanout (constant Input LL [])
  let markers : Program _ (List Unit) Input
      (listBitEncoding unitBitEncoding) :=
    numericIdentificationMarkersProgram.comp
      ((dropVariableFramedList N).comp (target.fanout row))
  let raw := (cappedThreadFold State unitBitEncoding
    numericIdentificationFoldStepProgram ((0, []), [])).comp
      ((cap.fanout initial).fanout markers)
  exact (projectSecond unaryNatBitEncoding State).comp raw

/-- If every ordinary prefix fits the supplied cap, the physical
program has exactly the ordinary finite-fold state. -/
theorem numericIdentificationCappedFoldProgram_exact
    (cap target : ℕ) (row : List ℕ)
    (hprefix : ∀ consumed remaining,
      List.replicate (row.drop target).length () =
        consumed ++ remaining →
      State.size
        (stateAfter numericIdentificationFoldStepProgram.run
          ((target, row), []) consumed) ≤ cap) :
    numericIdentificationCappedFoldProgram.run
        (cap, (target, row)) =
      foldWords numericIdentificationFoldStepProgram.run
        (((target, row), []),
          List.replicate (row.drop target).length ()) := by
  change ((cappedThreadFold State unitBitEncoding
    numericIdentificationFoldStepProgram ((0, []), [])).run
      ((cap, ((target, row), [])),
        numericIdentificationMarkersProgram.run
          (row.drop target))).2 = _
  rw [numericIdentificationMarkersProgram_run]
  rw [cappedThreadFold_run_of_prefixBound
    State unitBitEncoding numericIdentificationFoldStepProgram
    ((0, []), []) ((target, row), []) cap
    (List.replicate (row.drop target).length ()) hprefix]

end SymPlGH.Bridge
