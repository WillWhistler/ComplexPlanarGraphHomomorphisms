module

public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardCorrect
public import PlanarHom.LocalProductRecode

/-!
# Materialize the computed checkerboard at every original dart

The solver's sparse assignment is read at the numeric address of
each original map dart. The framed output keeps those addresses
with their exact bits and the solver's success bit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open PlanarHom.PlanarityParitySolver

abbrev N_blackFaceCheckerboardDartRows := natBitEncoding
abbrev B_blackFaceCheckerboardDartRows := boolBitEncoding
abbrev BlackFaceCheckerboardDartRows.R := listBitEncoding N_blackFaceCheckerboardDartRows
open BlackFaceCheckerboardDartRows
abbrev BlackFaceCheckerboardDartRows.A := assignmentCode.toFinEncoding
abbrev D_blackFaceCheckerboardDartRows := prodBitEncoding N_blackFaceCheckerboardDartRows N_blackFaceCheckerboardDartRows
/-- The bit encoding of checkerboard dart rows. -/
abbrev checkerboardDartRowBits := listBitEncoding (prodBitEncoding N_blackFaceCheckerboardDartRows B_blackFaceCheckerboardDartRows)
/-- The bit encoding of pairs of `B` and `checkerboardDartRowBits`. -/
abbrev checkerboardDartRowsBits := prodBitEncoding B_blackFaceCheckerboardDartRows checkerboardDartRowBits

open PlanarHom.Complexity in
def solverFields : Program (Bool × PlanarHom.PlanarityParitySolver.Assignment) (Bool × PlanarHom.PlanarityParitySolver.Assignment)
    checkerboardSolutionBits (prodBitEncoding B_blackFaceCheckerboardDartRows A) :=
  (PlanarHom.LocalProductRecode.fp_recode BitEncoding.bool assignmentCode).toLocalProgram _ (fun _ => rfl)

open PlanarHom.Complexity in
def lookupAtDart : Program (PlanarHom.PlanarityParitySolver.Assignment × ℕ) Bool (prodBitEncoding A N_blackFaceCheckerboardDartRows) B_blackFaceCheckerboardDartRows := by
  let X := BitEncoding.ofLocal (prodBitEncoding A N_blackFaceCheckerboardDartRows)
  have source : FP X assignmentCode Prod.fst :=
    (FP.ofLocalProgram (projectFirst A N_blackFaceCheckerboardDartRows)).transportOutput (fun _ => rfl)
  have index : FP X BitEncoding.nat Prod.snd :=
    (FP.ofLocalProgram (projectSecond A N_blackFaceCheckerboardDartRows)).transportOutput (fun _ => rfl)
  exact ((index.pair source).comp PlanarHom.PlanarityParitySolver.fp_lookup).toLocalProgram B_blackFaceCheckerboardDartRows (fun _ => rfl)

def dartRowEntry : Program (PlanarHom.PlanarityParitySolver.Assignment × (ℕ × ℕ)) (ℕ × Bool)
    (prodBitEncoding A D_blackFaceCheckerboardDartRows) (prodBitEncoding N_blackFaceCheckerboardDartRows B_blackFaceCheckerboardDartRows) := by
  let index := (projectFirst N_blackFaceCheckerboardDartRows N_blackFaceCheckerboardDartRows).comp (projectSecond A D_blackFaceCheckerboardDartRows)
  let bits := lookupAtDart.comp ((projectFirst A D_blackFaceCheckerboardDartRows).fanout index)
  exact index.fanout bits

/-- One framed row for each actual physical dart, including the
selected face orientation test on either side of an edge. -/
def numberedCheckerboardDartRowsProgram : Program (List ℕ × List ℕ)
    (Bool × List (ℕ × Bool)) checkerboardMapBits checkerboardDartRowsBits := by
  let solver := solverFields.comp numberedCheckerboardProgram
  let first := (projectFirst B_blackFaceCheckerboardDartRows A).comp solver
  let sparse := (projectSecond B_blackFaceCheckerboardDartRows A).comp solver
  let darts := (enumerateFramedList N_blackFaceCheckerboardDartRows).comp (projectFirst R R)
  exact first.fanout ((retainedWordRow dartRowEntry).comp (sparse.fanout darts))

/-- The materialized rows use no auxiliary numbering or
face-support assumption. -/
theorem numberedCheckerboardDartRowsProgram_exact (map : MapCode) :
    numberedCheckerboardDartRowsProgram.run (numericCheckerboardTables map) =
      ((numberedCheckerboardProgram.run (numericCheckerboardTables map)).1,
        List.ofFn (fun d : Fin map.dartCount => (d.val,computedCheckerboardBit map d))) := by
  let sparse := (numberedCheckerboardProgram.run (numericCheckerboardTables map)).2
  change ((numberedCheckerboardProgram.run (numericCheckerboardTables map)).1,
    (enumerateFramedList N_blackFaceCheckerboardDartRows).run (numericSuccessorTable map.rotation) |>.map (fun p => (p.1,lookup sparse p.1))) = _
  congr 1
  rw [enumerateFramedList_run]
  apply List.ext_getElem
  · simp [numericSuccessorTable]
  · intro i _ _
    simp only [List.getElem_map,List.getElem_mapIdx,List.getElem_ofFn]
    rfl

end SymPlGH.Record
