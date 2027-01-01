module

public import SymPlGH.Problem.Selected.SelectedFaceRecord
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import PlanarHom.PlanarityParityPolynomial
public import PlanarHom.SourceListRecode

/-!
# Computing the checkerboard of a numbered plane map

The two rows of equations preserve the bit on a face successor
and reverse it on the paired dart. The parity solver consumes
those explicit equations and returns its actual assignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open PlanarHom.PlanarityParitySolver

abbrev N_blackFaceCheckerboardProgram := natBitEncoding
abbrev Row_blackFaceCheckerboardProgram := listBitEncoding N_blackFaceCheckerboardProgram
abbrev Pair_blackFaceCheckerboardProgram := prodBitEncoding N_blackFaceCheckerboardProgram N_blackFaceCheckerboardProgram
/-- The bit encoding of pairs of `Row` and `Row`. -/
abbrev checkerboardMapBits := prodBitEncoding Row_blackFaceCheckerboardProgram Row_blackFaceCheckerboardProgram
/-- The bit encoding of checkerboard solutions. -/
abbrev checkerboardSolutionBits :=
  (PlanarHom.Complexity.BitEncoding.bool.prod assignmentCode).toFinEncoding

open PlanarHom.Complexity in
def checkerboardConstraintEntry (changed : Bool) :
    Program (ℕ × ℕ) Constraint Pair_blackFaceCheckerboardProgram constraintCode.toFinEncoding := by
  let X := BitEncoding.ofLocal Pair_blackFaceCheckerboardProgram
  have fst : FP X BitEncoding.nat Prod.fst :=
    (FP.ofLocalProgram (projectFirst N_blackFaceCheckerboardProgram N_blackFaceCheckerboardProgram)).transportOutput (fun _ => rfl)
  have snd : FP X BitEncoding.nat Prod.snd :=
    (FP.ofLocalProgram (projectSecond N_blackFaceCheckerboardProgram N_blackFaceCheckerboardProgram)).transportOutput (fun _ => rfl)
  have pair := fst.pair (snd.pair (PlanarHom.Complexity.fp_const X BitEncoding.bool changed))
  exact pair.toLocalProgram _ (fun _ => rfl)

def checkerboardConstraintRow (changed : Bool) :
    Program (List ℕ) (List Constraint) Row_blackFaceCheckerboardProgram (listBitEncoding constraintCode.toFinEncoding) :=
  (mapFramedList (checkerboardConstraintEntry changed)).comp (enumerateFramedList N_blackFaceCheckerboardProgram)

/-- Emit one equality and one disequality for every physical
original dart in the computed map. -/
def checkerboardConstraintsProgram : Program (List ℕ × List ℕ) (List Constraint)
    checkerboardMapBits (listBitEncoding constraintCode.toFinEncoding) :=
  (appendFramedList constraintCode.toFinEncoding).comp
    (((checkerboardConstraintRow false).comp faceSuccessorTableProgram).fanout
      ((checkerboardConstraintRow true).comp (projectSecond Row_blackFaceCheckerboardProgram Row_blackFaceCheckerboardProgram)))

private theorem checkerboardConstraintRow_run (changed : Bool) (targets : List ℕ) :
    (checkerboardConstraintRow changed).run targets =
      targets.mapIdx fun i target => (i,target,changed) := by
  simp only [checkerboardConstraintRow,Program.comp_run,enumerateFramedList_run,mapFramedList_run,
    ]
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_map,List.getElem_mapIdx]
    rfl

/-- The two rows refer to the actual face and pairing permutations. -/
theorem checkerboardConstraintsProgram_exact (map : MapCode) :
    checkerboardConstraintsProgram.run (numericSuccessorTable map.rotation,numericSuccessorTable map.pairing) =
      (List.ofFn fun d : Fin map.dartCount => (d.val,(map.faceRotation d).val,false)) ++
      (List.ofFn fun d : Fin map.dartCount => (d.val,(map.pairing d).val,true)) := by
  simp only [checkerboardConstraintsProgram,Program.comp_run,Program.fanout_run,appendFramedList_run,
    projectSecond_run,checkerboardConstraintRow_run]
  rw [faceSuccessorTableProgram_mapCode]
  have row (step : Fin map.dartCount → Fin map.dartCount) (changed : Bool) :
      (numericSuccessorTable step).mapIdx (fun i target => (i,target,changed)) =
      List.ofFn (fun i : Fin map.dartCount => (i.val,(step i).val,changed)) := by
    apply List.ext_getElem
    · simp [numericSuccessorTable]
    · intro i _ _
      simp only [numericSuccessorTable,List.getElem_mapIdx,List.getElem_ofFn]
  rw [row,row]

open PlanarHom.Complexity in
/-- Polynomial-time parity elimination on the encoded rotation
and pairing tables. The output includes the exact success bit. -/
def numberedCheckerboardProgram : Program (List ℕ × List ℕ) (Bool × PlanarHom.PlanarityParitySolver.Assignment)
    checkerboardMapBits checkerboardSolutionBits :=
  ((PlanarHom.SourceListRecode.fp_recode constraintCode).comp fp_computed).toLocalProgram _ (fun _ => rfl) |>.comp
    checkerboardConstraintsProgram

/-- The numbered checkerboard program computes the checkerboard constraints of the tables. -/
@[simp] theorem numberedCheckerboardProgram_run (tables : List ℕ × List ℕ) :
    numberedCheckerboardProgram.run tables = computed (checkerboardConstraintsProgram.run tables) := rfl

end SymPlGH.Record
