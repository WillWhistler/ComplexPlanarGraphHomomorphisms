module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedPendantMacros
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroGauge
public import SymPlGH.Problem.TwoSorted.TwoSortedPeriodicMacroLabels
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# A costed closed query using actual framed pendants

Read degree residues and literal one-table labels, print the selected
actual rooted macros, and recover the value with their fixed inverse
scalars. The source uses its full framed degree law.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R}

namespace FramedPendantMacroTables

variable (S : FramedPendantMacroTables D)

private abbrev slots (D : FramedProductData P R) :=
  periodicSlotPresentation D.presentation D.leftPeriod D.rightPeriod

private abbrev LeftSlot := Fin (slots D).leftFields.length
private abbrev RightSlot := Fin (slots D).rightFields.length

private def leftTemplate (i : LeftSlot (D := D)) : MarkedRootedMacro R false S.same S.opposite :=
  let taken := (periodicLeftSlotNumber D.leftPeriod D.rightPeriod D.presentation).symm i
  S.left taken.1 taken.2

private def rightTemplate (i : RightSlot (D := D)) : MarkedRootedMacro R true S.same S.opposite :=
  let taken := (periodicRightSlotNumber D.leftPeriod D.rightPeriod D.presentation).symm i
  S.right taken.1 taken.2

private def leftFactor (i : LeftSlot (D := D)) : P.field.K :=
  let taken := (periodicLeftSlotNumber D.leftPeriod D.rightPeriod D.presentation).symm i
  S.leftScalar taken.1 taken.2

private def rightFactor (i : RightSlot (D := D)) : P.field.K :=
  let taken := (periodicRightSlotNumber D.leftPeriod D.rightPeriod D.presentation).symm i
  S.rightScalar taken.1 taken.2

private abbrev choices (input : SingleResidueInput D.residuePalette) :=
  input.periodicMacroLabels D.leftPeriod D.rightPeriod D.leftPeriodPositive D.rightPeriodPositive

private theorem left_grade (input : SingleResidueInput D.residuePalette)
    (i : Fin input.val.graph.val.leftVertices) :
    D.residuePalette.left_grade (input.literalLeftLabel i) = input.val.graph.val.leftDegree i % D.leftFramedOrder := by
  obtain ⟨m,hm,grade⟩ := input.property.1 i
  have same : m = input.literalLeftLabel i := List.singleton_inj.mp
    (hm.symm.trans (input.leftMarks_eq_literalSingleton i))
  exact same ▸ grade

private theorem right_grade (input : SingleResidueInput D.residuePalette)
    (i : Fin input.val.graph.val.rightVertices) :
    D.residuePalette.right_grade (input.literalRightLabel i) = input.val.graph.val.rightDegree i % D.rightFramedOrder := by
  obtain ⟨m,hm,grade⟩ := input.property.2 i
  have same : m = input.literalRightLabel i := List.singleton_inj.mp
    (hm.symm.trans (input.rightMarks_eq_literalSingleton i))
  exact same ▸ grade

abbrev TwoSortedFramedPendantFiniteQuery.ValueBits (F : ExactFieldPresentation) : BitEncoding F.K :=
  valueBitEncoding F.toValueCodecPresentation
open TwoSortedFramedPendantFiniteQuery

/-- The polynomial-time program sending `labels` to `labels.map (fun i => (scalar i)⁻¹)`. -/
def inverseScalarList {n : ℕ} (F : ExactFieldPresentation) (scalar : Fin n → F.K) :
    Program (List (Fin n)) (List F.K) (listBitEncoding (finBitEncoding n))
      (listBitEncoding (ValueBits F)) :=
  mapFramedList ((fixedFiniteValueTableProgram (finBitEncoding n) (ValueBits F)
    (List.ofFn fun i : Fin n => i) (fun i => (scalar i)⁻¹) 1).transport
      (fun i => (scalar i)⁻¹) (fun i => fixedFiniteValueTableProgram_mem _ _ _ _ _ i
        (List.mem_ofFn.mpr ⟨i,rfl⟩)))

/-- The inverse scalar program maps each label to the inverse of its scalar. -/
theorem inverseScalarList_run {n : ℕ} (F : ExactFieldPresentation)
    (scalar : Fin n → F.K) (labels : List (Fin n)) :
    (inverseScalarList F scalar).run labels = labels.map (fun i => (scalar i)⁻¹) := by
  rfl

private theorem ofFn_castLabels {A B : Type*} (labels : List A) {size : ℕ}
    (correct : labels.length = size) (f : A → B) :
    List.ofFn (fun i : Fin size => f (labels.get (Fin.cast correct.symm i))) = labels.map f := by
  subst size
  exact List.ofFn_getElem_eq_map labels f

end FramedPendantMacroTables

end SymPlGH.TwoSorted
