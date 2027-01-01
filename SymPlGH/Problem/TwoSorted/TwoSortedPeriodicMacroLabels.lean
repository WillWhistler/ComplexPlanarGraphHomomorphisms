module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedSingletonMacroAdapter
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedLocalTransport
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugePeriodicWordSelector

/-!
# Costed template labels from a degree and a literal mark

The left and right finite labellings remember the vertex degree
residue and the source's singleton mark. The intermediate field
list enumerates copies of each source table by degree residue,
so the official fielded record machinery reads the same graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The presentation with each field repeated once per periodic slot. -/
def periodicSlotPresentation (P : Presentation l r) (leftPeriod rightPeriod : ℕ) : Presentation l r :=
  {P with
    leftFields := List.ofFn (fun i : Fin (leftPeriod * P.leftFields.length) =>
      P.leftFields.get (finProdFinEquiv.symm i : Fin leftPeriod × Fin P.leftFields.length).2)
    rightFields := List.ofFn (fun i : Fin (rightPeriod * P.rightFields.length) =>
      P.rightFields.get (finProdFinEquiv.symm i : Fin rightPeriod × Fin P.rightFields.length).2) }

variable (leftPeriod rightPeriod : ℕ)

/-- The numbering of left periodic slots by the left fields of the slot presentation. -/
def periodicLeftSlotNumber (P : Presentation l r) :
    (Fin leftPeriod × Fin P.leftFields.length) ≃
      Fin (periodicSlotPresentation P leftPeriod rightPeriod).leftFields.length :=
  finProdFinEquiv.trans (finCongr (by simp [periodicSlotPresentation]))

/-- The numbering of right periodic slots by the right fields of the slot presentation. -/
def periodicRightSlotNumber (P : Presentation l r) :
    (Fin rightPeriod × Fin P.rightFields.length) ≃
      Fin (periodicSlotPresentation P leftPeriod rightPeriod).rightFields.length :=
  finProdFinEquiv.trans (finCongr (by simp [periodicSlotPresentation]))

variable (leftPositive : 0 < leftPeriod) (rightPositive : 0 < rightPeriod)

/-- The labelled macro input of a single residue input, labelling each vertex by its degree slot
    and mark. -/
def SingleResidueInput.periodicMacroLabels (input : SingleResidueInput R) :
    LabelledMacroPlaneInput (periodicSlotPresentation P leftPeriod rightPeriod).leftFields.length
      (periodicSlotPresentation P leftPeriod rightPeriod).rightFields.length :=
  ⟨(input.val.graph,
    (List.ofFn fun v : Fin input.val.graph.val.leftVertices =>
      periodicLeftSlotNumber leftPeriod rightPeriod P
        (⟨input.val.graph.val.leftDegree v % leftPeriod,Nat.mod_lt _ leftPositive⟩,input.literalLeftLabel v),
    List.ofFn fun v : Fin input.val.graph.val.rightVertices =>
      periodicRightSlotNumber leftPeriod rightPeriod P
        (⟨input.val.graph.val.rightDegree v % rightPeriod,Nat.mod_lt _ rightPositive⟩,input.literalRightLabel v))),
    by simp⟩

/-- The periodic macro label of a left vertex is the slot of its degree residue and literal label. -/
theorem SingleResidueInput.periodicMacroLabels_left (input : SingleResidueInput R)
    (v : Fin input.val.graph.val.leftVertices) :
    (input.periodicMacroLabels leftPeriod rightPeriod leftPositive rightPositive).leftLabel v =
      periodicLeftSlotNumber leftPeriod rightPeriod P
        (⟨input.val.graph.val.leftDegree v % leftPeriod,Nat.mod_lt _ leftPositive⟩,input.literalLeftLabel v) := by
  simp [SingleResidueInput.periodicMacroLabels,LabelledMacroPlaneInput.leftLabel,List.get_eq_getElem,Fin.cast]

set_option backward.isDefEq.respectTransparency false in
/-- The compiled labels use the degree in the actual source graph and
the literal index in its singleton mark row. -/
theorem exists_periodicMacroLabelsProgram (R : ResiduePalette P) :
    ∃ program : Program (SingleResidueInput R)
      (LabelledMacroPlaneInput (periodicSlotPresentation P leftPeriod rightPeriod).leftFields.length
        (periodicSlotPresentation P leftPeriod rightPeriod).rightFields.length)
      (singleResidueBits R)
      (labelledMacroPlaneInputBits (periodicSlotPresentation P leftPeriod rightPeriod).leftFields.length
        (periodicSlotPresentation P leftPeriod rightPeriod).rightFields.length),
      ∀ input, program.run input = input.periodicMacroLabels leftPeriod rightPeriod leftPositive rightPositive := by
  let target := periodicSlotPresentation P leftPeriod rightPeriod
  let leftTable (k : Fin leftPeriod) (m : Fin P.leftFields.length) :=
    [periodicLeftSlotNumber leftPeriod rightPeriod P (k,m)]
  let rightTable (k : Fin rightPeriod) (m : Fin P.rightFields.length) :=
    [periodicRightSlotNumber leftPeriod rightPeriod P (k,m)]
  let leftMap (d : ℕ) (m : Fin P.leftFields.length) := leftTable ⟨d % leftPeriod,Nat.mod_lt _ leftPositive⟩ m
  let rightMap (d : ℕ) (m : Fin P.rightFields.length) := rightTable ⟨d % rightPeriod,Nat.mod_lt _ rightPositive⟩ m
  obtain ⟨leftWord,leftFP,leftRead⟩ := exists_periodicTypedFieldWordSelector leftPeriod P.leftFields.length
    target.leftFields.length leftPositive leftTable
  obtain ⟨rightWord,rightFP,rightRead⟩ := exists_periodicTypedFieldWordSelector rightPeriod P.rightFields.length
    target.rightFields.length rightPositive rightTable
  let ordinary := (degreeExpandedFieldedInputProgram P target leftMap rightMap
    leftWord rightWord leftFP rightFP leftRead rightRead).restrictInput (predicate := R.SingleLaw)
  let expanded (input : SingleResidueInput R) := degreeExpandedFieldedInput P target leftMap rightMap input.val
  have run (input : SingleResidueInput R) : ordinary.run input = expanded input :=
    degreeExpandedFieldedInputProgram_run P target leftMap rightMap leftWord rightWord leftFP rightFP
      leftRead rightRead input.val
  have leftMarks (input : SingleResidueInput R) (v : Fin input.val.graph.val.leftVertices) :
      (expanded input).leftMarks v =
        leftMap (input.val.graph.val.leftDegree v) (input.literalLeftLabel v) := by
    simp [expanded,degreeExpandedFieldedInput,input.leftMarks_eq_literalSingleton]
  have rightMarks (input : SingleResidueInput R) (v : Fin input.val.graph.val.rightVertices) :
      (expanded input).rightMarks v =
        rightMap (input.val.graph.val.rightDegree v) (input.literalRightLabel v) := by
    simp [expanded,degreeExpandedFieldedInput,input.rightMarks_eq_literalSingleton]
  have legal (input : SingleResidueInput R) : (freeResiduePalette target).SingleLaw (expanded input) := by
    constructor
    · intro v
      refine ⟨_,leftMarks input v,?_⟩
      exact (Nat.mod_one _).symm
    · intro v
      refine ⟨_,rightMarks input v,?_⟩
      exact (Nat.mod_one _).symm
  let words := ordinary.transport expanded run
  let singles := words.certifyOutput legal
  refine ⟨(singletonMacroAdapterProgram (freeResiduePalette target)).comp singles,fun input => ?_⟩
  change SingleResidueInput.toLabelledMacroPlaneInput
    (⟨expanded input,legal input⟩ : SingleResidueInput (freeResiduePalette target)) =
    input.periodicMacroLabels leftPeriod rightPeriod leftPositive rightPositive
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change List.ofFn (SingleResidueInput.literalLeftLabel (⟨expanded input,legal input⟩ :
        SingleResidueInput (freeResiduePalette target))) = _
      apply List.ofFn_inj.mpr
      funext v
      apply List.singleton_inj.mp
      rw [← SingleResidueInput.leftMarks_eq_literalSingleton]
      exact leftMarks input v
    · change List.ofFn (SingleResidueInput.literalRightLabel (⟨expanded input,legal input⟩ :
        SingleResidueInput (freeResiduePalette target))) = _
      apply List.ofFn_inj.mpr
      funext v
      apply List.singleton_inj.mp
      rw [← SingleResidueInput.rightMarks_eq_literalSingleton]
      exact rightMarks input v

end SymPlGH.TwoSorted
