module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJDiagComm
public import SymPlGH.Evaluation.Odd.Record.FineCutDiagPoint
public import SymPlGH.Evaluation.Odd.Fine.SelfMonodromyGrades

/-!
# The diagonal ideal of the comparison code is braided commutative on the carriers of a fine cut (Lemma 15.17)

Lemmas 13.19 and 15.17 (the opening of natural maps at a cut), Lemma 15.17 (the monodromy has its coefficients
in the code).

At a fine cut, with `cPairCross` the passage of a pair of host letters through a pair and `cJDiagMul` the product
with the diagonal of the centre on the left, both on the carriers: on two elements of the range `J′`, `cJDiagMul`
after the product is the same with and without `cPairCross` (`FineCut.cJRange_pairCross_jDiagMul`), the opening of
`CutVacuumCentre.jUncutRange_pairCross_jDiagMul` (the monodromy of the fine cut is graded).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The passage of a pair of host letters through a pair, on the carriers.** -/
def cPairCross : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) :=
  (α_ (c.cHost ⊗ c.cHost) c.cHost c.cHost).inv ≫ (c.cHostCable3 ▷ c.cHost) ≫
    (α_ c.cHost (c.cHost ⊗ c.cHost) c.cHost).hom ≫ (c.cHost ◁ c.cHostCable3) ≫
    (α_ c.cHost c.cHost (c.cHost ⊗ c.cHost)).inv

/-- **The product with the diagonal of the centre on the left, on the carriers**: the insertion of the diagonal
between the two letters. -/
def cJDiagMul : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost :=
  RangeCentre.insertMul c.cHostMul c.cJDiag

/-- The crossing of the pairs opens to the carrier map `cPairCross`. -/
theorem opens_pairCross : c.Op c.crossings.pairCross c.cPairCross := by
  unfold CutCrossingsCore.pairCross FineCut.cPairCross
  rw [DetectorPassage.tensor]
  have hh := (Opens.associator_inv _ _ _).comp ((c.opens_hostCable3.whiskerRight _).comp
    ((Opens.associator _ _ _).comp ((c.opens_hostCable3.whiskerLeft _).comp (Opens.associator_inv _ _ _))))
  exact hh

/-- The product of the diagonal ideal of the comparison code opens to the carrier map `cJDiagMul`. -/
theorem opens_jDiagMul : c.Op c.vacuum.jDiagMul c.cJDiagMul := by
  unfold CutVacuumCentre.jDiagMul FineCut.cJDiagMul RangeCentre.insertMul
  have hh := ((((Opens.rightUnitor_inv _).comp (c.opens_jDiag.whiskerLeft _)).whiskerRight _).comp
    ((Opens.associator _ _ _).comp (((Opens.associator _ _ _).whiskerLeft _).comp
      ((Opens.associator_inv _ _ _).comp (c.opens_hostMul.tensor c.opens_hostMul)))))
  exact hh

/-- **The diagonal ideal of the comparison code is braided commutative on the carriers** (Lemma 15.17). -/
theorem cJRange_pairCross_jDiagMul :
    (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairCross ≫ c.cPairMulRaw ≫ c.cJDiagMul =
      (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJDiagMul := by
  have h1 := (c.opens_jUncutRange.tensor c.opens_jUncutRange).comp
    (c.opens_pairCross.comp (c.opens_pairMulRaw.comp c.opens_jDiagMul))
  have h2 := (c.opens_jUncutRange.tensor c.opens_jUncutRange).comp (c.opens_pairMulRaw.comp c.opens_jDiagMul)
  exact Opens.eq c.r_pos h1 h2 (c.vacuum.jUncutRange_pairCross_jDiagMul
    (d.fineCutCrossings_monodromyGraded c.R c.hV c.hp c.pass c.hk c.full c.vacR c.vacL c.hzR c.hzL c.hmin))

end FineCut

end SymPlGH.Evaluation.Odd.Fine
