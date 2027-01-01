module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJClosure
public import SymPlGH.Evaluation.Odd.Fine.PairCableProjection
public import SymPlGH.Evaluation.Odd.Fine.LiftPairOpening

/-!
# The total-zero pairs of the fine strands pass every word in the passing slot (Section 15)

Lemma 13.3 (an actual orthogonal projection fixing a nonzero transparent state passes a
passage), Section 15 (the opening of `P_DD` is `∑_a Π_a ⊗ Π_(-a)` on every common unit
component), Lemma 15.16.

* `FineCodeData.totalZeroPair_cable`: **`P_DD` of each fine strand passes the cable of every fine exchange over the
  pair** (`pairCableMat_comm_of_projection`, Lemma 13.3 at the palette);
* `FineCodeData.pairOpening_passCable`: opened at a component, the opening of `P_DD` passes the cable of the opened
  exchange over the pair (`pairMap_passCable`);
* `FineCut.pairsPass`: **at every fine cut the total-zero pairs of the two strands pass every word in the passing
  slot**, the input `PairsPass` of the closure of the comparison range under the product: on a letter it is the
  opened `P_DD` (`fineStrandComponent_pairOpening`), and on words it follows letter by letter;
* `FineCut.totalZero_pairMul`, `FineCut.jUncutRange_pairMul`, `FineCut.jMul_assoc`: at every fine cut the total-zero
  projections are kept by the product, which restricts to the range, and the product of the comparison code is
  associative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **`P_DD` of a fine strand passes the cable of every fine exchange over the pair** (Lemma 13.3):
the pair of the strand
`p` passing the strand `l`. -/
theorem totalZeroPair_cable (p l : Bool) :
    pairCableMat (d.exch p l) *
        (d.totalZeroPair p ⊗ₖ (1 : Matrix (FineProbeLabel S T l) (FineProbeLabel S T l) ℂ)) =
      ((1 : Matrix (FineProbeLabel S T l) (FineProbeLabel S T l) ℂ) ⊗ₖ d.totalZeroPair p) *
        pairCableMat (d.exch p l) := by
  have := d.nonempty p
  have := d.nonempty l
  exact pairCableMat_comm_of_projection (d.F.exchange p l) (d.F.isometry p) (d.F.isometry l) (d.F.wire p)
    (d.F.wire l) (d.totalZeroPair p) (d.totalZeroPair_hermitian p) (d.totalZeroPair_idem p)
    (d.totalZeroPair_fix p) (d.totalZeroPair_actual p) X.mirror X.conj X.keep X.edge X.left X.right (X.finite _)

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : d.codeFamily.SlotResolution sort k) {r : ℕ}
  {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- **The opened `P_DD` passes the cable of the opened exchange over the pair**, at a component. -/
theorem pairOpening_passCable (p l : Bool) :
    (d.pairOpening R hV hp pass p ▷ letterObj (openedLetters (d.strandLetters R hV hp pass)) l) ≫
        passCable (d.fineLetterPass R hV hp pass p l) (d.fineLetterPass R hV hp pass p l) =
      passCable (d.fineLetterPass R hV hp pass p l) (d.fineLetterPass R hV hp pass p l) ≫
        (letterObj (openedLetters (d.strandLetters R hV hp pass)) l ◁ d.pairOpening R hV hp pass p) :=
  pairMap_passCable R hV hp (pass p) (pass l) (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))
    (passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp _ _ (pass p) (pass p)) (pass l))
    (passesCarrier_tensor R hV hp _ _ (pass l) (passesCarrier_tensor R hV hp _ _ (pass p) (pass p)))
    (passesCarrier_tensor R hV hp _ _ (pass p) (pass l)) (passesCarrier_tensor R hV hp _ _ (pass l) (pass p))
    (passesCarrier_tensor R hV hp _ _ (pass p) (passesCarrier_tensor R hV hp _ _ (pass p) (pass l)))
    (passesCarrier_tensor R hV hp _ _ (pass p) (passesCarrier_tensor R hV hp _ _ (pass l) (pass p)))
    (passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp _ _ (pass p) (pass l)) (pass p))
    (passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp _ _ (pass l) (pass p)) (pass p))
    (d.exch_hom p l) (d.totalZeroPair_hom p) (d.totalZeroPair_cable p l)

end FineCodeData

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)
/-- The detector of a strand of a fine cut is the fine detector. -/
theorem crossings_Xs (p : Bool) : c.crossings.Xs p = d.fineDetector c.R c.hV c.hp c.pass p :=
  d.fineCutDetectors_X c.R c.hV c.hp c.pass c.hk c.full c.vacR c.vacL c.hzR c.hzL c.hmin p


/-- The total-zero pair of a strand passes every word, letter by letter. -/
theorem pairOpening_endoFlip (p : Bool) :
    ∀ T : BalObj (openedLetters (d.strandLetters c.R c.hV c.hp c.pass)),
      (DetectorPassage.cable (d.fineDetector c.R c.hV c.hp c.pass p)
        (d.fineDetector c.R c.hV c.hp c.pass p)).EndoFlip (d.pairOpening c.R c.hV c.hp c.pass p) T
  | ⟨.empty⟩ => DetectorPassage.endoFlip_unit _ _
  | ⟨.letter l⟩ => by
    unfold DetectorPassage.EndoFlip
    exact d.pairOpening_passCable c.R c.hV c.hp c.pass p l
  | ⟨.tensor U W⟩ => (pairOpening_endoFlip p ⟨U⟩).tensor (pairOpening_endoFlip p ⟨W⟩)

/-- **At every fine cut the total-zero pairs of the two strands pass every word in the passing
slot** (Lemma 13.3 for the
pair): the input of the closure of the comparison range under the product. On a letter the total-zero pair of the
strand is the opened `P_DD` (Section 15, `fineStrandComponent_pairOpening`). -/
theorem pairsPass : c.crossings.PairsPass := by
  intro p T
  cases p
  · have e := d.fineStrandComponent_pairOpening c.R c.hV c.hp c.pass c.full false c.hk c.vacL c.hzL c.hmin
    change (DetectorPassage.cable (d.fineDetector c.R c.hV c.hp c.pass false)
        (d.fineDetector c.R c.hV c.hp c.pass false)).EndoFlip
          (SymPlGH.Decision.Spaces.Words.gradeZeroPairs (GradedStrand.ofStrandComponent
            (d.fineStrandComponent c.R c.hV c.hp c.pass c.hk c.full false c.vacL c.hzL c.hmin)).proj) T
    have e' : (SymPlGH.Decision.Spaces.Words.gradeZeroPairs (GradedStrand.ofStrandComponent
        (d.fineStrandComponent c.R c.hV c.hp c.pass c.hk c.full false c.vacL c.hzL c.hmin)).proj :
          (d.fineDetector c.R c.hV c.hp c.pass false).obj ⊗ (d.fineDetector c.R c.hV c.hp c.pass false).obj ⟶
            (d.fineDetector c.R c.hV c.hp c.pass false).obj ⊗ (d.fineDetector c.R c.hV c.hp c.pass false).obj) =
        d.pairOpening c.R c.hV c.hp c.pass false := e.symm
    rw [e']
    exact c.pairOpening_endoFlip false T
  · have e := d.fineStrandComponent_pairOpening c.R c.hV c.hp c.pass c.full true c.hk c.vacR c.hzR c.hmin
    change (DetectorPassage.cable (d.fineDetector c.R c.hV c.hp c.pass true)
        (d.fineDetector c.R c.hV c.hp c.pass true)).EndoFlip
          (SymPlGH.Decision.Spaces.Words.gradeZeroPairs (GradedStrand.ofStrandComponent
            (d.fineStrandComponent c.R c.hV c.hp c.pass c.hk c.full true c.vacR c.hzR c.hmin)).proj) T
    have e' : (SymPlGH.Decision.Spaces.Words.gradeZeroPairs (GradedStrand.ofStrandComponent
        (d.fineStrandComponent c.R c.hV c.hp c.pass c.hk c.full true c.vacR c.hzR c.hmin)).proj :
          (d.fineDetector c.R c.hV c.hp c.pass true).obj ⊗ (d.fineDetector c.R c.hV c.hp c.pass true).obj ⟶
            (d.fineDetector c.R c.hV c.hp c.pass true).obj ⊗ (d.fineDetector c.R c.hV c.hp c.pass true).obj) =
        d.pairOpening c.R c.hV c.hp c.pass true := e.symm
    rw [e']
    exact c.pairOpening_endoFlip true T

/-- **At every fine cut the total-zero projections of the two pairs are kept by the product.** -/
theorem totalZero_pairMul :
    (c.strands.totalZero ⊗ₘ c.strands.totalZero) ≫ c.crossings.pairMulRaw ≫ c.strands.totalZero =
      (c.strands.totalZero ⊗ₘ c.strands.totalZero) ≫ c.crossings.pairMulRaw :=
  c.crossings.totalZero_pairMul c.pairsPass

/-- **At every fine cut the product of two elements of the range lies in the range.** -/
theorem jUncutRange_pairMul :
    (c.vacuum.jUncutRange ⊗ₘ c.vacuum.jUncutRange) ≫ c.crossings.pairMulRaw ≫ c.vacuum.jUncutRange =
      (c.vacuum.jUncutRange ⊗ₘ c.vacuum.jUncutRange) ≫ c.crossings.pairMulRaw :=
  c.vacuum.jUncutRange_pairMul c.pairsPass

/-- **At every fine cut the product of the comparison code is associative.** -/
theorem jMul_assoc :
    (c.vacuum.jMul ▷ (c.strands.hostObj ⊗ c.strands.hostObj)) ≫ c.vacuum.jMul =
      (α_ (c.strands.hostObj ⊗ c.strands.hostObj) (c.strands.hostObj ⊗ c.strands.hostObj)
          (c.strands.hostObj ⊗ c.strands.hostObj)).hom ≫
        ((c.strands.hostObj ⊗ c.strands.hostObj) ◁ c.vacuum.jMul) ≫ c.vacuum.jMul :=
  c.vacuum.jMul_assoc c.pairsPass

end FineCut

end SymPlGH.Evaluation.Odd.Fine
