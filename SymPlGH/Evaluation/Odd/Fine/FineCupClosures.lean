module

public import SymPlGH.Evaluation.Odd.Fine.FlatCupClosures
public import SymPlGH.Evaluation.Odd.Fine.FineCutVacuumRange

/-!
# The equal closures of the fine strand cups (Lemma 15.17)

The proof of Lemma 15.17 (the fine cups are native trace cups. The two positive closures
agree by the block trace calculation, with the fine reference in place of `R`).

At a passing component of the two opened fine strands, for any crossings of the fine cut, the two closures of
an arrow `f` of a strand natural for both detectors on the strand cup are natural endomorphisms of the unit, so
scalars (`CutCrossings.scalar`). The opened strand is a special dagger Frobenius algebra on its letter whose
unit columns have Gram `|Y|` and whose letter has dimension `|Y| τ(1)` (`OpenedLetterData.unit_gram_ones`,
`OpenedLetterData.card_letter`), so its flat unit is standard (`flatUnit_std_of_gram`) and the two scalars agree
(`closure_scalars_eq`): `FineCodeData.cutStrands_cupClosures`. With it the vacuum of the fine cut is a range
vacuum of the host under the power-ray hypothesis on `G` alone (`FineCodeData.exists_fineVacuumRangeCentre_of_powers`,
`FineCodeData.exists_fineCutVacuumCentre_of_powers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents Matrix SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
  SymPlGH.CopyPartition
  SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
  (vacR : Fin (d.codeFamily.slotCount sort true)) (vacL : Fin (d.codeFamily.slotCount sort false))
  (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
  (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)

/-- **The two positive closures of the fine strand cups agree** (Lemma 15.17): for any crossings of the
fine cut, every arrow of a strand natural for both detectors has equal closures on the two legs of the strand
cup. -/
theorem cutStrands_cupClosures
    (Cr : CutCrossings (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin)) : Cr.CupClosures := by
  intro p f hf
  obtain ⟨c, hc⟩ := Cr.scalar _ fun p' => DetectorPassage.natural_comp (Cr.strandCup_natural p p')
    (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerLeft _ (hf p'))
      (DetectorPassage.natural_adjoint (Cr.strandCup_natural p p')))
  obtain ⟨c', hc'⟩ := Cr.scalar _ fun p' => DetectorPassage.natural_comp (Cr.strandCup_natural p p')
    (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerRight (hf p') _)
      (DetectorPassage.natural_adjoint (Cr.strandCup_natural p p')))
  rw [hc, hc']
  congr 1
  cases p
  · exact closure_scalars_eq (A := openedLetters (d.strandLetters R hV hp pass)) (a := false) _ _
      ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand false).A.mul_assoc
      ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand false).A.unit_mul
      ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand false).A.mul_unit
      ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand false).A.special
      ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand false).A.frobenius
      (flatUnit_std_of_gram _ _ (OpenedLetterData.unit_gram_ones (d.codeLetters R hV hp pass) (.inl false) rfl)
        (d.codeLetters R hV hp pass (.inl false)).card_letter) hk f hc hc'
  · exact closure_scalars_eq (A := openedLetters (d.strandLetters R hV hp pass)) (a := true) _ _
      ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand true).A.mul_assoc
      ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand true).A.unit_mul
      ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand true).A.mul_unit
      ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand true).A.special
      ((d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).strand true).A.frobenius
      (flatUnit_std_of_gram _ _ (OpenedLetterData.unit_gram_ones (d.codeLetters R hV hp pass) (.inl true) rfl)
        (d.codeLetters R hV hp pass (.inl true)).card_letter) hk f hc hc'

/-- **The vacuum of the fine cut on the range of its vacuum projection**, as a `CutVacuumCentre` of the crossings
of the fine cut, under the finite power rays of `G` on the host. -/
theorem exists_fineCutVacuumCentre_of_powers
    (hG : (projectiveRay ℂ '' Set.range fun n : ℕ =>
      (End.of (d.fineCutCrossings R hV hp pass hk full vacR vacL hzR hzL hmin).vacG ^ (n + 1)).asHom).Finite) :
    ∃ (W : CutVacuumCentre (d.fineCutCrossings R hV hp pass hk full vacR vacL hzR hzL hmin).toCutCrossingsCore)
      (B : VacuumBlocksRead), W.V.dB = (B.dB : ℝ) :=
  d.exists_fineCutVacuumCentre R hV hp pass hk full vacR vacL hzR hzL hmin
    (d.cutStrands_cupClosures R hV hp pass hk full vacR vacL hzR hzL hmin _) hG

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
