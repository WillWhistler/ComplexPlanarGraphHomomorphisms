module

public import SymPlGH.Evaluation.Odd.Record.PinSlotHostMoves
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyKappa

/-!
# The pin of a place pair moves through the host word by the moves of its two images (Lemmas 15.17 and 13.19)

Lemma 15.17 (an old passage can move the points, and the transported index is used at the far end
of a passage), Lemma 13.19.

A product of two passing factors moves through a passage by the products of their moves
(`RecordDatum.rightCutMat_mul_moves`). At the host of four wire pairs the images of the points of two codes at two
places move by the host moves (`rightCutMat_host_image`), so the pin of a place pair, the product of the right
multiplications by the two images, moves to the pins of the place pairs `q` with the products of the moves
(`ResolvedChargedData.rightCutMat_host_placePin`): the transported index of the pin at the far end of the host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

namespace RecordDatum

/-- **A product of two factors moves by the products of their moves**:
`rightCut(A_x ρ_y) = ∑_(x', y') A_(x') ρ_(y') ⊗ B_(x' x) P_(y' y)`. -/
theorem rightCutMat_mul_moves {Rg Y Λ T : Type} [Fintype Rg] [DecidableEq Rg] [Fintype Y] [DecidableEq Y]
    [Fintype Λ] [Fintype T] (Pc : RefPassage Rg Y ℂ) (A : Λ → Matrix Rg Rg ℂ) (ρ : T → Matrix Rg Rg ℂ)
    (Bm : Λ → Λ → Matrix Y Y ℂ) (Pm : T → T → Matrix Y Y ℂ)
    (hA : ∀ x, rightCutMat Pc (A x) = ∑ z, A z ⊗ₖ Bm z x)
    (hρ : ∀ r, rightCutMat Pc (ρ r) = ∑ r', ρ r' ⊗ₖ Pm r' r) (x : Λ) (y : T) :
    rightCutMat Pc (A x * ρ y) = ∑ q : Λ × T, (A q.1 * ρ q.2) ⊗ₖ (Bm q.1 x * Pm q.2 y) := by
  rw [← rightCutMat_mul_rightCutMat, hA, hρ, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r' _ => (Matrix.mul_kronecker_mul _ _ _ _).symm

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
  (E : X.ExtendedReaders) (lawsb : (X.bendWireDatum E false).Laws)

/-- **The pin of a place pair moves through the host word to the pins of the transported place pairs**
(Lemma 15.17): for central `c`, `c'` passing the embedded letters and lifts `y_L`, `y_R` of the images of the points of
the codes `sL`, `sR` at the places `jL`, `jR`, `R(c y_L x) R(c' y_R y)` moves through four wire pairs as
`∑_(x', y') R(c y_L x') R(c' y_R y') ⊗ B^L_(x' x) B^R_(y' y)`, `B` the host moves reindexed along the word. -/
theorem rightCutMat_host_placePin (sL sR : σ) (jL jR : Cd.PlaceQ)
    {c c' : (X.bendWireDatum E false).Reg → X.L.K}
    (hc : (X.bendWireDatum E false).LetterCentralOn lawsb (Set.range RecordDatum.wemb) c)
    (hc' : (X.bendWireDatum E false).LetterCentralOn lawsb (Set.range RecordDatum.wemb) c')
    (yL : (F.code sL).H → (X.bendWireDatum E false).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R.image ⟨sL, h⟩ jL t ())
    (yR : (F.code sR).H → (X.bendWireDatum E false).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R.image ⟨sR, h⟩ jR t ())
    {hw : List (Fin (X.bendWireDatum E false).letters)}
    (hhw : hw = [RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
      ([RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire])))
    (x : (F.code sL).H) (y : (F.code sR).H) :
    RecordDatum.rightCutMat ((X.bendWireDatum E false).wordPassC lawsb hw)
        (((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (yL x))).map X.L.complexEmbedding *
          ((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c' (yR y))).map X.L.complexEmbedding) =
      ∑ q : (F.code sL).H × (F.code sR).H,
        (((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c (yL q.1))).map X.L.complexEmbedding *
          ((X.bendWireDatum E false).rightMul ((X.bendWireDatum E false).prod c' (yR q.2))).map X.L.complexEmbedding) ⊗ₖ
        ((X.hostPairMoves R E sL q.1 x).submatrix
            (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw))
            (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw)) *
          (X.hostPairMoves R E sR q.2 y).submatrix
            (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw))
            (Equiv.cast (congrArg (WordIdx (X.bendWireDatum E false).letterDim) hhw))) :=
  RecordDatum.rightCutMat_mul_moves _ _ _ _ _
    (fun z => X.rightCutMat_host_image R E lawsb sL jL hc yL hyL hhw z)
    (fun z => X.rightCutMat_host_image R E lawsb sR jR hc' yR hyR hhw z) x y

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
