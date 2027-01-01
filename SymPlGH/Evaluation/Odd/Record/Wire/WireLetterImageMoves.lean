module

public import SymPlGH.Evaluation.Odd.Record.CarrierImageMoves
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Record.PlacePinHostMoves

/-!
# The images of the points moved through one letter of the datum with the wire (Lemmas 13.19 and 15.17)

See Lemmas 13.19 and 15.17.

Every letter of the fused datum with the wire passes the reference by the passage of the regular frame through its
carrier (`ResolvedChargedData.adjoinWire_letterPassage_tie`). So the right multiplications by lifts of the images of
the points of a code at a place move through any single letter, the wire letters included, by the adjoint blocks of
the passage of the code through the carrier of the letter
(`ResolvedChargedData.rightCutMat_adjoinWireLetter_image`): the moving form of a copy factor through the first letter
of a pair. The product of the two images of a place pair and of a cut image of a third code moves by the products of
the three blocks (`ResolvedChargedData.rightCutMat_adjoinWireLetter_pinImage`): the moves of a state on pinned
images through the first letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (s : Bool) (laws : (X.adjoinWireDatum E s).Laws)

/-- **The images of the points moved through one letter of the datum with the wire** (Lemmas 13.19 and 15.17): lifts
`y_h` of the images `γ_j(e_h)` of the points of a code at a place move through the word `[a]` as
`∑_h R(y_h) ⊗ (P_(z h))ᴴ`, `P` the passage of the code through the carrier of `a`. -/
theorem rightCutMat_adjoinWireLetter_image (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2)) (c : σ)
    (j : Cd.PlaceQ) (y : (F.code c).H → (X.adjoinWireDatum E s).Reg → X.L.K)
    (hy : ∀ h t, X.L.complexEmbedding (y h t) = R.image ⟨c, h⟩ j t ()) (z : (F.code c).H) :
    RecordDatum.rightCutMat ((X.adjoinWireDatum E s).wordPassC laws [a])
        (((X.adjoinWireDatum E s).rightMul (y z)).map X.L.complexEmbedding) =
      ∑ h, ((X.adjoinWireDatum E s).rightMul (y h)).map X.L.complexEmbedding ⊗ₖ
        (passageBlock ((X.adjoinWireLetterCarrier R E s a).pass c) z h)ᴴ.submatrix (Equiv.prodPUnit _)
          (Equiv.prodPUnit _) :=
  RecordDatum.rightCutMat_letter_carrier_moves laws R a (X.adjoinWireLetterCarrier R E s a)
    (fun y'' r r' y' => X.adjoinWire_letterPassage_tie R E s a y'' r r' y') (fun i b c' => X.emb_mul_eq i b c') c j
    y hy z

/-- The adjoint block of the passage of a code through the carrier of a letter, on the coordinates of the word. -/
abbrev letterMoves (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2)) (c : σ) (h z : (F.code c).H) :
    Matrix (WordIdx (X.adjoinWireDatum E s).letterDim [a]) (WordIdx (X.adjoinWireDatum E s).letterDim [a]) ℂ :=
  (passageBlock ((X.adjoinWireLetterCarrier R E s a).pass c) z h)ᴴ.submatrix (Equiv.prodPUnit _) (Equiv.prodPUnit _)

/-- **A pinned image moved through one letter of the datum with the wire** (Lemmas 13.19 and 15.17):
for lifts `yL`, `yR`
of the images of two codes at two places and a lift `yJ` of the images of a third code at a place, cut by an element
`c` commuting with the passage of the letter, `R(yL x) R(yR x') R(c yJ z)` moves through `[a]` as the sum of the same
products beside the products of the adjoint blocks of the three codes through the carrier of `a`. -/
theorem rightCutMat_adjoinWireLetter_pinImage (a : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2))
    (sL sR sJ : σ) (jL jR jJ : Cd.PlaceQ) (yL : (F.code sL).H → (X.adjoinWireDatum E s).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R.image ⟨sL, h⟩ jL t ())
    (yR : (F.code sR).H → (X.adjoinWireDatum E s).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R.image ⟨sR, h⟩ jR t ())
    (yJ : (F.code sJ).H → (X.adjoinWireDatum E s).Reg → X.L.K)
    (hyJ : ∀ h t, X.L.complexEmbedding (yJ h t) = R.image ⟨sJ, h⟩ jJ t ())
    {c : (X.adjoinWireDatum E s).Reg → X.L.K}
    (hc : (X.adjoinWireDatum E s).SlotComm (wordPassage ((X.adjoinWireDatum E s).refPassage laws) [a])
      ((X.adjoinWireDatum E s).rightMul c)) (x : (F.code sL).H × (F.code sR).H) (z : (F.code sJ).H) :
    RecordDatum.rightCutMat ((X.adjoinWireDatum E s).wordPassC laws [a])
        ((((X.adjoinWireDatum E s).rightMul (yL x.1)).map X.L.complexEmbedding *
          ((X.adjoinWireDatum E s).rightMul (yR x.2)).map X.L.complexEmbedding) *
          ((X.adjoinWireDatum E s).rightMul ((X.adjoinWireDatum E s).prod c (yJ z))).map X.L.complexEmbedding) =
      ∑ q : ((F.code sL).H × (F.code sR).H) × (F.code sJ).H,
        ((((X.adjoinWireDatum E s).rightMul (yL q.1.1)).map X.L.complexEmbedding *
          ((X.adjoinWireDatum E s).rightMul (yR q.1.2)).map X.L.complexEmbedding) *
          ((X.adjoinWireDatum E s).rightMul ((X.adjoinWireDatum E s).prod c (yJ q.2))).map X.L.complexEmbedding) ⊗ₖ
        ((X.letterMoves R E s a sL q.1.1 x.1 * X.letterMoves R E s a sR q.1.2 x.2) *
          X.letterMoves R E s a sJ q.2 z) := by
  have hJ := fun w => RecordDatum.rightCutMat_wordPassC_moves_cut laws hc yJ
    (fun h w' => X.letterMoves R E s a sJ h w')
    (fun w' => X.rightCutMat_adjoinWireLetter_image R E s laws a sJ jJ yJ hyJ w') w
  have hP := fun (x' : (F.code sL).H × (F.code sR).H) => RecordDatum.rightCutMat_mul_moves
    ((X.adjoinWireDatum E s).wordPassC laws [a])
    (fun h => ((X.adjoinWireDatum E s).rightMul (yL h)).map X.L.complexEmbedding)
    (fun h => ((X.adjoinWireDatum E s).rightMul (yR h)).map X.L.complexEmbedding)
    (fun h w' => X.letterMoves R E s a sL h w') (fun h w' => X.letterMoves R E s a sR h w')
    (fun w' => X.rightCutMat_adjoinWireLetter_image R E s laws a sL jL yL hyL w')
    (fun w' => X.rightCutMat_adjoinWireLetter_image R E s laws a sR jR yR hyR w') x'.1 x'.2
  exact RecordDatum.rightCutMat_mul_moves ((X.adjoinWireDatum E s).wordPassC laws [a])
    (fun x' : (F.code sL).H × (F.code sR).H => ((X.adjoinWireDatum E s).rightMul (yL x'.1)).map X.L.complexEmbedding *
      ((X.adjoinWireDatum E s).rightMul (yR x'.2)).map X.L.complexEmbedding)
    (fun h => ((X.adjoinWireDatum E s).rightMul ((X.adjoinWireDatum E s).prod c (yJ h))).map X.L.complexEmbedding)
    (fun q x' => X.letterMoves R E s a sL q.1 x'.1 * X.letterMoves R E s a sR q.2 x'.2)
    (fun h w' => X.letterMoves R E s a sJ h w') hP hJ x z

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
