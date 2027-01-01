module

public import SymPlGH.Evaluation.Odd.Record.HostRowSquare
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMovesBlock
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The row-combined sandwiched place-pin factors cross the host of the cell by the cell pin passage
Lemmas 15.17 and 13.19

Lemma 15.17 (use this transported index at the far end of a passage; on an opened copy the
matrix on centre points is a scalar magic matrix), Lemma 13.19.

At the cell, the products of the host moves of the two old images renumbered on a record word `h` of a word `U` are
the blocks of the cell pin passage of `U` (`RNatCell.hostPairMoves_cast_mul_eq_block`), and these are magic
(`RNatCell.cellPairPassMat_magic'`), so the blocks with a common source are orthogonal idempotents. With row
coefficients intertwining the moves of the images of a code through one wire pair with the products of the moves of
the old images, the sandwiched place-pin factors combined along the coefficients cross the host keeping the row index
and moving the pin by the block of the cell pin passage (`RNatCell.rightCutMat_cellHost_rowComb_keep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.Rn Notation.Rb_3 Notation.LObjY Notation.AlphY Notation.HW8_CP8


set_option maxHeartbeats 400000 in
/-- **The row-combined sandwiched place-pin factors cross the host of the cell by the cell pin
passage** (Lemmas 15.17 and 13.19): for a record word `hw` of `U` equal to the host of four wire
pairs, row coefficients `T` intertwining the
moves of the images of `sJ` through one wire pair with the products of the moves of the two old images, and `c`
central passing the embedded letters,
`rightCut(∑_h T_t(ℓ, h) Π_t J_h Π_t) = ∑_z (∑_h T_(z.1)(z.2, h) Π_(z.1) J_h Π_(z.1)) ⊗ [z.2 = ℓ] B^U_(t z.1)`,
`B^U` the blocks of the cell pin passage of `U` renumbered on `hw`. -/
theorem rightCutMat_cellHost_rowComb_keep (U : Detectors.Alpha.AWords (LObjY))
    {hw : List (Fin (Rb).letters)} (hh : hw = cellWord Y (openedNewCodes Dt L) R' X E U) (hhw : hw = HW8)
    (hU : CP8 = wireKept period ((AlphY).rword U)) (lawsb : (Rb).Laws)
    (sJ : Bool ⊕ (openedNewCodes Dt L).τ) (jL jR jJ : Cd.PlaceQ)
    {c : (Rb).Reg → X.L.K} (hc : (Rb).LetterCentralOn lawsb (Set.range RecordDatum.wemb) c)
    (yL : S.outer.X false → (Rb).Reg → X.L.K)
    (hyL : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
    (yR : S.outer.X true → (Rb).Reg → X.L.K)
    (hyR : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
    (yJ : ((openedNewCodes Dt L).family.code sJ).H → (Rb).Reg → X.L.K)
    (hyJ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨sJ, h⟩ jJ t ())
    {Lr : Type} [Fintype Lr] [DecidableEq Lr]
    (T : S.outer.X false × S.outer.X true → Lr → ((openedNewCodes Dt L).family.code sJ).H → ℂ)
    (hA : ∀ t l k, (∑ h, T t l h • X.wirePairMoves R' E sJ k h) =
      ∑ r, T r l k • (X.wirePairMoves R' E (Sum.inl false) r.1 t.1 * X.wirePairMoves R' E (Sum.inl true) r.2 t.2))
    (x : (S.outer.X false × S.outer.X true) × Lr) :
    RecordDatum.rightCutMat ((Rb).wordPassC lawsb hw)
        (∑ h, T x.1 x.2 h •
          (((((Rb).rightMul ((Rb).prod (Rb).unit (yL x.1.1))).map X.L.complexEmbedding *
            ((Rb).rightMul ((Rb).prod (Rb).unit (yR x.1.2))).map X.L.complexEmbedding) *
          ((Rb).rightMul ((Rb).prod c (yJ h))).map X.L.complexEmbedding) *
          (((Rb).rightMul ((Rb).prod (Rb).unit (yL x.1.1))).map X.L.complexEmbedding *
            ((Rb).rightMul ((Rb).prod (Rb).unit (yR x.1.2))).map X.L.complexEmbedding))) =
      ∑ z : (S.outer.X false × S.outer.X true) × Lr, (∑ h, T z.1 z.2 h •
          (((((Rb).rightMul ((Rb).prod (Rb).unit (yL z.1.1))).map X.L.complexEmbedding *
            ((Rb).rightMul ((Rb).prod (Rb).unit (yR z.1.2))).map X.L.complexEmbedding) *
          ((Rb).rightMul ((Rb).prod c (yJ h))).map X.L.complexEmbedding) *
          (((Rb).rightMul ((Rb).prod (Rb).unit (yL z.1.1))).map X.L.complexEmbedding *
            ((Rb).rightMul ((Rb).prod (Rb).unit (yR z.1.2))).map X.L.complexEmbedding))) ⊗ₖ
        (if z.2 = x.2 then
          (passageBlock (cellPairPassMat Y U) x.1 z.1).submatrix
            ((Equiv.cast (congrArg (WordIdx (Rb).letterDim) hh)).trans (cellWordEquiv Y (openedNewCodes Dt L) R' X E U))
            ((Equiv.cast (congrArg (WordIdx (Rb).letterDim) hh)).trans (cellWordEquiv Y (openedNewCodes Dt L) R' X E U))
          else 0) := by
  have hsub : ∀ t p : S.outer.X false × S.outer.X true,
      (X.hostPairMoves R' E (Sum.inl false) p.1 t.1 * X.hostPairMoves R' E (Sum.inl true) p.2 t.2).submatrix
          (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)) (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)) =
        (passageBlock (cellPairPassMat Y U) t p).submatrix
          ((Equiv.cast (congrArg (WordIdx (Rb).letterDim) hh)).trans (cellWordEquiv Y (openedNewCodes Dt L) R' X E U))
          ((Equiv.cast (congrArg (WordIdx (Rb).letterDim) hh)).trans
            (cellWordEquiv Y (openedNewCodes Dt L) R' X E U)) := fun t p =>
    (Matrix.submatrix_mul_equiv _ _ _ _ _).symm.trans
      (hostPairMoves_cast_mul_eq_block Y Dt L R' X E U hh hhw hU t.1 p.1 t.2 p.2)
  have hK : ∀ t p r : S.outer.X false × S.outer.X true,
      (X.hostPairMoves R' E (Sum.inl false) p.1 t.1 * X.hostPairMoves R' E (Sum.inl true) p.2 t.2).submatrix
          (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)) (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)) *
        (X.hostPairMoves R' E (Sum.inl false) r.1 t.1 * X.hostPairMoves R' E (Sum.inl true) r.2 t.2).submatrix
          (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)) (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)) =
      if p = r then
        (X.hostPairMoves R' E (Sum.inl false) p.1 t.1 * X.hostPairMoves R' E (Sum.inl true) p.2 t.2).submatrix
          (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)) (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw))
      else 0 := by
    intro t p r
    rw [hsub t p, hsub t r, Matrix.submatrix_mul_equiv, (cellPairPassMat_magic' Y U).rowProduct t p r]
    by_cases h : p = r
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      rfl
  have hite : ∀ z : (S.outer.X false × S.outer.X true) × Lr,
      (if z.2 = x.2 then
        (X.hostPairMoves R' E (Sum.inl false) z.1.1 x.1.1 * X.hostPairMoves R' E (Sum.inl true) z.1.2 x.1.2).submatrix
          (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw)) (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hhw))
        else 0) =
      (if z.2 = x.2 then
        (passageBlock (cellPairPassMat Y U) x.1 z.1).submatrix
          ((Equiv.cast (congrArg (WordIdx (Rb).letterDim) hh)).trans (cellWordEquiv Y (openedNewCodes Dt L) R' X E U))
          ((Equiv.cast (congrArg (WordIdx (Rb).letterDim) hh)).trans (cellWordEquiv Y (openedNewCodes Dt L) R' X E U))
        else 0) := fun z => by rw [hsub x.1 z.1]
  have base := X.rightCutMat_host_rowComb_keep R' E lawsb (Sum.inl false) (Sum.inl true) sJ jL jR jJ hc yL hyL yR hyR
    yJ hyJ hhw T hA hK x
  exact base.trans (Finset.sum_congr rfl fun z _ => congrArg (Matrix.kroneckerMap (fun a b => a * b) _) (hite z))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
