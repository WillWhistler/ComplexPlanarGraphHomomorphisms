module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotPieceReaders
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceMates
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderSlots
public import SymPlGH.Evaluation.Odd.Record.ReaderCorner
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceOwnPartsOfReading
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading of the selected pieces of the host of the cell by their parts (Section 15)

Lemma 15.17 (the opened reader of a slot is `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`; its mate on the dual pair is obtained by
bending through the cup of the pair), Theorem 15.20 (the genuine dual reader is the mate of the reader).

A selected piece `φ† (c₀ Θ) φ` whose map `φ` is read as `1 ⊗ U` and whose reader `Θ` is read as `∑ₓ R(h_x) ⊗ ρ_x` is
read as `∑ₓ R(c₀ h_x) ⊗ U ρ_x U†`, on any renumbering of the points (`RecordDatum.wordMatChart_piece_reindex`). Every
piece is attached to a slot piece (`RecordDatum.slotPieceOf`: itself, or for the genuine dual piece of a reader slot
the piece of that slot).

At the host of the cell, with the images of the coordinates at the slots in the field (`ImgInField`) and their lifts
`imgLift`:

* the reader of a slot piece at a letter with readers is read as `∑ₓ R(imgLift x) ⊗ ρ_x` over the coordinates of
  the side of the piece (`CellBentData.unitValC_rdW_slot_lift`);
* the reader of the genuine dual piece of a reader slot is the mate of the reader of the slot; when the lifts pass the
  dual letter into the lifts (`RecordDatum.PointsPassDual`), it is read as `∑_z R(imgLift z) ⊗ ρ^∨_z` on the same
  coordinates (`CellBentData.unitValC_rdW_mate`);
* the map of a selected piece is read as `1 ⊗ U` (`CellBentData.pieceU`, `CellBentData.unitValC_pieceφ`), and the
  reader of the slot piece of a piece by matrices `ρ_x` on the lifts of the images at its slot
  (`CellBentData.pieceRho`, zero at the genuine dual pieces; `CellBentData.exists_pieceRho`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The parts of a selected piece on renumbered points** (Lemma 15.17): for `φ` read as `1 ⊗ U`, a reader read as
`∑ₓ R(h'_x) ⊗ ρ_x` and a central `z`, the piece is read as `∑ₓ R(z h_x) ⊗ M_x` for points `h_x = h'_(e x)` and
matrices `M_x = U ρ_(e x) U†` renumbered along `e`. -/
theorem wordMatChart_piece_reindex {u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ)
    {z : R.Reg → L.K} (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    {U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ}
    (hU : R.unitValC laws φ = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) {Λ : Type} [Fintype Λ]
    (hx : Λ → R.Reg → L.K) (ρ : Λ → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (hrd : R.unitValC laws Θ = ∑ x, (R.rightMul (hx x)).map L.complexEmbedding ⊗ₖ ρ x)
    {χ : Type} [Fintype χ] (e : χ ≃ Λ) (h : χ → R.Reg → L.K)
    (M : χ → Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ) (hh : ∀ x, h x = hx (e x))
    (hM : ∀ x, M x = U * ρ (e x) * Uᴴ) :
    wordMatChart laws (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) =
      ∑ x, (R.rightMul (R.prod z (h x))).map L.complexEmbedding ⊗ₖ M x := by
  rw [wordMatChart_piece_parts laws hφ hz hΘ hU hx ρ hrd]
  exact (Fintype.sum_equiv e _ _ fun x => by rw [hh, hM]).symm

/-- **The slot piece of a piece**: the piece itself at a slot piece, the piece of the slot at a genuine dual piece. -/
def slotPieceOf (a : Fin R.slotMatePieces) : R.SlotPiece :=
  match R.slotMateEquiv.symm a with
  | Sum.inl s => s
  | Sum.inr m => ⟨m.1, R.slotOfOption m.1 (some m.2)⟩

/-- A mate piece coming from the slot piece `s` has slot piece `s`. -/
theorem slotPieceOf_of_inl {a : Fin R.slotMatePieces} {s : R.SlotPiece} (hp : R.slotMateEquiv.symm a = Sum.inl s) :
    R.slotPieceOf a = s := by
  unfold slotPieceOf
  rw [hp]

/-- The slot mate identification sends the piece of the reader `j` of `b` to the slot of `j` at
    `b`, on the left. -/
theorem slotMateEquiv_symm_pieceAt (b : Fin R.letters) (j : Fin (R.readerCount b)) :
    R.slotMateEquiv.symm (R.smPieceAt b (some j)) = Sum.inl ⟨b, R.slotOfOption b (some j)⟩ := by
  simp [smPieceAt]

end RecordDatum

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_4 Notation.wW Notation.dW
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2

variable (X E) in
/-- **The lifts to the field of the images of the tuples of coordinates at a reader**: the products in the field of
the lifts of the images of the coordinates of the legs at the slots of the legs. -/
def imgLift (hI : ImgInField X E) (j : Fin 2) (i : Fin ((Eb).rs j).n) (x : (Eb).legΛ j) :
    (Rb).Reg → X.L.K :=
  (Eb).legImgK j i (fun t i' x' r => (hI j t i' x' r).choose) x

/-- The complex embedding of the lifted image is the leg image. -/
theorem emb_imgLift (hI : ImgInField X E) (j : Fin 2) (i : Fin ((Eb).rs j).n) (x : (Eb).legΛ j)
    (r : Fin X.base.rdim) : X.L.complexEmbedding (imgLift X E hI j i x r) = (Eb).legImg j i x r :=
  (Eb).emb_legImgK j i _ (fun t i' x' r => (hI j t i' x' r).choose_spec) x r

include Np in
/-- **The reader of a slot piece of the host of the cell is the action reader of the lifts of the images**
(Lemma 15.17): at a letter with readers, `∑ₓ R(imgLift x) ⊗ ρ_x` over the coordinates of the side of the piece. -/
theorem CellBentData.unitValC_rdW_slot_lift (_I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces)
    (s : (Ib).datum.SlotPiece) (hp : (Ib).datum.slotMateEquiv.symm a = Sum.inl s)
    (hs : s.2.val < (Ib).datum.readerCount s.1) (hI : ImgInField X E) :
    ∃ ρ' : (Eb).legΛ s.1 → Matrix (WordIdx (Rb).letterDim [baseW a]) (WordIdx (Rb).letterDim [baseW a]) ℂ,
      (Rb).unitValC (lawsb) (rdW a) =
        ∑ x, ((Rb).rightMul (imgLift X E hI s.1 ⟨s.2.val, hs⟩ x)).map X.L.complexEmbedding ⊗ₖ ρ' x := by
  have hA : ∀ x, ((Rb).rightMul (imgLift X E hI s.1 ⟨s.2.val, hs⟩ x)).map X.L.complexEmbedding =
      rightMulM X.mB ((Eb).legImg s.1 ⟨s.2.val, hs⟩ x) := by
    intro x
    ext p q
    show X.L.complexEmbedding (∑ r, (show X.L.K from (Ib).datum.mul p (q, r)) *
        imgLift X E hI s.1 ⟨s.2.val, hs⟩ x r) =
      ∑ r, X.mB p (q, r) * (Eb).legImg s.1 ⟨s.2.val, hs⟩ x r
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (ResolvedChargedData.ExtendedReaders.emb_mul (X := X) p (q, r))
      (emb_imgLift (X := X) (E := E) hI s.1 ⟨s.2.val, hs⟩ x r)
  have h := (Eb).map_rL_action s.1 ⟨s.2.val, hs⟩
  simp only [SymPlGH.Even.Record.actionReader, ← hA] at h
  exact RecordDatum.exists_unitValC_wireSmReader_slot (Ib).laws (hWb) a s hp hs
    (fun x => ((Rb).rightMul (imgLift X E hI s.1 ⟨s.2.val, hs⟩ x)).map X.L.complexEmbedding) ((Eb).legAct s.1)
    (ResolvedChargedData.ExtendedReaders.cd (X := X) s.1) h

include Np in
/-- **The matrix of the map of a selected piece to its pair word**: `φ` is read as `1 ⊗ U`. -/
def CellBentData.pieceU (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    Matrix (YPa a) (WordIdx (Rb).letterDim [baseW a]) ℂ :=
  (I.exists_unitValC_pieceφ a).choose

include Np in
set_option maxHeartbeats 870000 in
/-- The value at the unit of the piece map is the identity tensored with the piece unitary. -/
theorem CellBentData.unitValC_pieceφ (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    (Rb).unitValC (lawsb) (I.fl.pieceφ dW hflW a) = (1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ I.pieceU a :=
  (I.exists_unitValC_pieceφ a).choose_spec

section Rho

variable (I : CellBentData Y Np R' X E) (hI : ImgInField X E)
  (hpos : ∀ b, 0 < (Ib).datum.readerCount b)

include Np I in
/-- **The matrices of the reader of the slot piece of a piece**: at a slot piece the matrices of its reader on the
lifts of the images, zero at a genuine dual piece. -/
theorem CellBentData.exists_pieceRho (a : Fin (Ib).datum.slotMatePieces) :
    ∃ ρ : (Eb).legΛ ((Ib).datum.slotPieceOf a).1 →
        Matrix (WordIdx (Rb).letterDim [baseW a]) (WordIdx (Rb).letterDim [baseW a]) ℂ,
      ∀ (s : (Ib).datum.SlotPiece) (hp : (Ib).datum.slotMateEquiv.symm a = Sum.inl s),
        (Rb).unitValC (lawsb) (rdW a) = ∑ x, ((Rb).rightMul (imgLift X E hI ((Ib).datum.slotPieceOf a).1
          ⟨((Ib).datum.slotPieceOf a).2.val, RecordDatum.slotPiece_lt _ (hpos _)⟩ x)).map X.L.complexEmbedding ⊗ₖ
          ρ x := by
  rcases h : (Ib).datum.slotMateEquiv.symm a with s | m
  · obtain ⟨ρ, hρ⟩ := I.unitValC_rdW_slot_lift a s h (RecordDatum.slotPiece_lt s (hpos s.1)) hI
    have e := RecordDatum.slotPieceOf_of_inl h
    subst e
    exact ⟨ρ, fun _ _ => hρ⟩
  · exact ⟨0, fun s hp => absurd hp (by simp)⟩

/-- The matrices of the reader of the slot piece of a piece, chosen. -/
def CellBentData.pieceRho (a : Fin (Ib).datum.slotMatePieces) :
    (Eb).legΛ ((Ib).datum.slotPieceOf a).1 →
      Matrix (WordIdx (Rb).letterDim [baseW a]) (WordIdx (Rb).letterDim [baseW a]) ℂ :=
  (I.exists_pieceRho hI hpos a).choose

end Rho

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
