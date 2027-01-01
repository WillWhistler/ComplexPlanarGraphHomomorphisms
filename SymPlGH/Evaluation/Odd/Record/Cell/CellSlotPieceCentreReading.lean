module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotPiecePinnedReading
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The reading of a refined slot piece on left-pinned factors at a given action of the centre (Lemma 15.17)

Lemma 15.17.

The reading of a refined slot piece on the left-pinned factors `a b R(1 y_λ) R(1 y_Z(z))` with the slices
`α β act_λ ρ^Z_z` (`RNatCell.HeadsAtOpened.slotPiece_pinned_reading`) holds at every action `ρ_Z` of the centre
decomposing the head cut of the piece, `D = D^L D^R D^Z_x`, whose place cut commutes with `D^L D^R` and with the
old piece `D^L D^R Θ` (`RNatCell.HeadsAtOpened.slotPiece_pinned_reading_at`): the centre slices of the reading are
those of the given action, for instance the host action of the centre (`ResolvedChargedData.centreHostAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell.HeadsAtOpened

variable {cell : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
  {E : X.ExtendedReaders} {H : E.HeadCuts} {HL : H.Legs} {LR : H.LegReads HL}

open scoped Notation.Er Notation.Ib_Wb_etc Notation.i₀ Notation.HA_SL_etc Notation.HZ Notation.aY_bY_etc

set_option maxHeartbeats 1600000 in
/-- **The reading of a refined slot piece of the cell on left-pinned factors at a given action of the centre**
(Lemma 15.17): when the head cut of the piece is `D^L D^R D^Z_x` for an
action `ρ_Z` of the centre whose place cut commutes with `D^L D^R` and with the old piece `D^L D^R Θ`, and when its
old places are the frame points of the last two slots moved by `g`, the reader of the piece is
`Σ_(((h_L, h_R), λ), z) (a_(h_L) b_(h_R) R(1 y_λ) R(1 y_Z(z))) ⊗ (α_(h_L) β_(h_R) act_λ ρ^Z_z)` with lifts `y` of the
images at the places, and `a`, `b` are the place images of the twisted pins. -/
theorem slotPiece_pinned_reading_at
    (hR : MatOverL X.L R'.ι) (hg : ∀ s x, MatOverL X.L (Cd.gmat s x))
    (p : Fin (Ib).datum.slotMatePieces) (s : (Ib).datum.SlotPiece)
    (hp : (Ib).datum.slotMateEquiv.symm p = Sum.inl s) (hs : s.2.val < (Ib).datum.readerCount s.1)
    (sJ : Bool ⊕ (openedNewCodes Dt L).τ) (iJ : Fin (X.base.slots sJ))
    (eq : ((openedNewCodes Dt L).family.code sJ).H ≃ E.legΛ s.1)
    (hJimg : ∀ l t, E.legImg s.1 (i₀) (eq l) t = R'.copyImage sJ iJ l t) (g : (Rb).Perms)
    (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j)) (HZ × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (iL : Fin (X.base.slots (Sum.inl false))) (iR : Fin (X.base.slots (Sum.inl true)))
    (x : Fin (X.base.slots (Sum.inr RNatSort.centre)))
    (hc : H.cut s.1 (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).2 =
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl false) (HA false) iL *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl true) (HA true) iR *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inr RNatSort.centre) (ρZ s.1) x)
    (hcrossZ : X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl false) (HA false) iL *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl true) (HA true) iR *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inr RNatSort.centre) (ρZ s.1) x =
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inr RNatSort.centre) (ρZ s.1) x *
          (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl false) (HA false) iL *
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl true) (HA true) iR))
    (hcommZ : X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inr RNatSort.centre) (ρZ s.1) x *
          (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl false) (HA false) iL *
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl true) (HA true) iR * Θ) =
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl false) (HA false) iL *
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl true) (HA true) iR * Θ *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inr RNatSort.centre) (ρZ s.1) x) :
      (⟨Sum.inl false, (Fintype.equivFin _).symm iL⟩ : Cd.PlaceQ) =
          RNatCell.cellPlace cell (openedNewCodes Dt L) R' X (Er) g 0 →
      (⟨Sum.inl true, (Fintype.equivFin _).symm iR⟩ : Cd.PlaceQ) =
          RNatCell.cellPlace cell (openedNewCodes Dt L) R' X (Er) g 1 →
      ∃ (yL : HF → (Rb).Reg → X.L.K)
        (_ : ∀ hh t, X.L.complexEmbedding (yL hh t) =
          R'.image ⟨Sum.inl false, hh⟩ ⟨Sum.inl false, (Fintype.equivFin _).symm iL⟩ t ())
        (yR : HT → (Rb).Reg → X.L.K)
        (_ : ∀ hh t, X.L.complexEmbedding (yR hh t) =
          R'.image ⟨Sum.inl true, hh⟩ ⟨Sum.inl true, (Fintype.equivFin _).symm iR⟩ t ())
        (yJ : ((openedNewCodes Dt L).family.code sJ).H → (Rb).Reg → X.L.K)
        (_ : ∀ hh t, X.L.complexEmbedding (yJ hh t) = R'.image ⟨sJ, hh⟩ ⟨sJ, (Fintype.equivFin _).symm iJ⟩ t ())
        (yZ : HZ → (Rb).Reg → X.L.K)
        (_ : ∀ hh t, X.L.complexEmbedding (yZ hh t) =
          R'.image ⟨Sum.inr RNatSort.centre, hh⟩ ⟨Sum.inr RNatSort.centre, (Fintype.equivFin _).symm x⟩ t ()),
        (Rb).unitValC (lawsb) (RecordDatum.wireSmReader (Wb) (Ib).laws p) =
          ∑ t : ((HF × HT) × ((openedNewCodes Dt L).family.code sJ).H) × HZ,
            (aY t.1.1.1 * bY t.1.1.2 * ((Rb).rightMul ((Rb).prod (Rb).unit (yJ t.1.2))).map X.L.complexEmbedding *
              ZY t.2) ⊗ₖ (SL false t.1.1.1 * SL true t.1.1.2 * E.legAct s.1 (eq t.1.2) * SZ t.2).submatrix eW eW ∧
        (∀ hh, aY hh = RNatCell.cellPlaceImage cell (openedNewCodes Dt L) R' X (Er) g 0
          (cast (congrArg S.outer.X (congrFun (RNatCell.cell_last_two cell) 0).symm) hh)) ∧
        (∀ hh, bY hh = RNatCell.cellPlaceImage cell (openedNewCodes Dt L) R' X (Er) g 1
          (cast (congrArg S.outer.X (congrFun (RNatCell.cell_last_two cell) 1).symm) hh)) := by
  intro hposL hposR
  have hrd := HeadCuts.unitValC_refinedReader_slot_expand H HL LR p s hp hs eq
    (R'.copyImage (Sum.inl false) iL) (fun hh => SL false hh) (R'.copyImage (Sum.inl true) iR) (fun hh => SL true hh)
    (R'.copyImage (Sum.inr RNatSort.centre) x) (fun c => SZ c) hc hcrossZ hcommZ
  have mem' : ∀ (s' : Bool ⊕ (openedNewCodes Dt L).τ) (i : Fin (X.base.slots s'))
      (hh : ((openedNewCodes Dt L).family.code s').H) (t : Fin X.base.rdim),
      ∃ k : X.L.K, X.L.complexEmbedding k = R'.copyImage s' i hh t :=
    fun s' i hh t => copyImage_overL X.conj X.hconj R' hR hg s' i hh t
  choose yv hyv using mem'
  have hm : ∀ i a b, X.L.complexEmbedding ((Rb).mul i (a, b)) = X.mB i (a, b) := fun i a b => X.emb_mul_eq i a b
  have lift : ∀ (s' : Bool ⊕ (openedNewCodes Dt L).τ) (i : Fin (X.base.slots s'))
      (hh : ((openedNewCodes Dt L).family.code s').H),
      ((Rb).rightMul ((Rb).prod (Rb).unit (yv s' i hh))).map X.L.complexEmbedding =
        rightMulM X.mB (R'.copyImage s' i hh) := fun s' i hh =>
    RecordDatum.rightMul_unit_map_eq_rightMulM (lawsb) hm _ _ (hyv s' i hh)
  refine ⟨yv (Sum.inl false) iL, hyv (Sum.inl false) iL,
    yv (Sum.inl true) iR, hyv (Sum.inl true) iR,
    yv sJ iJ, hyv sJ iJ,
    yv (Sum.inr RNatSort.centre) x,
    hyv (Sum.inr RNatSort.centre) x, ?_, ?_, ?_⟩
  · rw [hrd, kron_sum_submatrix_prodCongr]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hJ : rightMulM X.mB (E.legImg s.1 (i₀) (eq t.1.2)) = rightMulM X.mB (R'.copyImage sJ iJ t.1.2) :=
      congrArg (rightMulM X.mB) (funext fun u => hJimg t.1.2 u)
    rw [hJ, ← lift (Sum.inl false) iL t.1.1.1, ← lift (Sum.inl true) iR t.1.1.2, ← lift sJ iJ t.1.2,
      ← lift (Sum.inr RNatSort.centre) x t.2]
    rfl
  · intro hh
    have hy : ∀ (hh' : ((openedNewCodes Dt L).family.code (Sum.inl false)).H) t,
        X.L.complexEmbedding (yv (Sum.inl false) iL hh' t) =
          R'.image ⟨Sum.inl false, hh'⟩ (RNatCell.cellPlace cell (openedNewCodes Dt L) R' X (Er) g 0) t () := by
      intro hh' t
      rw [← hposL]
      exact hyv (Sum.inl false) iL hh' t
    exact RNatCell.rightMul_lift_eq_cellPlaceImage cell (openedNewCodes Dt L) R' X (Er) g 0
      (congrFun (RNatCell.cell_last_two cell) 0).symm (yv (Sum.inl false) iL) hy hh
  · intro hh
    have hy : ∀ (hh' : ((openedNewCodes Dt L).family.code (Sum.inl true)).H) t,
        X.L.complexEmbedding (yv (Sum.inl true) iR hh' t) =
          R'.image ⟨Sum.inl true, hh'⟩ (RNatCell.cellPlace cell (openedNewCodes Dt L) R' X (Er) g 1) t () := by
      intro hh' t
      rw [← hposR]
      exact hyv (Sum.inl true) iR hh' t
    exact RNatCell.rightMul_lift_eq_cellPlaceImage cell (openedNewCodes Dt L) R' X (Er) g 1
      (congrFun (RNatCell.cell_last_two cell) 1).symm (yv (Sum.inl true) iR) hy hh

end RNatCell.HeadsAtOpened

end SymPlGH.Evaluation.Odd.Record
