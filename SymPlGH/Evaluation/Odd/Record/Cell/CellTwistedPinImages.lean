module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistedPinCut
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinFactorOrth
public import SymPlGH.Evaluation.Odd.Record.KronReindex
public import SymPlGH.Evaluation.Odd.Record.HeadWeightColumns
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The twisted pins of the cell are products of images at the place pair of the vacuum (Lemma 15.17)

See Lemmas 15.17 and 13.19.

The realized pin `F_t = R(K p_t)` of a point pair of the cell is the product `R(h_L) R(h_R)` of the right
multiplications by the images of its two points at the frame points of the last two slots: the chain sends the pin to
the frame product `L_(h_R) h_L` (`FrameChain.frameChainOf_pairPinCol_copyImage`, the last two codes crossing
literally) and `R_(s t) = R_t R_s` (`Fine.frobRight_mul`): `RNatCell.cellBent_pin_images_gen`. Twisted by the shift of a
place pair `c` it is the product of the images at the two places of `c` (`RNatCell.cellBent_twistedPin_images`,
through `cellBent_twistedPin_pair`). On a reader `K_c Z` read along a matching keeping the register coordinate, the
part under the pin lies on any block `B` that, read back, fixes the letter block of the pin
(`RNatCell.cellBent_pinSupport_reindexed`, from `cellBent_pin_oldCut_support` and `kron_fix_submatrix_of_fst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Structure (rightMulM)
open scoped Kronecker

section Cell

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd
  SymPlGH.Decision.Spaces
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Fine

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

set_option hygiene false in
local notation "Fs" s:max => (frobRight (Cd.compMul R'.ι)
  ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K * Fine.pairPinCol Y.O.res (cellPairEquiv Y s)) :
    Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ)

/-- **The realized pin of a point pair is the product of the images of its points at the frame points of the last two
slots** (Lemmas 15.17 and 13.19): `F_t = R(h_L) R(h_R)`. -/
theorem cellBent_pin_images_gen (t : oneSlotPt S) :
    Fs t = (rightMulM (Cd.compMul R'.ι) (R'.copyImage (Sum.inl (Y.O.sort (Fin.natAdd Y.O.n 0)))
          (FrameChain.lastTwoPlace S.outer N.G N.mixed Cd Y.O 0)
          (FrameChain.lastTwoPoint S.outer Y.O 0 (cellPairEquiv Y t 0))) *
        rightMulM (Cd.compMul R'.ι) (R'.copyImage (Sum.inl (Y.O.sort (Fin.natAdd Y.O.n 1)))
          (FrameChain.lastTwoPlace S.outer N.G N.mixed Cd Y.O 1)
          (FrameChain.lastTwoPoint S.outer Y.O 1 (cellPairEquiv Y t 1))) :
            Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) := by
  have e1 := congrArg (frobRight (Cd.compMul R'.ι))
    (FrameChain.frameChainOf_pairPinCol_copyImage S.outer N.G N.mixed Cd Y.O R' (cell_lastTwo_literal Y)
      (cellPairEquiv Y t))
  exact e1.trans (frobRight_mul (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').laws _ _)

/-- **The twisted pin of a point pair is the product of the images of its points at the place pair of the vacuum**
(Lemmas 15.17 and 13.19). -/
theorem cellBent_twistedPin_images (c : Fin (Fintype.card (Cd.X (Sum.inl false))) ×
    Fin (Fintype.card (Cd.X (Sum.inl true)))) (t : oneSlotPt S) :
    ((X.bendWireDatum E false).slotAction ((bentCellOrbit Y N R' X E).shift c)).map X.L.complexEmbedding * Fs t *
        ((X.bendWireDatum E false).slotAction ((bentCellOrbit Y N R' X E).shift c)⁻¹).map X.L.complexEmbedding =
      (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) c.1 t.1) :
          Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) *
        (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) c.2 t.2) :
          Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) :=
  cellBent_twistedPin_pair Y N R' X E c t (cellBent_pin_images_gen Y N R' X E t)

end RNatCell

end Cell

section CellCut

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd
  SymPlGH.Decision.Spaces
open SymPlGH.Even.Record (pointReaders)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))

open scoped Notation.imLk_imRk

set_option hygiene false in
local notation "Wj" => WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)

set_option hygiene false in
local notation "rhoLR" => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) t.1)ᴴ *
  (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) t.2)ᴴ

/-- **The part of a reindexed reader under a pin lies on a block fixing the letter block of the pin**
(Lemma 15.17): for `Θ = (K_c Z)` read along a matching `f` keeping the register coordinate and acting by `g`
on the rest, a block `B` on the new coordinates whose reading back `B'` fixes `ρ_(t_L)ᴴ ρ'_(t_R)ᴴ` gives
`((F_t) ⊗ B) Θ = (F_t ⊗ 1) Θ` for the pin `F_t = R(h_(c_L, t_L)) R(h'_(c_R, t_R))`. -/
theorem cellBent_pinSupport_reindexed {Yb : Type} [Fintype Yb] [DecidableEq Yb] (j : Fin 2)
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) (t : oneSlotPt S)
    (f : Fin X.base.rdim × Yb ≃ Fin X.base.rdim × Wj) (g : Yb ≃ Wj) (hf : ∀ p, f p = (p.1, g p.2))
    (B : Matrix Yb Yb ℂ) (hB : B.submatrix g.symm g.symm * (rhoLR) = rhoLR)
    (Zm : Matrix (Fin X.base.rdim × Wj) (Fin X.base.rdim × Wj) ℂ) :
    ((imLk t.1 * imRk t.2) ⊗ₖ B) *
        ((show Matrix (Fin X.base.rdim × Wj) (Fin X.base.rdim × Wj) ℂ from
          ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut (X := X) j c.1 c.2) * Zm).submatrix f f =
      ((imLk t.1 * imRk t.2) ⊗ₖ (1 : Matrix Yb Yb ℂ)) *
        ((show Matrix (Fin X.base.rdim × Wj) (Fin X.base.rdim × Wj) ℂ from
          ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut (X := X) j c.1 c.2) * Zm).submatrix f f := by
  refine kron_fix_submatrix_of_fst f g hf _ B _ ?_
  have h := cellBent_pin_oldCut_support R' X (Z := Fin X.base.rdim × Wj) j c t 1
    (fun x => by rw [Matrix.one_mul, Matrix.mul_one]) (fun y => by rw [Matrix.one_mul, Matrix.mul_one])
    (B.submatrix g.symm g.symm) hB Zm
  simpa only [Matrix.mul_one] using h

set_option hygiene false in
local notation "Fh" => placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) t.2 *
  placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) t.1

/-- **The part of a reindexed reader under a pin lies on the joint head block of the pin** (Lemma 15.17): with
the head slices at the copied points self-adjoint, commuting and idempotent, the joint head block
`F = B^R_(t_R) B^L_(t_L)` read along `g` is a block as in `cellBent_pinSupport_reindexed`. -/
theorem cellBent_pinSupport_head {Yb : Type} [Fintype Yb] [DecidableEq Yb]
    (flips : ∀ s, S.outer.PointFlips s (copiedPt S s))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0) (j : Fin 2)
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) (t : oneSlotPt S)
    (f : Fin X.base.rdim × Yb ≃ Fin X.base.rdim × Wj) (g : Yb ≃ Wj) (hf : ∀ p, f p = (p.1, g p.2))
    (Zm : Matrix (Fin X.base.rdim × Wj) (Fin X.base.rdim × Wj) ℂ) :
    ((imLk t.1 * imRk t.2) ⊗ₖ (Fh).submatrix g g) *
        ((show Matrix (Fin X.base.rdim × Wj) (Fin X.base.rdim × Wj) ℂ from
          ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut (X := X) j c.1 c.2) * Zm).submatrix f f =
      ((imLk t.1 * imRk t.2) ⊗ₖ (1 : Matrix Yb Yb ℂ)) *
        ((show Matrix (Fin X.base.rdim × Wj) (Fin X.base.rdim × Wj) ℂ from
          ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut (X := X) j c.1 c.2) * Zm).submatrix f f := by
  refine cellBent_pinSupport_reindexed R' X j c t f g hf _ ?_ Zm
  have hsub : ((Fh).submatrix g g).submatrix g.symm g.symm = Fh := by
    ext a b
    simp [Matrix.submatrix_apply]
  rw [hsub, ResolvedChargedData.headSlice_herm (copiedPt S) false j t.1,
    ResolvedChargedData.headSlice_herm (copiedPt S) true j t.2,
    ResolvedChargedData.headSlices_comm (copiedPt S) flips hflip j t.1 t.2]
  exact ResolvedChargedData.headBlock_idem (copiedPt S) flips hflip j t.1 t.2

end RNatCell

end CellCut

end SymPlGH.Evaluation.Odd.Record
