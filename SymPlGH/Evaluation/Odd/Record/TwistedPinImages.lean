module

public import SymPlGH.Evaluation.Odd.Codes.FrameChainPinImages
public import SymPlGH.Evaluation.Odd.Record.PlaceImageTwist
public import SymPlGH.Evaluation.Odd.Record.TwistedPinFactor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The twisted pins of the last two slots are the products of the twisted place images (Lemma 15.17)

Lemmas 13.19, 13.27 and 15.17.

On the fused datum with the bent wire, the right multiplication by the slot twist `S_g` of the realized pin of a point
pair `t` of the last two slots is the product `a_(t 0) b_(t 1)` of the right multiplications by the images of the two
points at the frame points of their slots moved by `g` (`ResolvedChargedData.twistedPin_eq_placeImages`): the pin is
the frame product of the two images (`Codes.FrameChain.frameChainOf_pairPinCol_copyImage`), its twist the product of
the twisted right multiplications (`RecordDatum.rightMulM_slotAction_leftAction`), and the slot action moves the
images (`ResolvedChargedData.fusedBend_slotAction_copyImage`). The place images at one slot are orthogonal idempotents,
those at the two slots commute (`Codes.FrameChain.lastTwoImage_mul_same`, `Codes.FrameChain.lastTwoImage_comm`):
with `e = piFinTwoEquiv`, these are the twisted pins `F_s = a_(e s).1 b_(e s).2` of the selection of the factors
(`ResolvedChargedData.twistedPins_placeFactors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Structure (rightMulM)
open SymPlGH.Evaluation.Frames (CodeFamily)

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {Fo : CodeFamily σ}
  {G : FrobCodeFamily τ} {M : FrobMixedCrossing Fo.toFrob G} {Cd : (Fo.toFrob.sum G M).Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {V W : ℕ → (Fo.toFrob.sum G M).Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ ⊕ τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
  (E : X.ExtendedReaders)

open scoped RNatCell.Notation.Rj RNatCell.Notation.lawsJ

/-- **The slot action of the fused datum with the bent wire moves the images of the points** (Lemma 13.27, rule 2). -/
theorem fusedBend_slotAction_copyImage (g : (Rj).Perms) (s : σ ⊕ τ) (i : Fin (Fintype.card (Cd.X s)))
    (h : ((Fo.toFrob.sum G M).code s).H) :
    ((Rj).slotAction g).map X.L.complexEmbedding *ᵥ R.copyImage s i h = R.copyImage s (g s i) h := by
  have hS : ((Rj).slotAction g).map X.L.complexEmbedding =
      R.α (SymPlGH.Evaluation.Frames.typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) g) := by
    ext i j
    exact X.hf _ (X.complexData.slotAction_mem g i j)
  rw [hS]
  exact R.α_mulVec_copyImage g s i h

/-- **The twisted pin of a point pair of the last two slots is the product of the twisted place images**
(Lemmas 15.17 and 13.19): `R(S_g (K p_t)) = a_(t 0) b_(t 1)`, `a`, `b` the right multiplications by the
images of the points at the frame points of the two slots moved by `g`. -/
theorem twistedPin_eq_placeImages (O : OuterOpening Fo)
    (hlit : ∀ e i, passageBlock (Fo.cross (Fine.lastTwo O.sort 1) (Fine.lastTwo O.sort 0)) e i =
      if e = i then 1 else 0)
    (g : (Rj).Perms) (t : Fo.Tup (Fine.lastTwo O.sort)) :
    rightMulM (Cd.compMul R.ι) (((Rj).slotAction g).map X.L.complexEmbedding *ᵥ
        fun k => ((FrameChain.frameChainOf Fo G M Cd O R).K * Fine.pairPinCol O.res t) k ()) =
      FrameChain.lastTwoImage Fo G M Cd O R 0 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 0)) (t 0) *
        FrameChain.lastTwoImage Fo G M Cd O R 1 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 1)) (t 1) := by
  rw [FrameChain.frameChainOf_pairPinCol_copyImage Fo G M Cd O R hlit t]
  refine ((Rj).rightMulM_slotAction_leftAction (lawsJ) g R.frobenius (fun i a b => X.emb_mul_eq i a b) _ _).trans ?_
  exact congrArg₂ (· * ·) (congrArg _ (X.fusedBend_slotAction_copyImage E g _ _ _))
    (congrArg _ (X.fusedBend_slotAction_copyImage E g _ _ _))

/-- **The twisted pins of the last two slots are products of orthogonal commuting place idempotents** (Lemma 15.17): for
the slot twist `S_g` and every equivalence `ep` of the pins with the point pairs of the last
two slots, the twisted pins are `F_s = a_(e s).1 b_(e s).2`, `e = piFinTwoEquiv ∘ ep`, with `a`, `b` the place images
at the frame points moved by `g`, orthogonal idempotents at each slot commuting with each other. -/
theorem twistedPins_placeFactors (O : OuterOpening Fo)
    (hlit : ∀ e i, passageBlock (Fo.cross (Fine.lastTwo O.sort 1) (Fine.lastTwo O.sort 0)) e i =
      if e = i then 1 else 0)
    (g : (Rj).Perms) {T : Type} (ep : T ≃ Fo.Tup (Fine.lastTwo O.sort)) :
    (∀ s, rightMulM (Cd.compMul R.ι) (((Rj).slotAction g).map X.L.complexEmbedding *ᵥ
        fun k => ((FrameChain.frameChainOf Fo G M Cd O R).K * Fine.pairPinCol O.res (ep s)) k ()) =
      FrameChain.lastTwoImage Fo G M Cd O R 0 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 0))
          ((ep.trans (piFinTwoEquiv fun j => Fo.X (Fine.lastTwo O.sort j))) s).1 *
        FrameChain.lastTwoImage Fo G M Cd O R 1 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 1))
          ((ep.trans (piFinTwoEquiv fun j => Fo.X (Fine.lastTwo O.sort j))) s).2) ∧
    (∀ x x', FrameChain.lastTwoImage Fo G M Cd O R 0 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 0)) x *
        FrameChain.lastTwoImage Fo G M Cd O R 0 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 0)) x' =
      if x = x' then FrameChain.lastTwoImage Fo G M Cd O R 0 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 0)) x
      else 0) ∧
    (∀ y y', FrameChain.lastTwoImage Fo G M Cd O R 1 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 1)) y *
        FrameChain.lastTwoImage Fo G M Cd O R 1 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 1)) y' =
      if y = y' then FrameChain.lastTwoImage Fo G M Cd O R 1 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 1)) y
      else 0) ∧
    (∀ x y, FrameChain.lastTwoImage Fo G M Cd O R 0 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 0)) x *
        FrameChain.lastTwoImage Fo G M Cd O R 1 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 1)) y =
      FrameChain.lastTwoImage Fo G M Cd O R 1 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 1)) y *
        FrameChain.lastTwoImage Fo G M Cd O R 0 (g _ (FrameChain.lastTwoPlace Fo G M Cd O 0)) x) :=
  ⟨fun s => X.twistedPin_eq_placeImages E O hlit g (ep s),
    fun x x' => FrameChain.lastTwoImage_mul_same Fo G M Cd O R 0 _ x x',
    fun y y' => FrameChain.lastTwoImage_mul_same Fo G M Cd O R 1 _ y y',
    fun x y => FrameChain.lastTwoImage_comm Fo G M Cd O R hlit _ _ x y⟩

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
