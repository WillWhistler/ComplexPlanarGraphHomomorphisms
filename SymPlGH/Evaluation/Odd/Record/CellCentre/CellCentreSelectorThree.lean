module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSelectorRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadPinBlocks
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Assembly.Notation

/-!
# The centre selector on the old three-reader pieces at a cell (Lemma 15.17)

Lemma 15.17 (the raw matrix of a junction `ρ_J(x) B^R(p_R) B^L(p_L)`), Lemma 15.17 and Section 15.

At a cell the head pin block of a pin is the joint head block of the copied points, so as a matrix on the pair word
it is the product of the head slices of the two old codes, `Q_p ⊗ 1 = ρ_R(p_R) ρ_L(p_L)` (`headPinBlock_kron`). On the
old three-reader piece `D_3 = D^L_(i_L) D^R_(i_R) Θ_i`, fixed by both old readers and by the comparison reader, the
marker therefore pulls through as the product of the right multipliers of the two old slots
(`CentreSelector.marker_pull`). For a controlled first marginal `r_z = Σ_(b, p) F((b, p), z) ρ_b (Q_p ⊗ 1)` the place
cut of the centre acts on `D_3` as `(G ⊗ 1)` with `G = Σ conj(F) R(γ_x(e_z)) B_J(b) B^R(p_R) B^L(p_L)`
(`placeCut_three_cell`), and as the block sum of the weights of a central `g` with `R(g) = G`
(`placeCut_three_cell_blockSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

/-- **A piece fixed by its three factors**: for commuting idempotents `A`, `B` commuting with an idempotent `T`, the
piece `A B T` is fixed by each of them. -/
theorem piece_fixed_three {n : Type} [Fintype n] [DecidableEq n] (A B T : Matrix n n ℂ)
    (hAB : A * B = B * A) (hA : A * T = T * A) (hB : B * T = T * B)
    (hAA : A * A = A) (hBB : B * B = B) (hTT : T * T = T) :
    A * (A * B * T) = A * B * T ∧ B * (A * B * T) = A * B * T ∧ T * (A * B * T) = A * B * T := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hAB, Matrix.mul_assoc A B B, hBB]
  · calc T * (A * B * T) = A * B * (T * T) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hA, Matrix.mul_assoc A T B, ← hB]
          simp only [Matrix.mul_assoc]
      _ = A * B * T := by rw [hTT]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [hRS : Nonempty pair.rightSupport] [hLS : Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

open scoped Notation.HA

/-- **The head pin block is the product of the head slices of the old codes** (Lemma 15.17):
`Q_t ⊗ 1 = ρ_R(t_R) ρ_L(t_L)` on the pair word of each fused letter. -/
theorem headPinBlock_kron
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m)) (j : Fin 2)
    (t : oneSlotPt S) :
    headPinBlock Y j t ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
      placeSlice (HA true j) t.2 * placeSlice (HA false j) t.1 := by
  erw [placeSlice_copyRowAction, placeSlice_copyRowAction, ← Matrix.mul_kronecker_mul]
  rw [Matrix.one_mul]
  match j with
  | 0 => rw [headBlock_zero_eq_headPinBlock Y L (copiedPt_flips Y.M) hflip t]
  | 1 => rw [headBlock_one_eq_headPinBlock Y L (copiedPt_flips Y.M) hflip hV t]

variable {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  (J : OpenedCompReaders Dt L R')
  (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
    X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
  (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
    X.imgJ (X.actJ J))

open scoped Notation.EX

set_option hygiene false in
local notation "Θ" a:max i:max => X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i

set_option hygiene false in
local notation "DL" a:max c:max =>
  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c

set_option hygiene false in
local notation "DR" a:max c:max =>
  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c

set_option hygiene false in
local notation "BmC" a:max c:max p:max =>
  (CentreSelector.oldMult ((openedNewCodes Dt L).family.code (Sum.inl true))
      (fun h => rightMulM X.mB (R'.copyImage (Sum.inl true) c.2 h)) p.2 *
    CentreSelector.oldMult ((openedNewCodes Dt L).family.code (Sum.inl false))
      (fun h => rightMulM X.mB (R'.copyImage (Sum.inl false) c.1 h)) p.1)

include Y hRS hLS in
/-- **The centre selector on an old three-reader piece at a cell** (Lemma 15.17): for a
controlled first marginal `r_z = Σ_(b, p) F((b, p), z) ρ_b (Q_p ⊗ 1)` of an action `ρ_Z` of the centre,
`D^Z_x (D^L_(i_L) D^R_(i_R) Θ_i) = (G ⊗ 1) (D^L_(i_L) D^R_(i_R) Θ_i)` with
`G = Σ_(z, b, p) conj(F((b, p), z)) R(γ_x(e_z)) B_J(b) B^R(p_R) B^L(p_L)`. -/
theorem placeCut_three_cell
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (hcross : ∀ j iL iR, DL j iL * DR j iR = DR j iR * DL j iL)
    (hcommL : ∀ j iL i, DL j iL * Θ j i = Θ j i * DL j iL)
    (hcommR : ∀ j iR i, DR j iR * Θ j i = Θ j i * DR j iR) (a : Fin 2)
    (ρZ : Matrix (X.recordPairWord a)
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × X.recordPairWord a) ℂ)
    (F : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
      ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → ℂ)
    (hr : ∀ z, placeSlice ρZ z = ∑ y, F y z •
      (X.compSliceR J a y.1 * (show Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ from
        Y.headPinBlock a y.2 ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))))
    (i : Fin ((EX).rs a).n) (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
    (x : Fin (X.base.slots (Sum.inr RNatSort.centre))) :
    X.placeCut (W := X.recordPairWord a) (Sum.inr RNatSort.centre) ρZ x * (DL a c.1 * DR a c.2 * Θ a i) =
      ((∑ z, ∑ y, star (F y z) • (rightMulM X.mB (R'.copyImage (Sum.inr RNatSort.centre) x z) *
          (X.slotPull a i y.1 * BmC a c y.2))) ⊗ₖ (1 : Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ)) *
        (DL a c.1 * DR a c.2 * Θ a i) := by
  have hLL : DL a c.1 * DL a c.1 = DL a c.1 := by
    have e : DL a c.1 * DL a c.1 = if c.1 = c.1 then DL a c.1 else 0 :=
      X.placeCut_orth (ResolvedChargedData.headAction_placeAction (copiedPt S) false a) c.1 c.1
    simp only [↓reduceIte] at e
    exact e
  have hRR : DR a c.2 * DR a c.2 = DR a c.2 := by
    have e : DR a c.2 * DR a c.2 = if c.2 = c.2 then DR a c.2 else 0 :=
      X.placeCut_orth (ResolvedChargedData.headAction_placeAction (copiedPt S) true a) c.2 c.2
    simp only [↓reduceIte] at e
    exact e
  have hTT : Θ a i * Θ a i = Θ a i := by
    have e : Θ a i * Θ a i = if i = i then Θ a i else 0 := (EX).orth a i i
    simp only [↓reduceIte] at e
    exact e
  obtain ⟨hsL, hsO, hΘ⟩ := piece_fixed_three _ _ _ (hcross a c.1 c.2) (hcommL a c.1 i) (hcommR a c.2 i) hLL hRR hTT
  have hQ := fun p => CentreSelector.marker_pull ((openedNewCodes Dt L).family.code (Sum.inl true))
    ((openedNewCodes Dt L).family.code (Sum.inl false)) (HA true a) (HA false a)
    (fun h => rightMulM X.mB (R'.copyImage (Sum.inl true) c.2 h))
    (fun h => rightMulM X.mB (R'.copyImage (Sum.inl false) c.1 h))
    (ResolvedChargedData.headAction_placeAction (copiedPt S) true a)
    (ResolvedChargedData.headAction_placeAction (copiedPt S) false a)
    (CentreSelector.slot_anti R' c.2) (CentreSelector.slot_anti R' c.1) (DL a c.1 * DR a c.2 * Θ a i) hsO hsL
    (fun p : oneSlotPt S => (p.2, p.1))
    (fun p : oneSlotPt S => (show Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ from
      Y.headPinBlock a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)))
    (fun p => headPinBlock_kron Y L hflip hV a p) p
  exact X.placeCut_three_selector J hmem hright a ρZ F
    (fun p : oneSlotPt S => (show Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ from
      Y.headPinBlock a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) hr i
    (DL a c.1 * DR a c.2 * Θ a i) hΘ (fun p => BmC a c p) hQ x

include Y hRS hLS in
/-- **The centre selector on an old three-reader piece at a cell as a block sum** (Lemma 15.17): if
the operator `G` of `placeCut_three_cell` is the right multiplication by a central frame vector `g`, the place cut of
the centre acts on `D^L_(i_L) D^R_(i_R) Θ_i` as `(Σ_β G_β E_β) ⊗ 1` with the block weights of `g`. -/
theorem placeCut_three_cell_blockSum
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (hcross : ∀ j iL iR, DL j iL * DR j iR = DR j iR * DL j iL)
    (hcommL : ∀ j iL i, DL j iL * Θ j i = Θ j i * DL j iL)
    (hcommR : ∀ j iR i, DR j iR * Θ j i = Θ j i * DR j iR) (a : Fin 2)
    (ρZ : Matrix (X.recordPairWord a)
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × X.recordPairWord a) ℂ)
    (F : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H × oneSlotPt S →
      ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → ℂ)
    (hr : ∀ z, placeSlice ρZ z = ∑ y, F y z •
      (X.compSliceR J a y.1 * (show Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ from
        Y.headPinBlock a y.2 ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))))
    (i : Fin ((EX).rs a).n) (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
    (x : Fin (X.base.slots (Sum.inr RNatSort.centre))) (g : Fin k → ℂ)
    (hg : ∑ z, ∑ y, star (F y z) • (rightMulM X.mB (R'.copyImage (Sum.inr RNatSort.centre) x z) *
        (X.slotPull a i y.1 * BmC a c y.2)) = rightMulM R'.toSlotFrame.mul g)
    (hc : leftMulM R'.toSlotFrame.mul g = rightMulM R'.toSlotFrame.mul g) :
    X.placeCut (W := X.recordPairWord a) (Sum.inr RNatSort.centre) ρZ x * (DL a c.1 * DR a c.2 * Θ a i) =
      ((∑ β, X.blockWeights g β • X.blockE β) ⊗ₖ (1 : Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ)) *
        (DL a c.1 * DR a c.2 * Θ a i) :=
  (Y.placeCut_three_cell L R' X J hmem hright hflip hV hcross hcommL hcommR a ρZ F hr i c x).trans
    (selector_kron_mul_congr _ (hg.trans (X.blockWeights_spec g hc)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
