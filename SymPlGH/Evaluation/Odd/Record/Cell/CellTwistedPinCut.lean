module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCopiedPinPosition
public import SymPlGH.Evaluation.Odd.Record.HeadCutsCentreRefined
public import SymPlGH.Evaluation.Odd.Record.OldCutPinSelect
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotConjFrobRight
public import SymPlGH.Evaluation.Odd.Record.PlaceImageTwist
public import SymPlGH.Evaluation.Odd.Codes.PlaceImageFactors
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pins of the cell twisted to the place pair of a piece select one term of its old cut (Lemma 15.17)

Lemma 15.17 (the copy unit of `(i, j)` acts on the pair as the projection onto `Y_(ij)`, at
the middle `R_c = z_c R`; the `c` copy sits on the `c` summand of the middle, and the subscript follows the copy),
Lemmas 13.19, 13.27 and 15.17.

* `ResolvedChargedData.bendWire_twisted_copyImage`: the slot action of the bend datum with the wire conjugates the
  right multiplication by the image of a point at a place to the image at the moved place;
* `ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut_eq_sum`: the old cut of a place pair is the sum over the
  point pairs of the products of the images at the two places beside the products of the adjoint slices;
* `RNatCell.cellBent_twistedPin_pair`: the pin of a point pair of the cell twisted by the shift of a place pair `c` is
  the product of the images of its two points at the two places of `c`;
* `RNatCell.cellBent_twistedPin_oldCut`: so the twisted pin keeps the single term of its own point pair in the old cut
  of `c` (`oldCut_pin_select`), with no relabelling: the copy correlation of the pieces at `c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Structure (rightMulM)
open scoped Kronecker

namespace ResolvedChargedData

section Twist

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
  (E : X.ExtendedReaders)

end Twist

end ResolvedChargedData

section HeadCutSum

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd
  SymPlGH.Decision.Spaces

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd}

/-- **The old cut of a place pair as a sum over the point pairs** (Lemma 13.19): `K_(i_L, i_R) =
Σ_(x, y) R(h_(i_L, x)) R(h'_(i_R, y)) ⊗ (ρ_xᴴ ρ'_yᴴ)`. -/
theorem copiedOldCut_eq_sum (j : Fin 2) (iL : Fin (X.base.slots (Sum.inl false)))
    (iR : Fin (X.base.slots (Sum.inl true))) :
    copiedOldCut (X := X) j iL iR =
      ∑ p : ((openedNewCodes Dt L).family.code (Sum.inl false)).H ×
          ((openedNewCodes Dt L).family.code (Sum.inl true)).H,
        (rightMulM X.mB (R'.copyImage (Sum.inl false) iL p.1) *
          rightMulM X.mB (R'.copyImage (Sum.inl true) iR p.2)) ⊗ₖ
        ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) p.1)ᴴ *
          (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) p.2)ᴴ) := by
  unfold copiedOldCut ResolvedChargedData.placeCut actionReader
  rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.mul_kronecker_mul]
  rfl

end ResolvedChargedData.ExtendedReaders.HeadCuts

end HeadCutSum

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
local notation "Nn" => N

open scoped Notation.Rb_3

set_option hygiene false in
local notation "αc" => ((X.bendWireDatum E false).slotAction ((bentCellOrbit Y (Nn) R' X E).shift c)).map
  X.L.complexEmbedding

set_option hygiene false in
local notation "βc" => ((X.bendWireDatum E false).slotAction ((bentCellOrbit Y (Nn) R' X E).shift c)⁻¹).map
  X.L.complexEmbedding

set_option hygiene false in
local notation "Fs" s:max => (frobRight (Cd.compMul R'.ι)
  ((FrameChain.frameChainOf S.outer (Nn).G (Nn).mixed Cd Y.O R').K * Fine.pairPinCol Y.O.res (cellPairEquiv Y s)) :
    Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ)

set_option hygiene false in
local notation "imL" x:max => (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) c.1 x) :
  Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ)

set_option hygiene false in
local notation "imR" y:max => (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) c.2 y) :
  Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ)

/-- **The pin of a point pair twisted by the shift of a place pair is the product of the images of its points at the
two places** (Lemmas 15.17 and 13.19): with the realized pin `F_t = R(h_L) R(h_R)` at the frame points of
the last two slots, `S_(shift c) F_t S_(shift c)⁻¹ = R(h_(c_L, t_L)) R(h'_(c_R, t_R))`. -/
theorem cellBent_twistedPin_pair (c : Fin (Fintype.card (Cd.X (Sum.inl false))) ×
    Fin (Fintype.card (Cd.X (Sum.inl true)))) (t : oneSlotPt S)
    (hFs : Fs t = (rightMulM (Cd.compMul R'.ι) (R'.copyImage (Sum.inl (Y.O.sort (Fin.natAdd Y.O.n 0)))
          (FrameChain.lastTwoPlace S.outer (Nn).G (Nn).mixed Cd Y.O 0)
          (FrameChain.lastTwoPoint S.outer Y.O 0 (cellPairEquiv Y t 0))) *
        rightMulM (Cd.compMul R'.ι) (R'.copyImage (Sum.inl (Y.O.sort (Fin.natAdd Y.O.n 1)))
          (FrameChain.lastTwoPlace S.outer (Nn).G (Nn).mixed Cd Y.O 1)
          (FrameChain.lastTwoPoint S.outer Y.O 1 (cellPairEquiv Y t 1))) :
            Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ)) :
    αc * Fs t * βc = imL t.1 * imR t.2 := by
  have hβα : βc * αc = 1 := by
    have h := congrArg (fun A : Matrix (Rb).Reg (Rb).Reg X.L.K => A.map X.L.complexEmbedding)
      ((Rb).slotAction_inv_mul (X.bendWireDatum_laws E false) ((bentCellOrbit Y (Nn) R' X E).shift c))
    exact Matrix.map_mul.symm.trans (h.trans (Matrix.map_one _ (map_zero _) (map_one _)))
  have hsplit : ∀ A B : Matrix (Rb).Reg (Rb).Reg ℂ, αc * (A * B) * βc = (αc * A * βc) * (αc * B * βc) := by
    intro A B
    calc αc * (A * B) * βc = αc * A * (βc * αc) * B * βc := by rw [hβα, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine (congrArg (fun F => αc * F * βc) hFs).trans ((hsplit _ _).trans ?_)
  set g := (bentCellOrbit Y (Nn) R' X E).shift c
  have htw : ∀ (s : Bool ⊕ N.τ) (i : Fin (Fintype.card (Cd.X s))) (x : ((Nn).family.code s).H),
      ((Rb).slotAction g).map X.L.complexEmbedding *
          (rightMulM R'.toSlotFrame.mul (R'.copyImage s i x) : Matrix (Rb).Reg (Rb).Reg ℂ) *
          ((Rb).slotAction g⁻¹).map X.L.complexEmbedding =
        rightMulM R'.toSlotFrame.mul (R'.copyImage s (g s i) x) := fun s i x =>
    ((Rb).slotAction_conj_rightMulM (X.bendWireDatum_laws E false) g (fun i a b => X.emb_mul_eq i a b) _).trans
      (congrArg _ ((congrArg (· *ᵥ R'.copyImage s i x) (X.bendWire_slotAction_map E g)).trans
        (R'.α_mulVec_copyImage g s i x)))
  refine (congrArg₂ (· * ·) (htw _ _ _) (htw _ _ _)).trans ?_
  have hb : (bentCellOrbit Y (Nn) R' X E).act g (bentCellOrbit Y (Nn) R' X E).base = c :=
    (bentCellOrbit Y (Nn) R' X E).shift_base c
  have hb1 : g (Sum.inl false) (cellFrameSlot Y (Nn) Cd false Y.lastSlotL) = c.1 := congrArg Prod.fst hb
  have hb2 : g (Sum.inl true) (cellFrameSlot Y (Nn) Cd true Y.lastSlotR) = c.2 := congrArg Prod.snd hb
  have hpt := sigma_pairTupEquivAt (cell_last_two Y) t
  have p0 : (⟨Y.O.sort (Fin.natAdd Y.O.n 0), (g (Sum.inl _) (FrameChain.lastTwoPlace S.outer (Nn).G (Nn).mixed Cd
      Y.O 0), FrameChain.lastTwoPoint S.outer Y.O 0 (cellPairEquiv Y t 0))⟩ :
        Σ x, Fin (Fintype.card (Cd.X (Sum.inl x))) × S.outer.X x) = ⟨false, (c.1, t.1)⟩ := by
    refine sigma_pair_eq (β := fun x => Fin (Fintype.card (Cd.X (Sum.inl x)))) (γ := fun x => S.outer.X x) ?_ ?_
    · rw [← hb1]
      exact sigma_apply_eq (β := fun x => Fin (Fintype.card (Cd.X (Sum.inl x)))) (fun x => g (Sum.inl x))
        (sigma_lastTwoPlace_zero Y (Nn))
    · exact (FrameChain.sigma_lastTwoPoint S.outer Y.O 0 (cellPairEquiv Y t 0)).trans hpt.1
  have p1 : (⟨Y.O.sort (Fin.natAdd Y.O.n 1), (g (Sum.inl _) (FrameChain.lastTwoPlace S.outer (Nn).G (Nn).mixed Cd
      Y.O 1), FrameChain.lastTwoPoint S.outer Y.O 1 (cellPairEquiv Y t 1))⟩ :
        Σ x, Fin (Fintype.card (Cd.X (Sum.inl x))) × S.outer.X x) = ⟨true, (c.2, t.2)⟩ := by
    refine sigma_pair_eq (β := fun x => Fin (Fintype.card (Cd.X (Sum.inl x)))) (γ := fun x => S.outer.X x) ?_ ?_
    · rw [← hb2]
      exact sigma_apply_eq (β := fun x => Fin (Fintype.card (Cd.X (Sum.inl x)))) (fun x => g (Sum.inl x))
        (sigma_lastTwoPlace_one Y (Nn))
    · exact (FrameChain.sigma_lastTwoPoint S.outer Y.O 1 (cellPairEquiv Y t 1)).trans hpt.2
  have img : ∀ {p p' : Σ x, Fin (Fintype.card (Cd.X (Sum.inl x))) × S.outer.X x}, p = p' →
      (rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl p.1) p.2.1 p.2.2) :
          Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) =
        rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl p'.1) p'.2.1 p'.2.2) := fun e => by subst e; rfl
  refine congrArg₂ (· * ·) ?_ ?_
  · have e := img p0
    dsimp only at e
    exact e
  · have e := img p1
    dsimp only at e
    exact e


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

set_option hygiene false in
local notation "Nn" => openedNewCodes Dt L

open scoped Notation.imLk_imRk

set_option hygiene false in
local notation "Wq" => WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)

/-- **The part of the reader under a pin lies on the letter block of the pin's own point pair** (Lemma 15.17):
for `Θ = K_c Z` with `K_c` the old cut of the place pair `c`, a register cut `Lr` commuting with the images at `c`, and
`P` fixing the letter block `ρ_(t_L)ᴴ ρ'_(t_R)ᴴ` of the pin `t`, `((F_t Lr) ⊗ P) Θ = ((F_t Lr) ⊗ 1) Θ` with
`F_t = R(h_(c_L, t_L)) R(h'_(c_R, t_R))` (the twisted pin of `t`, `cellBent_twistedPin_pair`). -/
theorem cellBent_pin_oldCut_support {Z : Type} (j : Fin 2) (c : Fin (Fintype.card (Cd.X (Sum.inl false))) ×
    Fin (Fintype.card (Cd.X (Sum.inl true)))) (t : oneSlotPt S) (Lr : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)
    (hLa : ∀ x, Lr * imLk x = imLk x * Lr) (hLb : ∀ y, Lr * imRk y = imRk y * Lr)
    (P : Matrix (Wq)
      (Wq) ℂ)
    (hP : P * ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) t.1)ᴴ *
        (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) t.2)ᴴ) =
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) t.1)ᴴ *
        (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) t.2)ᴴ)
    (Zm : Matrix (Fin X.base.rdim × Wq) Z ℂ) :
    ((imLk t.1 * imRk t.2 * Lr) ⊗ₖ P) *
        ((show Matrix (Fin X.base.rdim × Wq) (Fin X.base.rdim × Wq) ℂ from
          ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut (X := X) j c.1 c.2) * Zm) =
      ((imLk t.1 * imRk t.2 * Lr) ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
          (chargedPair period j)) (Wq) ℂ)) *
        ((show Matrix (Fin X.base.rdim × Wq) (Fin X.base.rdim × Wq) ℂ from
          ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut (X := X) j c.1 c.2) * Zm) := by
  rw [ResolvedChargedData.ExtendedReaders.HeadCuts.copiedOldCut_eq_sum (X := X) j c.1 c.2]
  exact oldCut_pinPart_support (fun x => imLk x) (fun y => imRk y)
    (fun p => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) p.1)ᴴ *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) p.2)ᴴ)
    (fun x x' => R'.rightMulM_copyImage_mul_same (s := Sum.inl false) (FrobCode.copy_isCopy _) _ x x')
    (fun y y' => R'.rightMulM_copyImage_mul_same (s := Sum.inl true) (FrobCode.copy_isCopy _) _ y y')
    (fun x y => R'.rightMulM_copyImage_comm_of_literal (fun g h h' => FrobNewCodes.family_T_outer (Nn) h h' g)
      _ _ x y) Lr hLa hLb t.1 t.2 P hP Zm

end RNatCell

end CellCut

end SymPlGH.Evaluation.Odd.Record
