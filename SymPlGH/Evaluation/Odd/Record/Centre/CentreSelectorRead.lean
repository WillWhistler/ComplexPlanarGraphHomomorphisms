module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSelector
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsPlaces
public import SymPlGH.Evaluation.Odd.Record.FrameCentralBlocks
public import SymPlGH.Evaluation.Odd.Record.JointSelectorPass
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreMarkerPull

/-!
# The place cuts of the centre select a block sum on the readers of the comparison codes (Lemma 15.17)

Lemma 15.17 (the first position map kept by the comparison code), Lemma 15.17 (a central
element of the reference is a combination of its block units), Lemma 15.17, (A) (the old controls at their
units).

Let `ρ` be the action of a comparison code on its pair word and `D^Z_x = Σ_z R(γ_x(e_z)) ⊗ r_zᴴ` the place cut of the
centre for an action whose slices are combinations `r_z = Σ_b conj(M(z, b)) ρ_b` of the slices of `ρ`. On the opened
reader `Θ_i = Σ_b R(γ_i(e_b)) ⊗ ρ_bᴴ` of the slot `i`, the place cut acts as right multiplication by the centre
selector `g = Σ_b γ_i(e_b) · Σ_z (copairMap M)(z, b) γ_x(e_z)` (`CentreSelector.slot_selector`):
`D^Z_x Θ_i = (R(g) ⊗ 1) Θ_i` (`placeCut_legPairReader_selector`). When the selector is central, `R(g)` is a combination
`Σ_β G_β E_β` of the block units of the reference (`rightMulM_eq_blockSum_of_central`); the weights `selectorWeights`
are such a combination whenever one exists, so the place cut acts on the reader by `(Σ_β G_β E_β) ⊗ 1`
(`placeCut_legPairReader_blockSum`), and the weights pass the pair passage when the selector passes the carrier of
the pair by left multiplication (`blockWeights_pairPass`). A controlled first marginal whose old controls sit at
their units, `F((b, p), z) = f(b, z) η(p)` with `Σ_p η(p) Q_p = 1`, has slices of this form
(`slices_of_controlled_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

/-- Selectors agreeing beside the strand agree after a Kronecker product. -/
theorem selector_kron_mul_congr {V U : Type} [Fintype V] [Fintype U] [DecidableEq U]
    (Θ : Matrix (V × U) (V × U) ℂ) {G G' : Matrix V V ℂ} (h : G = G') :
    (G ⊗ₖ (1 : Matrix U U ℂ)) * Θ = (G' ⊗ₖ (1 : Matrix U U ℂ)) * Θ := by
  rw [h]

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k}

variable {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (J : OpenedCompReaders Dt L R')

namespace ResolvedChargedData

/-- **Block weights of a frame vector**: a combination `G` of the block units of the reference with
`R(w) = Σ_β G_β E_β`, whenever one exists (`rightMulM_eq_blockSum_of_central`), and `0` otherwise. -/
def blockWeights (w : Fin k → ℂ) : Fin X.refUnits.blocks → ℂ :=
  open Classical in
  if h : ∃ c : Fin X.refUnits.blocks → ℂ, rightMulM R'.toSlotFrame.mul w = ∑ β, c β • X.blockE β then h.choose
  else 0

/-- The right multiplication by a central vector is the combination of the block idempotents with
    its block weights. -/
theorem blockWeights_spec (w : Fin k → ℂ)
    (hc : leftMulM R'.toSlotFrame.mul w = rightMulM R'.toSlotFrame.mul w) :
    rightMulM R'.toSlotFrame.mul w = ∑ β, X.blockWeights w β • X.blockE β := by
  have h := X.rightMulM_eq_blockSum_of_central _ hc
  unfold blockWeights
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- The pair word of a fused letter in the record coordinates. -/
abbrev recordPairWord (a : Fin 2) : Type := WordIdx X.base.letterDim (X.pairOf a)

/-- A slice of the action of a comparison code, read on the pair word in the record coordinates. -/
abbrev compSliceR (a : Fin 2) (b : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H) :
    Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ :=
  show Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ from
    placeSlice (J.ρ a) b

/-- **The pull of a comparison slice through a reader**: the right multiplication `B(d(e_b))` at the slot `i` of
the comparison code of the pair `a` (`CentreSelector.oldMult`). -/
abbrev slotPull (a : Fin 2) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
    (b : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H) :
    Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ :=
  CentreSelector.oldMult ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a)))
    (fun c => rightMulM X.mB (R'.copyImage (Sum.inr (RNatSort.comp a)) i c)) b

/-- **The joint selector on a three-reader piece** (`CentreSelector.slice_pull`, `pull_prod`,
`joint_selector`): let the slices of an action of the centre be `r_z = Σ_(b, p) F((b, p), z) ρ_b Q_p` for the slices
`ρ_b` of the comparison code and markers `Q_p`, and let `D_3` be a matrix fixed by the comparison reader `Θ_i` on
which each marker pulls through as a frame operator, `(1 ⊗ Q_pᴴ) D_3 = (B_p ⊗ 1) D_3`. Then the place cut of the centre
acts on `D_3` as `(G ⊗ 1)` with `G = Σ_(z, b, p) conj(F((b, p), z)) R(γ_x(e_z)) B_J(b) B_p`. -/
theorem placeCut_three_selector
    (hmem : ∀ j (i : Fin (X.base.slots ((srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (srtJ (L := L)) (Λ := ΛJ (L := L)) (X.imgJ) (X.actJ J)) (a : Fin 2)
    {I : Type} [Fintype I]
    (ρZ : Matrix (X.recordPairWord a)
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × X.recordPairWord a) ℂ)
    (F : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H × I →
      ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → ℂ)
    (Qm : I → Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ)
    (hr : ∀ z, placeSlice ρZ z = ∑ y, F y z • (X.compSliceR J a y.1 * Qm y.2))
    (i : Fin ((X.extendedReadersOfOpened J hmem hright).rs a).n)
    (D3 : Matrix (Fin X.base.rdim × X.recordPairWord a) (Fin X.base.rdim × X.recordPairWord a) ℂ)
    (hΘ : X.legPairReader (X.extendedReadersOfOpened J hmem hright).srt (X.extendedReadersOfOpened J hmem hright).rs
          (X.extendedReadersOfOpened J hmem hright).img (X.extendedReadersOfOpened J hmem hright).act a i * D3 = D3)
    (Bm : I → Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)
    (hQ : ∀ p, ((1 : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ) ⊗ₖ (Qm p)ᴴ) * D3 =
      (Bm p ⊗ₖ (1 : Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ)) * D3)
    (x : Fin (X.base.slots (Sum.inr RNatSort.centre))) :
    X.placeCut (W := X.recordPairWord a) (Sum.inr RNatSort.centre) ρZ x * D3 =
      ((∑ z, ∑ y, star (F y z) • (rightMulM X.mB (R'.copyImage (Sum.inr RNatSort.centre) x z) *
          (X.slotPull a i y.1 * Bm y.2))) ⊗ₖ (1 : Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ)) * D3 := by
  have hJb : ∀ b, ((1 : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ) ⊗ₖ (X.compSliceR J a b)ᴴ) * D3 =
      (X.slotPull a i b ⊗ₖ (1 : Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ)) * D3 := fun b =>
    CentreSelector.slice_pull ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))) (J.ρ a)
      (fun c => rightMulM X.mB (R'.copyImage (Sum.inr (RNatSort.comp a)) i c)) (J.hρ a)
      (CentreSelector.slot_anti R' i) D3 hΘ b
  have hb : ∀ y : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H × I,
      ((1 : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ) ⊗ₖ (X.compSliceR J a y.1 * Qm y.2)ᴴ) * D3 =
        ((X.slotPull a i y.1 * Bm y.2) ⊗ₖ (1 : Matrix (X.recordPairWord a) (X.recordPairWord a) ℂ)) * D3 :=
    fun y => CentreSelector.pull_prod D3 _ _ _ _ (hJb y.1) (hQ y.2)
  have e := CentreSelector.joint_selector (V := Fin X.base.rdim) (Y := X.recordPairWord a)
    (Z := ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H)
    (I := ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).H × I) D3
    (fun y => X.compSliceR J a y.1 * Qm y.2) (fun y => X.slotPull a i y.1 * Bm y.2) hb
    (fun z => rightMulM X.mB (R'.copyImage (Sum.inr RNatSort.centre) x z)) (placeSlice ρZ) F hr
  exact e

end ResolvedChargedData

namespace ResolvedChargedData

variable {X' : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
