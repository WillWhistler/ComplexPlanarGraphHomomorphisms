module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBundle
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copies of the centre of the cell are idempotent (Lemma 15.17, `CopyCutData.c_idem`)

See Lemma 15.17.

* `centreCopy_idem_cell`: the copy `centreCopy hF root i` with `root ↦ √d_B` is idempotent for the product of the uncut
  host of the cell, given that it is a bimodule map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.CRY Notation.YB
  Notation.PcY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CentresOneY

section IdemCell

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws

/-- **The copy of the centre of the cell is idempotent for the product of the uncut host** (`CopyCutData.c_idem`,
Lemma 15.17): `centreCopy_idem` with the product of the realized bundle columns
`centreCopy_hbundle`, for the copy scaled
by `root = √d_B`. -/
theorem centreCopy_idem_cell {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR}
    (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (root : X.L.K)
    (hroot : X.L.complexEmbedding root = ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ))
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (hc : (Rn).OBimod (RLaws) (centreCopy E hK hO hF root i))
    (mL : (zWordCode Y).codeR.H → (zWordCode Y).codeR.H → (zWordCode Y).codeR.H → X.L.K)
    (hmL : ∀ j h h₂, X.L.complexEmbedding (mL j h h₂) = (zWordCode Y).codeR.m j (h, h₂)) :
    RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO (wholeHostCode Y))
      (RecordDatum.otensor (RLaws) (centreCopy E hK hO hF root i) (centreCopy E hK hO hF root i)) =
      centreCopy E hK hO hF root i := by
  have hr : root ≠ 0 := by
    intro h0
    have hp : (0 : ℝ) < (hostDB Y : ℝ) := Nat.cast_pos.mpr (CentresOneY).dB_pos
    rw [h0, map_zero] at hroot
    exact (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne') hroot.symm
  exact centreCopy_idem hF i root hr hc _ mL hmL
    (fun x y => centreCopy_hbundle Y N R' X E hK hO hF root hroot mL hmL x y)

end IdemCell

end SymPlGH.Evaluation.Odd.Record.RNatCell
