module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopySupportSum
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSupp
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockRoot
public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The supports of the copies of the centre sum to a nonzero multiple of the unit at the bend datum (Lemma 15.17)

See Lemma 15.17.

* `sum_centreSupp_bend`: with the root `cellBlockRoot` of `d_B`, the supports `centreSupp i d_B` of the copies of the
  centre of the cell sum to a nonzero multiple of the unit of the bend datum with the wire: the nonzero scalar of
  `sum_centreSupp_smul_unit` is taken out of the sum, and the bend datum has the reference of the datum with the wire.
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


section BentSum

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws

set_option maxHeartbeats 2200000 in
include hO in
/-- **The supports of the copies of the centre of the cell sum to a nonzero multiple of the unit of the bend datum**
(Lemma 15.17, `CellBentRest.hs`), for copies and the unit of the code of the centre that are bimodule maps. -/
theorem sum_centreSupp_bend {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR}
    (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X)
    (hc : ∀ i, (Rn).OBimod (RLaws) (centreCopy E hK hO hF (cellBlockRoot Y X) i))
    (hU : (Rn).OBimod (RLaws) (cellHostUnit Y N R' X E hK hO (zWordCode Y))) :
    ∃ lam : X.L.K, lam ≠ 0 ∧ ∑ j : Fin ((X.bendWireDatum E false).slots (Sum.inr zs)),
      centreSupp E hK hO hF (cellBlockRoot Y X) j (hostDB Y) = lam • (X.bendWireDatum E false).unit := by
  obtain ⟨l, hl, hsum⟩ := sum_centreSupp_smul_unit Y N R' X E hK hO hF (cellBlockRoot Y X) (cellBlockRoot_spec Y X)
    (fun i => centreSupp_central Y N R' (zWordCode Y) zs hZ X E hK hO hF _ i _ (hc i) hU)
  have hr : (Rn).conj (X.ι (wholeHostCode Y).b_field.choose * (X.ι (zWordCode Y).b_field.choose)⁻¹) ≠ 0 :=
    (map_ne_zero _).mpr (mul_ne_zero (cellHost_b_ne Y N R' X (wholeHostCode Y))
      (inv_ne_zero (cellHost_b_ne Y N R' X (zWordCode Y))))
  rw [← Finset.smul_sum] at hsum
  refine ⟨_, mul_ne_zero (inv_ne_zero hr) hl, ?_⟩
  have h := congrArg (fun v => ((Rn).conj (X.ι (wholeHostCode Y).b_field.choose *
    (X.ι (zWordCode Y).b_field.choose)⁻¹))⁻¹ • v) hsum
  simp only [smul_smul, inv_mul_cancel₀ hr, one_smul] at h
  exact h

end BentSum

end SymPlGH.Evaluation.Odd.Record.RNatCell
