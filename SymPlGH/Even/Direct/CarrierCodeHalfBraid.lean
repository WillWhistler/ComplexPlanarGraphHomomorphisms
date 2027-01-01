module

public import SymPlGH.Problem.Native.NativeTransportedCodeExchange
public import SymPlGH.Problem.Native.NativeTransportedExchangeRigidity
public import SymPlGH.Core.JointTransparentCablePoint

/-!
# The half-braids of the code passages through a letter with the family's exchanges

See Section 14. For two codes `Q`, `S` with paid passages `f`, `g` through a signed letter
`L` (natural for the COPY of the codes) and a placed exchange `E` of the codes natural for both
COPYs with both unit flips:

* the exchange is a half-braid on the matrix host `End(L)` (the five-rail braid at the doubled letter,
  `paidCodeExchange_inverseEndBraid`);
* hence the transport `F_SQ (E ⊗ I) F_QS* = I ⊗ T` with `T` a placed unitary on the codes
 (`exists_paidTransportedCodeExchange_of_inverseBraid`, Lemma 13.11);
* `T = E` by the cofacial rigidity at whole finite type (Section 14): for a self exchange through the
  copied diagonal (`eq_originalSelfExchange_of_carriedCopy`, 8(c)), for a mixed one through the
  vacuum point of the first code (`eq_originalExchange_of_carriedAnchor`, 8(d)).

So `F_SQ (E ⊗ I) = (I ⊗ E) F_QS`, the half-braid.

* `probeHalfBraid_selfExchange_of_letter` (8(c) and the self pairs of 8(d)),
* `probeHalfBraid_pointedExchange_of_letter` (the mixed pairs of 8(d)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A B X : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype X] [DecidableEq X] [Nonempty X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin n → Bool}
  {t : Fin n → D.residuePalette.PortCurrent}


theorem CarrierCodeHalfBraid.appendZero {m k : ℕ} :
    Fin.append (0 : Fin m → D.residuePalette.PortCurrent) (0 : Fin k → D.residuePalette.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j
open CarrierCodeHalfBraid

/-- The placed exchange of two zero-current codes as a paid map between their two tensor cuts. -/
def paidExchange {Q : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u 0 A} {S : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding v 0 B}
    (E : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding u v Q.chart S.chart) :
    (Q.tensor S).PaidMap (S.tensor Q) E.exchange where
  placed := E.placement.castWordsAndCurrents rfl rfl (appendZero D).symm (appendZero D).symm
  scale := Units.mk0 _ E.scaleLive
  read := by
    rw [table_castWordsAndCurrents, E.read]
    congr 1
    change D.presentation.field.complexEmbedding E.scale = D.presentation.field.complexEmbedding E.scale * (((S.gauge * Q.gauge) / (Q.gauge * S.gauge) : ℂˣ) : ℂ)
    rw [mul_comm S.gauge Q.gauge, div_self', Units.val_one, mul_one]

/-- The placed COPY of a probe placement of a code, as a paid map on its occupied cut. -/
def paidProbeCopy {Q : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u 0 A} (code : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side u Q.chart)
    (gauge : Q.gauge = 1) : Q.PaidMap (Q.tensor Q) (coordinateCopy (C := A)) where
  placed := code.copy.castWordsAndCurrents rfl rfl rfl (appendZero D).symm
  scale := Units.mk0 _ code.copyLive
  read := by
    rw [table_castWordsAndCurrents, code.copyRead]
    congr 1
    change D.presentation.field.complexEmbedding code.copyScale = D.presentation.field.complexEmbedding code.copyScale * (((Q.gauge * Q.gauge) / Q.gauge : ℂˣ) : ℂ)
    rw [gauge, mul_one, div_one, Units.val_one, mul_one]

variable {Q : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u 0 A} {S : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding v 0 B}
  {L : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding w t X}
  {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}

set_option maxHeartbeats 2000000 in
/-- **The self exchange is a half-braid with the passage of its code through a letter**
(Corollary 13.8, and the self pairs of 8(d)): a placed self exchange `E` of a code fixing the copied
diagonal, and a paid passage `f` of the code through a signed letter natural for the COPY of the code,
satisfy `F (E ⊗ I) = (I ⊗ E) F` for `F` the passage of the two copies of the code through the letter. -/
theorem probeHalfBraid_selfExchange_of_letter
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (F : (Q.tensor L).PaidMap (L.tensor Q) f) (blocks : CheckerboardBlockProjections f)
    (E : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding u u Q.chart Q.chart)
    (fixed : E.exchange * coordinateCopy (C := A) = coordinateCopy)
    (code : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side u Q.chart) (gauge : Q.gauge = 1)
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite) :
    ProbeHalfBraid E.exchange f f := by
  let E₀ : (Q.tensor Q).PaidMap (Q.tensor Q) E.exchange := D.paidExchange (Q := Q) (S := Q) E
  let δ : Q.PaidMap (Q.tensor Q) (coordinateCopy (C := A)) := D.paidProbeCopy (Q := Q) code gauge
  have inverse := D.paidCodeExchange_inverseEndBraid control F F E₀ blocks blocks
    E.iso E.coiso E.copyLeft E.copyRight E.units δ δ gauge gauge (finite _ _)
  obtain ⟨⟨T⟩, iso, coiso, slide⟩ := D.exists_paidTransportedCodeExchange_of_inverseBraid control F F E₀
    blocks blocks E.iso E.coiso (probeExchange_reflection E.exchange E.iso E.coiso E.copyLeft E.copyRight) inverse
  have copyPass : MatrixPassNatural f (successiveCablePassage f f) (coordinateCopy (C := A)) := by
    have cable := successiveCablePassage_unitary f f blocks.unitary.1 blocks.unitary.2
      blocks.unitary.1 blocks.unitary.2
    simpa only [Matrix.conjTranspose_conjTranspose] using
      ((matrixPassNatural_copyProduct_iff f).mpr blocks.rowProduct).adjoint cable.2 blocks.unitary.1
  have equal := T.eq_originalSelfExchange_of_carriedCopy E slide blocks iso coiso E.units
    copyPass fixed fixed code control (finite _ _)
  rw [equal] at slide
  exact (probeHalfBraid_iff_cableNatural E.exchange f f).mpr slide

set_option maxHeartbeats 2000000 in
/-- **A mixed exchange is a half-braid with the passages of its codes through a letter**
(Corollary 13.8, pairs with a point): a placed exchange `E` of two codes natural for both COPYs with
both unit flips, passing the vacuum point `root` of the first code, and paid passages `f`, `g` of the
codes through a signed letter natural for their COPYs, `f` passing the vacuum point, satisfy
`F_SQ (E ⊗ I) = (I ⊗ E) F_QS`. -/
theorem probeHalfBraid_pointedExchange_of_letter
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (F : (Q.tensor L).PaidMap (L.tensor Q) f) (G : (S.tensor L).PaidMap (L.tensor S) g)
    (blocksF : CheckerboardBlockProjections f) (blocksG : CheckerboardBlockProjections g)
    (E : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding u v Q.chart S.chart)
    (root : A) (fPoint : ∀ k, passageBlock f k root = if k = root then 1 else 0)
    (ePoint : ∀ d : B, E.exchange *ᵥ (Pi.single (root, d) 1 : A × B → ℂ) = (Pi.single (d, root) 1 : B × A → ℂ))
    (codeQ : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side u Q.chart) (gaugeQ : Q.gauge = 1)
    (codeS : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side v S.chart) (gaugeS : S.gauge = 1)
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite) :
    ProbeHalfBraid E.exchange f g := by
  let E₀ : (Q.tensor S).PaidMap (S.tensor Q) E.exchange := D.paidExchange (Q := Q) (S := S) E
  have inverse := D.paidCodeExchange_inverseEndBraid control F G E₀ blocksF blocksG
    E.iso E.coiso E.copyLeft E.copyRight E.units (D.paidProbeCopy codeQ gaugeQ) (D.paidProbeCopy codeS gaugeS)
    gaugeQ gaugeS (finite _ _)
  obtain ⟨⟨T⟩, iso, coiso, slide⟩ := D.exists_paidTransportedCodeExchange_of_inverseBraid control F G E₀
    blocksF blocksG E.iso E.coiso
    (probeExchange_reflection E.exchange E.iso E.coiso E.copyLeft E.copyRight) inverse
  have point : MatrixPassNatural unitCarrierPassage f
      (Matrix.of fun i (_ : Unit) => (Pi.single root 1 : A → ℂ) i) := by
    rw [matrixPassNatural_unitPoint_iff]
    intro k
    simp only [Matrix.of_apply, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, fPoint k]
  have equal := T.eq_originalExchange_of_carriedAnchor E slide blocksF blocksG iso coiso E.units root point
    ePoint ePoint codeQ control (finite _ _)
  rw [equal] at slide
  exact (probeHalfBraid_iff_cableNatural E.exchange f g).mpr slide

end SymPlGH.TwoSorted.FramedProductData
