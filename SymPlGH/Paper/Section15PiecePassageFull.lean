module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive

/-!
# Lemma 15.73 ((T0) passing a piece) at the family of Lemma 15.67(a)

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, for an object `X` of grade zero (its bundle `B`, with
the numbered bundle `X^♮ = 𝒩 ⊗ X̲`) and a piece `Y` (the range of the projection `G` of the label `x`):

* `lemma_15_73_full`: **Lemma 15.73**: (T0a) the passage of the lift of `X` through the doubled wire restricts to a
  unitary `R_{X,Y} : X^♮ ⊗_𝒩 Y → Y ⊗_𝒩 X^♮` that commutes with the two actions of `𝒩` and with the lifted maps;
  (T0b) tensoring with a piece cut by a central projection below one of its end projections is faithful on the maps
  of bimodules cut by that projection.

Paper: Lemma 15.73.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Even.Record
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

/-- **Lemma 15.73** ((T0) passing a piece), at the family of Lemma 15.67(a) with one numbering `𝒩` adjoined. For every
object `X` of grade zero (with its bundle `B`) and every piece `Y` (the range of the projection `G` of a label `x`):
(T0a) the passage `R_{X,Y}` of the lift `X^♮` through the doubled wire, restricted to `X^♮ ⊗_𝒩 Y`, is a unitary
from `X^♮ ⊗_𝒩 Y` onto `Y ⊗_𝒩 X^♮` (`R^* R` and `R R^*` the two projections, `R` vanishing off them), it commutes
with the left and the right action of `𝒩`, and `R_{X',Y} (f^♮ ⊗ 1) = (1 ⊗ f^♮) R_{X,Y}` for every map `f` of `𝔉₀`
from `X` to `X'` with its lift `f^♮`; (T0b) for a central projection `z` below the right end projection `sp` of the
piece and a map `f` of bimodules on a numbered carrier with `z f = f`, `1_Y ⊗_𝒩 f = 0` forces `f = 0`; and for `z`
below the left end projection `sp′` and `f z = f`, `f ⊗_𝒩 1_Y = 0` forces `f = 0`. -/
theorem lemma_15_73_full {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) :
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) (x : Cs.X pieceSort),
      ((piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ * piecePass M xfer roots conj keep positive d lxfer hpc R B x = liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x ∧
        piecePass M xfer roots conj keep positive d lxfer hpc R B x * (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ = pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x) ∧
      (pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x * piecePass M xfer roots conj keep positive d lxfer hpc R B x = piecePass M xfer roots conj keep positive d lxfer hpc R B x ∧
        piecePass M xfer roots conj keep positive d lxfer hpc R B x * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x = piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
      (∀ z : Fin k → ℂ, piecePass M xfer roots conj keep positive d lxfer hpc R B x * liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z =
        (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)) * piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
      (∀ z : Fin k → ℂ, piecePass M xfer roots conj keep positive d lxfer hpc R B x * afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B) (numRight M xfer roots conj keep positive d lxfer hpc R z) =
        afterDoubled M xfer roots conj keep positive d lxfer hpc R (bundleRightAct M xfer roots conj keep positive d lxfer hpc R B z) * piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
      ∀ (B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc) {f : Matrix B'.X.Xo B.X.Xo ℂ}, F0Map B.X B'.X f →
        ∀ (fl : Matrix B'.L B.L ℂ), IsLiftOf B.base B'.base f fl →
          piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
              (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) ⊗ₖ (1 : Matrix DW DW ℂ)) =
            (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ fl) * piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
    (∀ (x : Cs.X pieceSort) {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U) (z : Fin k → ℂ),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z →
      regAlgProd (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) z = z →
      ∀ f : Matrix (Fin k × U) (Fin k × U) ℂ,
        (∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
          (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f) →
        (∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f) →
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix U U ℂ)) * f = f →
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix U U ℂ)) * afterDoubled M xfer roots conj keep positive d lxfer hpc R f = 0 → f = 0) ∧
    (∀ (x : Cs.X pieceSort) {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U) (z : Fin k → ℂ),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z →
      regAlgProd (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) z = z →
      ∀ f : Matrix (Fin k × U) (Fin k × U) ℂ,
        (∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
          (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f) →
        (∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f) →
        f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z = f →
        (((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
            ((1 : Matrix U U ℂ) ⊗ₖ pieceProj M xfer roots conj keep positive d lxfer hpc R x).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
            (R.carrierPass V ⊗ₖ (1 : Matrix DW DW ℂ))) * (f ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 → f = 0) := by
  refine ⟨fun B x => ⟨piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B x, piecePass_ranges M xfer roots conj keep positive d lxfer hpc R B x,
      fun z => piecePass_intertwine_left M xfer roots conj keep positive d lxfer hpc R B x z, fun z => piecePass_intertwine_right M xfer roots conj keep positive d lxfer hpc R B x z,
      fun B' f hf fl hfl => piecePass_natural M xfer roots conj keep positive d lxfer hpc R B hf fl hfl x⟩, ?_, ?_⟩
  · intro x U _ _ V z hz hzs f hfl hfr hfz h0
    have hsp := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
    refine pieceTensor_faithful_right R (pieceLabelProjections M xfer roots conj keep positive d lxfer hpc R) x V hsp f hfl hfr ?_ h0
    rw [← hfz, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hzs]
  · intro x U _ _ V z hz hzs f hfl hfr hfz h0
    have hsp := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
    refine pieceTensor_faithful_left R x V hsp f hfl hfr ?_ h0
    rw [← hfz, Matrix.mul_assoc, numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc R V, hzs]

end SymPlGH.Paper.Section15Steps
