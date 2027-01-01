module

public import SymPlGH.Paper.Section15PiecesPartialTrace
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlacesRight
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSuppCentral
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreRangeComm

/-!
# Lemma 15.17(b): the projection of the partial trace of a piece is central

The partial trace over the strand `Y` of an operator on `𝒩 ⊗ Y` that commutes with the left multiplications commutes
with them (`ptrR_comm_leftMulM_of_left`); that of an operator commuting with the right action of `𝒩` through the
inverse `cᴴ` of a unitary passage `c` commutes with the right multiplications, when the passage carries the cup of the
strand across, that is when its frame swap is unitary (`ptrR_comm_rightMulM_of_rightActThrough`).

The projection `Θ_x` of a label commutes with the left multiplications and with the right action through the carrier
passage of a natural action, so its partial trace `d E_x` commutes with the two actions, and for `d ≠ 0` so does
`E_x` (`ptrProj_central_of_frameSwap`). For a carrier that is its own mate the frame swap of the carrier passage is
unitary (the cups of the legs are carried across by the passage), so `E_x` is central (`ptrProj_central`).

Paper: Lemma 15.17(b); Section 15.12, Step 6 (the partial traces); Lemma 13.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Structure (rightMulM leftMulM)
open scoped Kronecker

section Generic

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- **The partial trace of a left linear map commutes with the left multiplications.** -/
theorem ptrR_comm_leftMulM_of_left (m : Matrix G (G × G) ℂ) (M : Matrix (G × Y) (G × Y) ℂ) (w : G → ℂ)
    (hM : (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)) * M = M * (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ))) :
    ptrR M * leftMulM m w = leftMulM m w * ptrR M :=
  CentreRange.ptrOpen_comm_leftMulM_of_left m M w hM

/-- **The partial trace of a map commuting with the right action through a passage commutes with the right
multiplications** (Lemma 13.19): for a unitary passage `c` that carries the cup of the strand across (its frame swap
is unitary), the partial trace over `Y` of a map on `𝒩 ⊗ Y` commuting with the right action through `cᴴ` commutes
with every right multiplication. -/
theorem ptrR_comm_rightMulM_of_rightActThrough (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (hu : cᴴ * c = 1) (hsw : frameSwap c * (frameSwap c)ᴴ = 1) (M : Matrix (G × Y) (G × Y) ℂ)
    (hM : M * rightActThrough m cᴴ = rightActThrough m cᴴ * (M ⊗ₖ (1 : Matrix G G ℂ))) (w : G → ℂ) :
    ptrR M * rightMulM m w = rightMulM m w * ptrR M :=
  CentreRange.ptrOpen_comm_rightMulM_of_right m c hu hsw M hM w

end Generic

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y] {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ}

/-- The partial trace of the projection of a label commutes with the left multiplications. -/
theorem ptrR_openedProj_comm_leftMulM (hρ : (F.code s).PlaceAction ρ) (x : C.X s) (w : Fin k → ℂ) :
    ptrR (R.openedProj s ρ x) * leftMulM R.toSlotFrame.mul w =
      leftMulM R.toSlotFrame.mul w * ptrR (R.openedProj s ρ x) := by
  refine ptrR_comm_leftMulM_of_left _ _ w ?_
  rw [R.openedProj_eq_placeReader hρ x]
  exact actionReader_comm_leftMulM _ R.toSlotFrame.mul_assoc _ _ w

/-- The partial trace of the projection of a label commutes with the right multiplications, for a natural action on
a carrier whose passage carries the cup of the strand across. -/
theorem ptrR_openedProj_comm_rightMulM (hρ : (F.code s).PlaceAction ρ) (V : F.Carrier Y)
    (hsw : frameSwap (R.carrierPass V) * (frameSwap (R.carrierPass V))ᴴ = 1)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) (x : C.X s) (w : Fin k → ℂ) :
    ptrR (R.openedProj s ρ x) * rightMulM R.toSlotFrame.mul w =
      rightMulM R.toSlotFrame.mul w * ptrR (R.openedProj s ρ x) :=
  ptrR_comm_rightMulM_of_rightActThrough _ _ (R.carrierPass_unitary V).1 hsw _ (R.openedProj_natural hρ V nat x) w

/-- **The projection of the partial trace of a label commutes with the two actions of `𝒩`** (Lemma 15.17(b)), for a
natural action on a carrier whose passage carries the cup of the strand across, and a Gram `d Π` with `d ≠ 0`. -/
theorem ptrProj_central_of_frameSwap (hρ : (F.code s).PlaceAction ρ) (V : F.Carrier Y)
    (hsw : frameSwap (R.carrierPass V) * (frameSwap (R.carrierPass V))ᴴ = 1)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) {d : ℂ} (hd : d ≠ 0)
    {Pj : Matrix (F.code s).H (F.code s).H ℂ} (hg : famGram (placeSlice ρ) = d • Pj) (x : C.X s) :
    ∀ w : Fin k → ℂ,
      R.ptrProj s Pj x x * leftMulM R.toSlotFrame.mul w = leftMulM R.toSlotFrame.mul w * R.ptrProj s Pj x x ∧
      R.ptrProj s Pj x x * rightMulM R.toSlotFrame.mul w = rightMulM R.toSlotFrame.mul w * R.ptrProj s Pj x x :=
  fun w => ⟨comm_of_smul_comm hd (R.openedProj_ptrR hρ hg x) (R.ptrR_openedProj_comm_leftMulM hρ x w),
    comm_of_smul_comm hd (R.openedProj_ptrR hρ hg x) (R.ptrR_openedProj_comm_rightMulM hρ V hsw nat x w)⟩

/-- **The projection of the partial trace of a label is central** (Lemma 15.17(b), the partial traces): for a natural
action on a carrier that is its own mate, so that the cups of the strand are carried across by the passage, and a
Gram `d Π` with `d ≠ 0`, the projection `E_x` commutes with the left and with the right multiplications of `𝒩`. -/
theorem ptrProj_central (hρ : (F.code s).PlaceAction ρ) (V : F.Carrier Y) (e : Y ≃ Y) (hm : V.MateOf V e)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) {d : ℂ} (hd : d ≠ 0)
    {Pj : Matrix (F.code s).H (F.code s).H ℂ} (hg : famGram (placeSlice ρ) = d • Pj) (x : C.X s) :
    ∀ w : Fin k → ℂ,
      R.ptrProj s Pj x x * leftMulM R.toSlotFrame.mul w = leftMulM R.toSlotFrame.mul w * R.ptrProj s Pj x x ∧
      R.ptrProj s Pj x x * rightMulM R.toSlotFrame.mul w = rightMulM R.toSlotFrame.mul w * R.ptrProj s Pj x x :=
  R.ptrProj_central_of_frameSwap hρ V (frameSwap_carrierPass_unitary R V e hm) nat hd hg x

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes
