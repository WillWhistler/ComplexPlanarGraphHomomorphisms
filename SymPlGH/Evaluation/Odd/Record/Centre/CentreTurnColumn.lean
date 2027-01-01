module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Codes.PinReadColumn
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned action of the centre read on a column of the range (Lemma 15.17)

Lemma 15.17 (the centre point acts on the pair word by the host product), Lemma 15.17.

`RNatCell.centreTurnAct_column`: **at a pin `t`, the combination of the turned actions `A_(t, v)` of the coordinates
with the coefficients of a column `c` of the range of a code of the cell is `a` times the same combination of the pin
blocks of the turned host action `hostTurn`**: the centre projection drops out on its range (`embR_range`, `embR_iso`,
`Codes.pinReadAct_column`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

/-- **A column of an isometry onto the range of a pin-diagonal projection is fixed at each pin.** -/
theorem col_fix_of_range {P Vk H Hc : Type} [Fintype P] [DecidableEq P] [Fintype Vk] [DecidableEq Vk] [Fintype H]
    [DecidableEq H] [Fintype Hc] [DecidableEq Hc]
    (kp : Vk ≃ H) (E : Matrix (P × H) (P × H) ℂ) (M : Matrix (P × Vk) Hc ℂ)
    (hEd : ∀ p p' h h', p ≠ p' → E (p, h) (p', h') = 0)
    (hR : M * Mᴴ = Matrix.of fun x w => E (x.1, kp x.2) (w.1, kp w.2)) (hI : Mᴴ * M = 1) (t : P) (c : Hc) (h : H) :
    ∑ v, E (t, h) (t, kp v) * M (t, v) c = M (t, kp.symm h) c := by
  have hfix : M * Mᴴ * M = M := by rw [Matrix.mul_assoc, hI, Matrix.mul_one]
  have e1 := congrFun (congrFun hfix (t, kp.symm h)) c
  rw [hR, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t] at e1
  · refine Eq.trans ?_ e1
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Matrix.of_apply, Equiv.apply_symm_apply]
  · intro p _ hp
    exact Finset.sum_eq_zero fun v _ => by simp only [Matrix.of_apply, hEd t p _ _ (Ne.symm hp), zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2 Notation.BraidedY
  Notation.HostY Notation.YB Notation.CBaseY Notation.ιP

set_option maxHeartbeats 3200000 in
variable {Y} in
/-- **The turned action of the centre on a column of the range** (Lemma 15.17): at a pin `t`,
`Σ_v embR((t, v), c) A_(t, v) = a Σ_v embR((t, v), c) (hostTurn read at t on (v, ·))`. -/
theorem centreTurnAct_column {e : (HostY).obj ⟶ (HostY).obj} {mu : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj} (K : CellWordCode Y (HostY).obj e mu u) (a : ℂ)
    (t : oneSlotPt S) (c : K.codeR.H) :
    ∑ v, K.embR (t, v) c • centreTurnAct Y a e (t, v) =
      a • ∑ v, K.embR (t, v) c • (Matrix.of fun y' y => pairReadAll Y (hostTurn Y)
        (t, (cellWireLetterEquiv Y true).symm y')
        (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm
          (cellKeptEquiv Y (HostY).obj v, (cellWireLetterEquiv Y true).symm y)) : Matrix (Fin q) (Fin q) ℂ) := by
  have hw : (e ▷ cellWv Y).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ K.he
  have hG : pairReadAll Y (centreTurn Y e) =
      pairReadAll Y (hostTurn Y) * Codes.besideLetter (pairReadAll Y e) (cellAppendEquiv Y (HostY).obj (cellWv Y)) :=
    (pairReadAll_comp Y hw (hostTurn_actual Y)).trans
      (congrArg (pairReadAll Y (hostTurn Y) * ·) (pairReadAll_whiskerRight_besideLetter Y K.he))
  refine Codes.pinReadAct_column a (cellAppendEquiv Y (HostY).obj (cellWv Y)) (cellKeptEquiv Y (HostY).obj)
    (cellWireLetterEquiv Y true).symm (cellWireLetterEquiv Y true).symm
    (fun p p' h h' hp => pairReadAll_pinDiag Y K.he hp h h') hG t (fun v => K.embR (t, v) c) fun h => ?_
  exact Codes.col_fix_of_range (cellKeptEquiv Y (HostY).obj) (pairReadAll Y e) K.embR
    (fun p p' h h' hp => pairReadAll_pinDiag Y K.he hp h h') K.embR_range K.embR_iso t c h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
