module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCupIntertwine
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitR
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPinOrth
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCounitKills
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadPinPass
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairFrame
public import SymPlGH.Evaluation.Odd.Codes.ChartStarBlocks
public import SymPlGH.Evaluation.Odd.Chains.PtReadChartStar
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cuts of the chart `χ_(t₀)` read at the copied point pair (Lemma 15.17)

Lemma 15.17 (one position of `Z` at both ends of a letter), Lemma 15.17.

The chart `χ_(t₀)` (`cellChartPinAW`) is fixed by the position of the cell on the left of `W`, in the middle of
`W Wᵛ` and on the right of `Wᵛ` (`cellChartPinAW_posL`, `_mid`, `_posR`). Read at the points:

* `cellChartPinAW_offPin`: it vanishes off the copied point pair `t₀`;
* `cellChartPinAW_blocks_fix`: its columns at `t₀`, as matrices `V` of the two letters, satisfy `P V Qᵀ = V` for the
  blocks `P`, `Q` of the passages of `t₀` through `W` and `Wᵛ`;
* `cellWWv_blocks_cap`: the cap `W Wᵛ → 𝟙` gives `Σ_m (B^W_(m t₀))ᵀ B^(Wᵛ)_(t₀ m) = 1`;
* `cellChartPinAW_literal`: the exchanged conjugate columns pass `W Wᵛ` literally at `t₀`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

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

open scoped Notation.ExtCY_2 Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2
  Notation.YB Notation.CBaseY Notation.posY

/-! ### The cuts of `χ_(t₀)` as bimodule maps -/

/-! ### The cuts of `χ_(t₀)` as maps of words -/

private theorem mul_mul_eq_self_of_eq_one {l m : Type} [Fintype l] [Fintype m] [DecidableEq l]
    [DecidableEq m] {a : Matrix l l ℂ} {M : Matrix l m ℂ} {b : Matrix m m ℂ} (ha : a = 1) (hb : b = 1) :
    a * M * b = M := by
  subst ha hb; rw [Matrix.one_mul, Matrix.mul_one]

/-! ### The cuts of `χ_(t₀)` read at the points -/

/-- The block of the passage of the copied point pair through `W`, from `t₀` to `m`. -/
abbrev blockW (m : oneSlotPt S) : Matrix (Fin q × Unit) (Fin q × Unit) ℂ :=
  passageBlock (cellPairPassMat Y (cellW Y)) m (cellPairPt S)

/-- The block of the passage through `Wᵛ` from `m` to `t₀`. -/
abbrev blockWv (m : oneSlotPt S) : Matrix (Fin q × Unit) (Fin q × Unit) ℂ :=
  passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) m

/-- The pin blocks on `Wᵛ` are self-adjoint. -/
theorem blockWv_herm (m : oneSlotPt S) : (Y.blockWv m)ᴴ = Y.blockWv m :=
  ((cellPairPassMat_checkerboard Y (cellWv Y)).hermitian (cellPairPt S) m).eq

/-- **The block of the passage through `W Wᵛ` at `t₀`** is `Σ_m P_m ⊗ Q_m`. -/
theorem cellPassWWv_apply (X₁ X₂ Y₁ Y₂ : Fin q × Unit) :
    cellPairPassMat Y (cellW Y ⊗ cellWv Y) ((cellPtRead Y).pt (cellW Y) (cellWv Y) X₁ X₂, cellPairPt S)
      (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) Y₁ Y₂) =
      ∑ m, Y.blockW m X₁ Y₁ * Y.blockWv m X₂ Y₂ := by
  rw [cellPairPassMat_tensor]
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, PtRead.pt]
  change (successiveCarrierPassage (cellPairPassMat Y (cellW Y)) (cellPairPassMat Y (cellWv Y)))
    (((cellAppendEquiv Y (cellW Y) (cellWv Y)) ((cellAppendEquiv Y (cellW Y) (cellWv Y)).symm (X₁, X₂))),
      cellPairPt S) (cellPairPt S, (cellAppendEquiv Y (cellW Y) (cellWv Y))
        ((cellAppendEquiv Y (cellW Y) (cellWv Y)).symm (Y₁, Y₂))) = _
  simp only [Equiv.apply_symm_apply]
  exact SymPlGH.Evaluation.Odd.Codes.FrameChain.passageBlock_successiveCarrier_apply _ _ _ _ _ _ _ _

/-- **The cap `W Wᵛ → 𝟙` forces dual blocks**: `Σ_m P_mᵀ Q_m = 1` (the cap passes the points literally). -/
theorem cellWWv_blocks_cap : ∑ m, (Y.blockW m)ᵀ * Y.blockWv m = 1 := by
  have hcap : (cellCapW Y).hom ∈ (EActY).actual := (ExtCY).cap_actual
  have hs := pairReadAll_samePin Y hcap (cellPairPt S) (cellPairPt S)
  rw [cellPairPassMat_unit] at hs
  erw [SymPlGH.CopyPartition.coordinateCodeExchange_block] at hs
  simp only [ite_true, Matrix.one_mul] at hs
  have hc : ∀ Y₁ Y₂ : Fin q × Unit, pairReadAll Y (cellCapW Y) (cellPairPt S, ())
      (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) Y₁ Y₂) = if Y₁ = Y₂ then 1 else 0 := by
    rintro ⟨y, ⟨⟩⟩ ⟨y', ⟨⟩⟩
    exact (pairReadAll_cellCapW Y (cellPairPt S) (cellPairPt S) y y').trans (by simp)
  ext Y₁ Y₂
  have e := congrFun (congrFun hs ()) ((cellPtRead Y).pt (cellW Y) (cellWv Y) Y₁ Y₂)
  have hl : Y.pinBlockRead (cellCapW Y) (cellPairPt S) () ((cellPtRead Y).pt (cellW Y) (cellWv Y) Y₁ Y₂) =
      if Y₁ = Y₂ then 1 else 0 := hc Y₁ Y₂
  have hB : ∀ a b : Fin q × Unit, passageBlock (cellPairPassMat Y (cellW Y ⊗ cellWv Y)) (cellPairPt S)
      (cellPairPt S) ((cellPtRead Y).pt (cellW Y) (cellWv Y) a b) ((cellPtRead Y).pt (cellW Y) (cellWv Y) Y₁ Y₂) =
        ∑ m, Y.blockW m a Y₁ * Y.blockWv m b Y₂ := fun a b => Y.cellPassWWv_apply a b Y₁ Y₂
  have hr : (Y.pinBlockRead (cellCapW Y) (cellPairPt S) * passageBlock (cellPairPassMat Y (cellW Y ⊗ cellWv Y))
      (cellPairPt S) (cellPairPt S)) () ((cellPtRead Y).pt (cellW Y) (cellWv Y) Y₁ Y₂) =
        ∑ a : Fin q × Unit, ∑ m, Y.blockW m a Y₁ * Y.blockWv m a Y₂ := by
    have hc' : ∀ (a : Fin q × Unit) (b : (cellPtRead Y).ι (cellWv Y)),
        Y.pinBlockRead (cellCapW Y) (cellPairPt S) () ((cellPtRead Y).pt (cellW Y) (cellWv Y) a b) =
          if a = b then 1 else 0 := fun a b => hc a b
    have hB' : ∀ (a : Fin q × Unit) (b : (cellPtRead Y).ι (cellWv Y)),
        passageBlock (cellPairPassMat Y (cellW Y ⊗ cellWv Y)) (cellPairPt S) (cellPairPt S)
          ((cellPtRead Y).pt (cellW Y) (cellWv Y) a b) ((cellPtRead Y).pt (cellW Y) (cellWv Y) Y₁ Y₂) =
            ∑ m, Y.blockW m a Y₁ * Y.blockWv m b Y₂ := fun a b => hB a b
    rw [Matrix.mul_apply]
    erw [(cellPtRead Y).sum_tens (cellW Y) (cellWv Y)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_eq_single (α := (cellPtRead Y).ι (cellWv Y)) a (fun b hb => by
      rw [hc' a b, ite_eq_right_iff.mpr (fun h => absurd h.symm hb), zero_mul])]
    rw [hc' a a, hB' a a]
    simp
  rw [Matrix.one_apply, ← hl, e, hr, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The blocks of the passage through `W` at `t₀` are the transposes of those through `Wᵛ`. -/
theorem blockW_eq_transpose (m : oneSlotPt S) : Y.blockW m = (Y.blockWv m)ᵀ := by
  have h := SymPlGH.Evaluation.Odd.Codes.passageBlock_transpose_of_cap (cellPairPassMat_checkerboard Y (cellW Y))
    (cellPairPassMat_checkerboard Y (cellWv Y)) (cellPairPt S) Y.cellWWv_blocks_cap m
  exact (Matrix.transpose_transpose (Y.blockW m)).symm.trans (congrArg Matrix.transpose h)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
