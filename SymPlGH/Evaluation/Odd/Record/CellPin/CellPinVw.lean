module

public import SymPlGH.Evaluation.Odd.Structure.ShoreWirePin
public import SymPlGH.Evaluation.Odd.Structure.OuterPinPower
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinSortedRule
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The partial isometry of the D points into the wires (Lemma 15.17)

Lemma 15.17 (A is an actual supported object in a word of `F_(K′)(V)` and its dual extended by
zero on its ambient word through the isometric inclusion), Section 15.

At the cell, for coordinates `Cd` of the new codes, the points of positive rank (the D points) enter the word through
the wire pin `wirePin : pins → V ⊗ Vᵛ` of each D point, beside the cell word of the new points; a projection `D₀` on
the pins and the cell word (the merged probe ranges) cuts the isometry to a partial isometry:

* `pinWord p`: the word `(V Vᵛ)^p`; `pinWordEquiv`: its coordinates are the `p`-th power of `Fin q × Fin q`;
* `dPinEquiv`: the `p_D`-th power of the pins is the functions from the D points to the pins;
* `cellPinWord`: the word `a = (V Vᵛ)^(p_D) ⊗ (cell word of the new points)`;
* `cellVw D₀`: **`Vw = (⊗ wirePin ⊗ 1) D₀`**; `cellVw_adj_mul`: `Vwᴴ Vw = D₀` for a self-adjoint idempotent `D₀`;
  `cellVw_partial`: `Vw Vwᴴ Vw = Vw`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {A B T : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords}

open scoped Notation.YB Notation.CBaseY Notation.LObjY Notation.PcY Notation.FObjY_cellPin Notation.CTY

/-- **The word `(V Vᵛ)^p`** of `p` pairs of wires. -/
def pinWord : ℕ → Word (ShoreCharged ⊕ Bool)
  | 0 => .empty
  | p + 1 => .tensor (.tensor (.letter (.inl .V)) (.letter (.inl .Vd))) (pinWord p)

/-- The coordinates of `(V Vᵛ)^p` are the `p`-th power of `Fin q × Fin q`. -/
def pinWordEquiv : ∀ p, Fine.wordTy (YB) (pinWord p) ≃ powTy (Fin q × Fin q) p
  | 0 => Equiv.refl Unit
  | p + 1 => (Equiv.refl (Fin q × Fin q)).prodCongr (pinWordEquiv p)

/-- **The `p_D`-th power of the pins is the functions from the D points to the pins.** -/
def dPinEquiv : powTy (S.outer.X false × S.outer.X true) (Fintype.card {a // ¬ Cd.RankZero a}) ≃
    ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true) :=
  (pinPowEquiv S.outer _).trans (sortedTailEquiv S.outer Cd.RankZero)

variable (Sw : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.NCW

set_option hygiene false in
local notation "TAY" => Fine.wordTy (YB) (NCW)

set_option hygiene false in
local notation "AD" => ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true) × (TAY)

/-- The wire pins of all the D points, on the coordinates of `(V Vᵛ)^(p_D)` and the functions to the pins. -/
abbrev dPinPow : Matrix (Fine.wordTy (YB) (pinWord (Fintype.card {a // ¬ Cd.RankZero a})))
    ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true) ℂ :=
  (kronPow Y.M.wirePin (Fintype.card {a // ¬ Cd.RankZero a})).submatrix (pinWordEquiv Y _) (dPinEquiv (Cd := Cd)).symm

/-- The pin power of the D points is an isometry. -/
theorem dPinPow_iso : (dPinPow Y (Cd := Cd))ᴴ * dPinPow Y (Cd := Cd) = 1 := by
  unfold dPinPow
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (pinWordEquiv Y _),
    kronPow_iso Y.M.wirePin_iso, Matrix.submatrix_one_equiv]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
