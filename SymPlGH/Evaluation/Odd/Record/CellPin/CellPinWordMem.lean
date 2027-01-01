module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinVw
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairsRule
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreWirePinMem
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPinSplitMem
public import SymPlGH.Evaluation.Odd.Record.PinPowPoints
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The merged lift carried by the pins of the D points is a member at the word of the pins (Lemma 15.17)

The proof of Lemma 15.17 (after forgetting to K′, A is an actual supported object in a word of `F_(K′)(V)` and its
dual, extended by zero on its ambient word through the isometric inclusion), Section 15 (the pins of the pairs in the
wire and its dual), Lemma 15.17.

At the cell, for coordinates `Cd` of the new codes with the D points (rank `> 0`) last:

* `wirePinRaw_pairMem`: the raw pin is a scaled member from the chart of a pair to the word `V ⊗ Vᵛ`;
* `pinPowRaw_mem`: **the `p`-th power of the raw pin is a scaled member** from the chart of `p` pairs to `(V Vᵛ)^p`;
* `wirePin_eq_smul`: the normalized pin is a nonzero multiple of the raw pin;
* `dPinPow_points_mem`: **the pins of the D points `dPinPow`, read on the points of the pairs, are a scaled member**;
* `cellPin_raw_mem`: **the map merged at the bundle pairs `cB` of a member `X` of the frame with all the pairs,
  with the points of the D points carried into the pins by `Vw = (dPinPow ⊗ 1) Dm` (`Dm` a self-adjoint idempotent
  supporting `X` there), is zero or a nonzero multiple of a bank member at `(V Vᵛ)^(p_D) ⊗ a ⊗ b`** (the premise
  `hM` of the rule at the word of the pins).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Odd SymPlGH.Record.Direct
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.YB Notation.DbY Notation.BBY

set_option hygiene false in
local notation "w0" => (Word.tensor (.letter (.inl ShoreCharged.V)) (.letter (.inl ShoreCharged.Vd)) :
  Word (ShoreCharged ⊕ Bool))

/-- **The raw pin is a scaled member** from the chart of a pair to the word `V ⊗ Vᵛ` (`wirePinRaw_mem`). -/
theorem wirePinRaw_pairMem : Y.M.wirePinRaw ∈ (Lp).ScaledMem (DbY).pairShores ((DbY).palShores w0)
    (DbY).pairCurrents ((DbY).palCurrents w0) (DbY).pairChart ((DbY).palChart w0) := by
  obtain ⟨c, hc, h⟩ := wirePinRaw_mem Y.M Y.xfer Y.conj Y.keep Y.roots Y.positive
  have h' : Y.M.wirePinRaw ∈ (Lp).ScaledMem _ _ _ _ _ _ := ⟨c, hc, h⟩
  have r := ResiduePalette.scaledMem_recastCuts h' rfl rfl (shores_tensor _ _) rfl (currents_tensor _ _) rfl
    (Equiv.refl _) (Equiv.refl _) rfl rfl
  exact r

/-- The coordinates of `(V Vᵛ)^p`, the labels of `p` pairs read as their points. -/
abbrev pinPowRaw (p : ℕ) : Matrix (Fine.wordTy (YB) (pinWord p)) (Fin p → S.outer.X false × S.outer.X true) ℂ :=
  (kronPow Y.M.wirePinRaw p).submatrix (pinWordEquiv Y p) (pinPowPoints S.outer p).symm

/-- The pin power points of a tuple of length `p + 1`. -/
theorem pinPowPoints_symm_succ (p : ℕ) (f : Fin (p + 1) → S.outer.X false × S.outer.X true) :
    (pinPowPoints S.outer (p + 1)).symm f =
      (show powTy (S.outer.X false × S.outer.X true) (p + 1) from
        (f 0, (pinPowPoints S.outer p).symm (Fin.tail f))) := by
  rw [Equiv.symm_apply_eq]
  refine Eq.symm ((pinPowPoints_succ S.outer p (f 0) _).trans ?_)
  rw [Equiv.apply_symm_apply, Fin.cons_self_tail]

/-- **The `p`-th power of the raw pin is a scaled member** from the chart of `p` pairs to `(V Vᵛ)^p`. -/
theorem pinPowRaw_mem : ∀ p, pinPowRaw Y p ∈ (Lp).ScaledMem ((DbY).pairsShores p) ((DbY).palShores (pinWord p))
    ((DbY).pairsCurrents p) ((DbY).palCurrents (pinWord p)) ((DbY).pairsChart p) ((DbY).palChart (pinWord p))
  | 0 => by
    have h := ResiduePalette.scaledMem_recastCuts (ResiduePalette.scaledMem_of_mem (DbY).emptyWire) rfl rfl rfl rfl
      rfl rfl (Fine.PaletteFrameData.pairsNilEquiv S.outer) (Equiv.refl Unit) rfl rfl
    have e : pinPowRaw Y 0 = (1 : Matrix Unit Unit ℂ).submatrix (Equiv.refl Unit)
        (Fine.PaletteFrameData.pairsNilEquiv S.outer) := by
      refine Matrix.ext fun a b => ?_
      change (1 : Matrix Unit Unit ℂ) (pinWordEquiv Y 0 a) ((pinPowPoints S.outer 0).symm b) = _
      rfl
    rw [e]
    exact h
  | p + 1 => by
    have par := ResiduePalette.scaledMem_parallel (wirePinRaw_pairMem Y) (pinPowRaw_mem p)
    have r := ResiduePalette.scaledMem_recastCuts par rfl rfl rfl rfl rfl rfl
      (Fin.consEquiv fun _ : Fin (p + 1) => S.outer.X false × S.outer.X true).symm (Equiv.refl _) rfl rfl
    have e : pinPowRaw Y (p + 1) = (Y.M.wirePinRaw ⊗ₖ pinPowRaw Y p).submatrix (Equiv.refl _)
        (Fin.consEquiv fun _ : Fin (p + 1) => S.outer.X false × S.outer.X true).symm := by
      refine Matrix.ext fun y f => ?_
      change kronPow Y.M.wirePinRaw (p + 1) (pinWordEquiv Y (p + 1) y) ((pinPowPoints S.outer (p + 1)).symm f) = _
      rw [pinPowPoints_symm_succ]
      rfl
    rw [e]
    exact r

/-- **The normalized pin is a nonzero multiple of the raw pin**: every pin vector has the squared norm
`|S| |T| / q` (`wirePin_normSq`). -/
theorem wirePin_eq_smul : ∃ t : ℂ, t ≠ 0 ∧ Y.M.wirePin = t • Y.M.wirePinRaw := by
  set r : ℝ := (pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ with hr
  have hS : (0 : ℝ) < pair.rightSupport.card := by
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
    exact_mod_cast Finset.card_pos.mpr ⟨x.1, x.2⟩
  have hT : (0 : ℝ) < pair.leftSupport.card := by
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.leftSupport)
    exact_mod_cast Finset.card_pos.mpr ⟨x.1, x.2⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Y.positive
  have hr0 : 0 < r := by positivity
  have hn : ∀ c, pinNormSq Y.M.L1 false true S.charts.left.referenceClass S.charts.right.referenceClass c = r := by
    intro c
    apply Complex.ofReal_injective
    rw [OddSupportPair.ShoreMatrices.wirePin_normSq Y.M c, hr]
    push_cast
    ring
  refine ⟨(((Real.sqrt r)⁻¹ : ℝ) : ℂ), ?_, ?_⟩
  · exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr hr0).ne'
  · ext y c
    change (pinCurryRaw Y.M.L1 false true S.charts.left.referenceClass S.charts.right.referenceClass *
      Matrix.diagonal (pinScale Y.M.L1 false true S.charts.left.referenceClass S.charts.right.referenceClass)) y c = _
    rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
    unfold pinScale
    rw [hn c]

/-- The `p`-th Kronecker power of `t • M` is `t ^ p` times the `p`-th Kronecker power of `M`. -/
theorem kronPow_smul_pow {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] (t : ℂ)
    (M : Matrix W' W ℂ) : ∀ p, kronPow (t • M) p = t ^ p • kronPow M p
  | 0 => by
    change (1 : Matrix Unit Unit ℂ) = t ^ 0 • (1 : Matrix Unit Unit ℂ)
    rw [pow_zero, one_smul]
  | p + 1 => by
    change (t • M) ⊗ₖ kronPow (t • M) p = t ^ (p + 1) • (M ⊗ₖ kronPow M p)
    rw [kronPow_smul_pow t M p, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, pow_succ, mul_comm]

variable (N : FrobNewCodes S) {Cd : N.family.Coords}

/-- The points of the D points, as the points of `p_D` numbered pairs. -/
abbrev dPinPoints : ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true) ≃
    (Fin (Fintype.card {a // ¬ Cd.RankZero a}) → S.outer.X false × S.outer.X true) :=
  (sortedTailEquiv S.outer Cd.RankZero).symm.trans (pairsTupEquiv S.outer _)

/-- **The pins of the D points, read on the points of the numbered pairs, are a scaled member** from the chart of the
pairs to the word of the pins. -/
theorem dPinPow_points_mem : (dPinPow Y (Cd := Cd)).submatrix id (dPinPoints N (Cd := Cd)).symm ∈
    (Lp).ScaledMem ((DbY).pairsShores (Fintype.card {a // ¬ Cd.RankZero a}))
      ((DbY).palShores (pinWord (Fintype.card {a // ¬ Cd.RankZero a})))
      ((DbY).pairsCurrents (Fintype.card {a // ¬ Cd.RankZero a}))
      ((DbY).palCurrents (pinWord (Fintype.card {a // ¬ Cd.RankZero a})))
      ((DbY).pairsChart (Fintype.card {a // ¬ Cd.RankZero a}))
      ((DbY).palChart (pinWord (Fintype.card {a // ¬ Cd.RankZero a}))) := by
  obtain ⟨t, ht, e⟩ := wirePin_eq_smul Y
  have h := ResiduePalette.scaledMem_smul (pinPowRaw_mem Y (Fintype.card {a // ¬ Cd.RankZero a}))
    (pow_ne_zero (Fintype.card {a // ¬ Cd.RankZero a}) ht)
  have e2 : (dPinPow Y (Cd := Cd)).submatrix id (dPinPoints N (Cd := Cd)).symm =
      t ^ Fintype.card {a // ¬ Cd.RankZero a} • pinPowRaw Y (Fintype.card {a // ¬ Cd.RankZero a}) := by
    refine Matrix.ext fun y f => ?_
    change kronPow Y.M.wirePin _ (pinWordEquiv Y _ y) ((dPinEquiv (Cd := Cd)).symm ((dPinPoints N (Cd := Cd)).symm f)) =
      (t ^ _ • pinPowRaw Y _) y f
    rw [e, kronPow_smul_pow]
    have hf : (dPinEquiv (Cd := Cd)).symm ((dPinPoints N (Cd := Cd)).symm f) = (pinPowPoints S.outer _).symm f := by
      simp only [dPinEquiv, dPinPoints, pinPowPoints, Equiv.symm_trans_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply]
    rw [hf]
    rfl
  rw [e2]
  exact h

set_option hygiene false in
local notation "KJ" => adjoinedSort S.outer Y.O (Fintype.card (Σ t, Cd.X (Sum.inr t)))

open scoped Notation.KB

set_option hygiene false in
local notation "DLp" => ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true)

include Y in
/-- **The map merged at the bundle pairs of a member of the frame with all the pairs, with the D points carried into
their pins by `Vw = (dPinPow ⊗ 1) Dm`, is zero or a nonzero multiple of a bank member** at `(V Vᵛ)^(p_D) ⊗ a ⊗ b`
(Lemma 15.17): `Dm` is a self-adjoint idempotent supporting the sorted map on both sides
(`hXDl`, `hXDr`), so the map is carried by the pins alone (`isoWordConj_cut`); the points of the D points are moved
into the word and carried there by the pins, a scaled member (`pinSplit_mem`, `dPinPow_points_mem`), and the merge at
the bundle pairs is `cellPairs_raw_mem`. The old tuple beside the pairs is a member onto every frame with pairs
(`hA`, met by `CodeRanges.adjoinedTup_symm_bank`). -/
theorem cellPin_raw_mem
    (hA : ∀ n, ofEquiv (adjoinedTupEquiv S.outer Y.O n).symm ∈ (Lp).currentCodeMapBank
      (Fin.append ((DbY).frameShores Y.O.sort) ((DbY).pairsShores n)) ((DbY).frameShores (adjoinedSort S.outer Y.O n))
      (Fin.append ((DbY).frameCurrents Y.O.sort) ((DbY).pairsCurrents n))
      ((DbY).frameCurrents (adjoinedSort S.outer Y.O n))
      (orderedProductChart ((DbY).frameChart Y.O.sort) ((DbY).pairsChart n))
      ((DbY).frameChart (adjoinedSort S.outer Y.O n)))
    {aw bw : Word (ShoreCharged ⊕ Bool)}
    (X : Matrix ((S.outer.Tup (KJ) × Fine.wordTy (YB) aw) × Fine.wordTy (YB) bw)
      ((S.outer.Tup (KJ) × Fine.wordTy (YB) aw) × Fine.wordTy (YB) bw) ℂ)
    (hX : X.submatrix (tensorRegroup (KJ) (Equiv.refl (Fine.wordTy (YB) bw)))
        (tensorRegroup (KJ) (Equiv.refl (Fine.wordTy (YB) bw))) ∈ (DbY).mem (KJ) (.tensor aw bw) (.tensor aw bw))
    (Dm : Matrix ((DLp) × Fine.wordTy (YB) aw) ((DLp) × Fine.wordTy (YB) aw) ℂ) (hDs : Dmᴴ = Dm)
    (hDD : Dm * Dm = Dm)
    (hXDl : (((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
        (((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) aw) (Fine.wordTy (YB) aw) ℂ)) * Dm)ᴴ *
          ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) aw) (Fine.wordTy (YB) aw) ℂ)) * Dm))) ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) bw) (Fine.wordTy (YB) bw) ℂ)) *
        X.submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw))
          (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw)) =
      X.submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw))
          (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw)))
    (hXDr : X.submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw))
          (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw)) *
        (((1 : Matrix (S.outer.Tup (KB)) (S.outer.Tup (KB)) ℂ) ⊗ₖ
        (((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) aw) (Fine.wordTy (YB) aw) ℂ)) * Dm)ᴴ *
          ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) aw) (Fine.wordTy (YB) aw) ℂ)) * Dm))) ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) bw) (Fine.wordTy (YB) bw) ℂ)) =
      X.submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw))
          (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw)))
    (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O) :
    pairsRaw S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
        (isoWordConj ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) aw) (Fine.wordTy (YB) aw) ℂ)) * Dm)
          (X.submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw))
            (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw)))) cB = 0 ∨
      ∃ s : ℂ, s ≠ 0 ∧ s • pairsRaw S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _)
        (isoWordConj ((dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) aw) (Fine.wordTy (YB) aw) ℂ)) * Dm)
          (X.submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw))
            (sortedWordEquiv S.outer Y.O Cd.RankZero (Fine.wordTy (YB) aw) (Fine.wordTy (YB) bw)))) cB ∈
        (BBY).mem (.tensor (.tensor (pinWord (Fintype.card {a // ¬ Cd.RankZero a})) aw) bw)
          (.tensor (.tensor (pinWord (Fintype.card {a // ¬ Cd.RankZero a})) aw) bw) := by
  have hV : (dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) aw) (Fine.wordTy (YB) aw) ℂ))ᴴ *
      (dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) aw) (Fine.wordTy (YB) aw) ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, dPinPow_iso Y N,
      Matrix.one_mul, Matrix.one_kronecker_one]
  rw [isoWordConj_cut _ Dm hV hDs hDD _ hXDl hXDr, sortedWordEquiv_eq_pinSplit, Equiv.coe_trans,
    ← Matrix.submatrix_submatrix, isoWordConj_submatrix]
  have hQ := dPinPow_points_mem Y N (Cd := Cd)
  have m := pinSplit_mem S.outer Y.O (DbY) (fun h => local_adjoint C Y.conj Y.keep h) hA
    (card_sorted_add Cd.RankZero).symm X hX _ hQ
  exact cellPairs_raw_mem Y (fun h => local_adjoint C Y.conj Y.keep h) (outerCode_cross Y.xfer S.charts S.hL S.hR)
    (outerCode_comul Y.xfer S.charts Y.roots C Y.conj Y.keep) _ m cB

end RNatCell

end SymPlGH.Evaluation.Odd.Record
