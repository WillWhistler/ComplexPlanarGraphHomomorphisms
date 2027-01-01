module

public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace
public import SymPlGH.Evaluation.Odd.Structure.MagicOutPoint
public import SymPlGH.Evaluation.Odd.Structure.OuterEnd
public import SymPlGH.Core.CopyExchangeProjection

@[expose] public section

attribute [local simp] Function.swap

/-!
# The image of `A_L` in `End V` and the actions of the positions on it (Theorem 44.3 and Lemma 15.16)

Theorem 44.3 (the inclusions of `N = F(A_L)` into `W Wᵛ = End_K(W)` and `Wᵛ W` by the left actions; the right
multiplication by an own position preserves the image of the algebra; an opposite position has the rank fraction `1/h`
in every block, Lemma 15.16); Theorem 15.11.

In `End V = V ⊗ Vᵛ` (and `End Vᵛ = Vᵛ ⊗ V`) the image of `A_L` by its pointwise action is the span of the `e_a ⊗ e_a`:
the range of the coordinate copy `Δ`, with the projection `Δ Δ^* = pairProjection`.

* `reassocKron G`: `G ⊗ 1` reassociated to `Fin r × (Y × Y)`, the form of the middle action of a position
  (`OuterOpening.position_middle`); `reassocKron_comm_pair`: if `G` is diagonal in the second factor it commutes with
  `1 ⊗ Δ Δ^*`; `reassocKron_exp_pair`: if the diagonal of `G` in the second factor is `c δ`, then
  `(1 ⊗ Δ Δ^*) (G ⊗ 1) (1 ⊗ Δ Δ^*) = c (1 ⊗ Δ Δ^*)`;
* `OpenedCarrierData.rightW_sum_kron`: the corner right action of a decomposed right action;
* `OuterOpening.rightW_position`: the corner right action of a position on an opened carrier,
  `Σ_x (Vᴴ R_K(γ e_x) V) ⊗ (B_(p←x))^*`; `OuterOpening.sum_corner_rightMulM`: the compressed right multiplications
  by the images of the points of one code at one slot of its sort sum to one;
* `ShoreMatrices.Lv_leftBlock_out`, `Lv_rightBlock_out_diag`: on `Vᵛ`, the blocks of `O_L` into its point are the outer
  class projections (Theorem 15.11) and those of `O_R` into its point have the diagonal `|S| / q` (Section 44);
* `ShoreMatrices.AL_diagL`, `AL_diagR`: the coordinate copy `A_L → V ⊗ Vᵛ` and `A_L → Vᵛ ⊗ V` is natural for both outer
  codes (Theorem 15.11, the coproducts of the charge objects at grades adding to zero).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

section PairMatrices

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

/-- `G ⊗ 1` reassociated to `I × (Y × Y)`. -/
abbrev reassocKron (G : Matrix (I × Y) (I × Y) ℂ) : Matrix (I × (Y × Y)) (I × (Y × Y)) ℂ :=
  (G ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc I Y Y).symm (Equiv.prodAssoc I Y Y).symm

/-- The entry of the reassociated Kronecker product `G ⊗ 1` at `(i, (y, z))` and `(i', (y', z'))`
    is `G (i, y) (i', y')` if `z = z'` and zero otherwise. -/
theorem reassocKron_apply (G : Matrix (I × Y) (I × Y) ℂ) (i : I) (y z : Y) (i' : I) (y' z' : Y) :
    reassocKron G (i, (y, z)) (i', (y', z')) = G (i, y) (i', y') * (if z = z' then 1 else 0) := by
  simp [reassocKron, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- `1 ⊗ Δ Δ^*` is the diagonal projection onto the pairs `(y, y)`. -/
theorem one_kron_pairProjection :
    (1 : Matrix I I ℂ) ⊗ₖ pairProjection (C := Y) =
      Matrix.diagonal fun a : I × (Y × Y) => if a.2.1 = a.2.2 then 1 else 0 := by
  rw [pairProjection, ← Matrix.diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  funext a
  simp

/-- **A right action diagonal in the second factor commutes with the projection onto the image of `A_L`.** -/
theorem reassocKron_comm_pair (G : Matrix (I × Y) (I × Y) ℂ)
    (hG : ∀ i y i' y', y ≠ y' → G (i, y) (i', y') = 0) :
    ((1 : Matrix I I ℂ) ⊗ₖ pairProjection (C := Y)) * reassocKron G =
      reassocKron G * ((1 : Matrix I I ℂ) ⊗ₖ pairProjection (C := Y)) := by
  rw [one_kron_pairProjection]
  ext ⟨i, y, z⟩ ⟨i', y', z'⟩
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, reassocKron_apply]
  by_cases hy : y = y'
  · subst hy
    by_cases hz : z = z'
    · subst hz; ring
    · simp [hz]
  · simp [hG i y i' y' hy]

/-- **A right action with constant diagonal in the second factor has a constant expectation on the image of `A_L`.** -/
theorem reassocKron_exp_pair (G : Matrix (I × Y) (I × Y) ℂ) (c : ℂ)
    (hG : ∀ i i' y, G (i, y) (i', y) = if i = i' then c else 0) :
    ((1 : Matrix I I ℂ) ⊗ₖ pairProjection (C := Y)) * reassocKron G *
        ((1 : Matrix I I ℂ) ⊗ₖ pairProjection (C := Y)) =
      c • ((1 : Matrix I I ℂ) ⊗ₖ pairProjection (C := Y)) := by
  rw [one_kron_pairProjection]
  ext ⟨i, y, z⟩ ⟨i', y', z'⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Prod.mk.injEq]
  rw [reassocKron_apply]
  by_cases hyz : y = z
  · subst hyz
    by_cases hyz' : y' = z'
    · subst hyz'
      by_cases hy : y = y'
      · subst hy
        rw [hG]
        by_cases hi : i = i' <;> simp [hi]
      · simp [hy]
    · simp only [hyz', ite_false, mul_zero]
      split_ifs with h
      · exact absurd (h.2.1 ▸ h.2.2) hyz'
      · rw [mul_zero]
  · simp [hyz]

end PairMatrices

namespace Fine.OpenedCarrierData

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

/-- **The corner right action of a decomposed right action**: if `r(T) = Σ_x A_x ⊗ B_x` on `K ⊗ Y`, then
`r_W(T) = Σ_x (Vᴴ A_x V) ⊗ B_x`. -/
theorem rightW_sum_kron (D : OpenedCarrierData laws std hV hp) {ι : Type} [Fintype ι] {T : Matrix X X ℂ}
    (A : ι → Matrix X X ℂ) (B : ι → Matrix D.Y D.Y ℂ) (h : openedRight m η D.c T = ∑ x, A x ⊗ₖ B x) :
    D.rightW T = ∑ x, (Vᴴ * A x * V) ⊗ₖ B x := by
  unfold rightW
  rw [W_adj, h, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [W]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end Fine.OpenedCarrierData

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ}

/-- **The corner right action of a position on an opened carrier** (Lemma 13.19, compressed to the component):
`r_W(γ_j(x₀)) = Σ_x (Vᴴ R_K(γ_j e_x) V) ⊗ (B_(x₀ ← x))^*`. -/
theorem rightW_position_at {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (pass : CPass O.res V P) {s : σ} (x₀ : F.X s)
    (j : Fin (F.slotCount O.sort s)) :
    (carrierData O.res P hV hp pass).rightW
        (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x₀⟩ (F.slotAt O.sort s j))) =
      ∑ x : F.X s,
        (Vᴴ * rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ (F.slotAt O.sort s j) t ()) * V) ⊗ₖ
          (passageBlock (P.pass s) x₀ x)ᴴ :=
  (carrierData O.res P hV hp pass).rightW_sum_kron _ _ (O.openedRight_position_at P x₀ j)

/-- **The corner right action of a position on an opened carrier** (`rightW_position_at` at the point `p s` of a
point function). -/
theorem rightW_position {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (pass : CPass O.res V P) (p : ∀ s, F.X s)
    (s : σ) (j : Fin (F.slotCount O.sort s)) :
    (carrierData O.res P hV hp pass).rightW
        (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, p s⟩ (F.slotAt O.sort s j))) =
      ∑ x : F.X s,
        (Vᴴ * rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ (F.slotAt O.sort s j) t ()) * V) ⊗ₖ
          (passageBlock (P.pass s) (p s) x)ᴴ :=
  O.rightW_position_at P hV hp pass (p s) j

/-- The compressed right multiplications by the images of the points of one code at one slot of its sort sum to
one. -/
theorem sum_corner_rightMulM (hV : CornerData O.res.refAlg V) (s : σ) (i : Fin (O.n + 2)) (hi : O.sort i = s) :
    ∑ x : F.X s, Vᴴ * rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ i t ()) * V = 1 := by
  have e : ∑ x : F.X s, Vᴴ * rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ i t ()) * V =
      Vᴴ * (∑ x : F.X s, rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ i t ())) * V := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
  rw [e, O.sum_rightMulM_slot s i hi, Matrix.mul_one, hV.iso]

end OuterOpening

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- **On `Vᵛ` the blocks of `O_L` into its point are the outer class projections** (Theorem 15.11 in the T-form of
Corollary 15.10): the passage of `O_L` through `Vᵛ` is the charged passage of the left chart at grade one. -/
theorem Lv_leftBlock_out (x : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) :
    passageBlock (M.Lv.pass false) charts.left.referenceClass x =
      (SForm.outerProj x).submatrix charts.left.column charts.left.column := by
  obtain ⟨-, lawsQL, -, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have hN : 1 ≤ period := C.entryPositive
  have hmod : ((period - 1) * (period - 1)) % period = 1 % period := by
    obtain ⟨t, rfl⟩ : ∃ t, period = t + 1 := ⟨period - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : t * t = (t - 1) * (t + 1) + 1 ∨ t = 0 := by
      rcases t with _ | t
      · right; rfl
      · left; simp only [Nat.add_sub_cancel]; ring
    rcases this with h | h
    · rw [h, Nat.mul_comm (t - 1), Nat.mul_add_mod]
    · subst h; simp
  rw [M.Lv_false, lawsQL.power_mod hmod, lawsQL.power_one]
  have h := charts.leftForm.passageBlock_chargedPassage_eq_Q M.hadamard.transpose x charts.left.referenceClass
  rw [SForm.Q_outPoint (charts.leftForm.gaugedSForm_gauged M.hadamard.transpose)] at h
  exact h

/-- **On `Vᵛ` the blocks of `O_L` into its point are diagonal.** -/
theorem Lv_leftBlock_out_offDiag (x : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) (a b : Fin q)
    (h : a ≠ b) : passageBlock (M.Lv.pass false) charts.left.referenceClass x a b = 0 := by
  rw [M.Lv_leftBlock_out]
  simp only [Matrix.submatrix_apply, SForm.outerProj, Matrix.diagonal_apply]
  exact ite_eq_right_iff.mpr (fun e => absurd (charts.left.column.injective e) h)

/-- **On `Vᵛ` the blocks of `O_R` into its point have the diagonal `|S| / q`** (Section 15): the passage of `O_R`
through `Vᵛ` is the transported charged passage at grade `N − 1`, the mate of grade one. -/
theorem Lv_rightBlock_out_diag (x : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) (y : Fin q) :
    passageBlock (M.Lv.pass true) charts.right.referenceClass x y y =
      (pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹ := by
  obtain ⟨-, -, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have hN : 1 ≤ period := C.entryPositive
  rw [M.Lv_true]
  have e := passageBlock_mate_grade hN lawsPL hN charts.right.referenceClass x
  have e' := congrFun (congrFun e y) y
  rw [Matrix.transpose_apply] at e'
  refine e'.trans ?_
  exact (MaskedDoubleHadamardForm.transportedBlock_diag charts.rightForm M.hadamard x
    charts.right.referenceClass y).trans (by rw [Fintype.card_fin])

/-- **The coordinate copy `A_L → V ⊗ Vᵛ` is natural for both outer codes** (Theorem 15.11). -/
theorem AL_diagL : Carrier.Hom M.AL (M.L1.tensor M.Lv) (coordinateCopy (C := Fin q)) := by
  have pos := C.entryPositive
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨-, lawsQL, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support M.hadamard
  have modR' : (1 + (period - 1)) % period = 0 % period := by
    rw [Nat.add_sub_cancel' pos, Nat.mod_self, Nat.zero_mod]
  have modL' : ((period - 1) * 1 + (period - 1) * (period - 1)) % period =
      ((period - 1) * 0) % period := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' pos, mul_zero, Nat.mul_mod_left, Nat.zero_mod]
  apply Carrier.hom_of_pass
  intro s
  cases s
  · rw [Carrier.tensor_pass, M.Lv_false, M.L1_false, M.AL_false]
    have e := carrierPowerPassage_copyCoproduct charts.left.chargedPassage entL.normal entL.magic
      ((period - 1) * 1) ((period - 1) * (period - 1))
    dsimp only at e
    rw [lawsQL.power_mod modL'] at e
    exact e
  · rw [Carrier.tensor_pass, M.Lv_true, M.L1_true, M.AL_true]
    have e := carrierPowerPassage_copyCoproduct _ normalPL gramPL 1 (period - 1)
    dsimp only at e
    rw [lawsPL.power_mod modR'] at e
    exact e

/-- **The coordinate copy `A_L → Vᵛ ⊗ V` is natural for both outer codes** (Theorem 15.11). -/
theorem AL_diagR : Carrier.Hom M.AL (M.Lv.tensor M.L1) (coordinateCopy (C := Fin q)) := by
  have pos := C.entryPositive
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨-, lawsQL, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support M.hadamard
  have modR : (period - 1 + 1) % period = 0 % period := by
    rw [Nat.sub_add_cancel pos, Nat.mod_self, Nat.zero_mod]
  have modL : ((period - 1) * (period - 1) + (period - 1) * 1) % period =
      ((period - 1) * 0) % period := by
    rw [← Nat.mul_add, Nat.sub_add_cancel pos, mul_zero, Nat.mul_mod_left, Nat.zero_mod]
  apply Carrier.hom_of_pass
  intro s
  cases s
  · rw [Carrier.tensor_pass, M.L1_false, M.Lv_false, M.AL_false]
    have e := carrierPowerPassage_copyCoproduct charts.left.chargedPassage entL.normal entL.magic
      ((period - 1) * (period - 1)) ((period - 1) * 1)
    dsimp only at e
    rw [lawsQL.power_mod modL] at e
    exact e
  · rw [Carrier.tensor_pass, M.L1_true, M.Lv_true, M.AL_true]
    have e := carrierPowerPassage_copyCoproduct _ normalPL gramPL (period - 1) 1
    dsimp only at e
    rw [lawsPL.power_mod modR] at e
    exact e

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
