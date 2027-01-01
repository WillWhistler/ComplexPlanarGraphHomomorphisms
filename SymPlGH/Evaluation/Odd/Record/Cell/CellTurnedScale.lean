module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentScale

/-!
# The scale of the turned actions of the host of the cell through the chart (Lemma 15.17)

Section 15 (the C-actions in the middle of `Wᵛ e eW`), Lemma 15.17, Lemma 15.23 (the entries lie in a number field).

The turned actions of the two blocks of the host act on `d` through the chart of the host letters on the pad, which
carries the product of the units of the two probes to `c` times the unit of the cap product of `W Wᵛ`, with
`c² = q / (n m)`, `n = q / |R|`, `m = q / |L|` for the right and left supports. So the whole turned action is a
unital module for the product of the host at the scale `ξ = hostScaleA / c² = hostScaleA n m / q`
(`RNatCell.cellTurnedScale`), an element of the field of the record, nonzero, with complex value
`hostScaleA n m / q` (`RNatCell.cellTurnedScale_emb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- The product `n m` of the numbers of the two support classes, `n = q / |R|`, `m = q / |L|`. -/
abbrev turnedClassCount (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) : ℕ :=
  (q / pair.rightSupport.card) * (q / pair.leftSupport.card)

/-- **The scale of the turned actions of the host through the chart, in the field of the record** (Lemma 15.17):
`ξ = hostScaleA n m / q`, the scale `q hostScaleA` of the fused contractions times `n m / q²`. -/
def cellTurnedScale : X.L.K :=
  cellBentScale Y X * ((turnedClassCount pair : ℕ) : X.L.K) * ((q : X.L.K) ^ 2)⁻¹

/-- **The complex value of the turned scale is `hostScaleA n m / q`.** -/
theorem cellTurnedScale_emb :
    X.L.complexEmbedding (cellTurnedScale Y X) = hostScaleA Y * ((turnedClassCount pair : ℕ) : ℂ) / (q : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Y.positive.ne'
  unfold cellTurnedScale
  rw [map_mul, map_mul, map_inv₀, map_pow, map_natCast, map_natCast, cellBentScale_emb]
  field_simp

/-- **The turned scale is nonzero** when both numbers of support classes are nonzero. -/
theorem cellTurnedScale_ne (hn : turnedClassCount pair ≠ 0) : cellTurnedScale Y X ≠ 0 := by
  unfold cellTurnedScale
  have hc : ∀ r : ℕ, r ≠ 0 → ((r : X.L.K)) ≠ 0 := fun r hr h => by
    have e := congrArg X.L.complexEmbedding h
    rw [map_natCast, map_zero] at e
    exact (Nat.cast_ne_zero.mpr hr : (r : ℂ) ≠ 0) e
  exact mul_ne_zero (mul_ne_zero (cellBentScale_ne Y X) (hc _ hn))
    (inv_ne_zero (pow_ne_zero 2 (hc q Y.positive.ne')))

/-- **Both numbers of support classes are positive**: each support is a nonempty set of at most `q` values. -/
theorem turnedClassCount_ne : turnedClassCount pair ≠ 0 := by
  have hR : 0 < pair.rightSupport.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp inferInstance)
  have hL : 0 < pair.leftSupport.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp inferInstance)
  have hR' : pair.rightSupport.card ≤ q := (Finset.card_le_univ _).trans (Fintype.card_fin q).le
  have hL' : pair.leftSupport.card ≤ q := (Finset.card_le_univ _).trans (Fintype.card_fin q).le
  exact (Nat.mul_pos (Nat.div_pos hR' hR) (Nat.div_pos hL' hL)).ne'

end SymPlGH.Evaluation.Odd.Record.RNatCell
