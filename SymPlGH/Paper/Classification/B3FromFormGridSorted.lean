module

public import SymPlGH.Paper.Classification.B3FromFormGridOrdinary
public import SymPlGH.Structure.Lift.SortedLift

/-!
# The grid of the sorted lift read off a bipartite normal form

Lemma 20.6 in sorted mode. Let `F` be a bipartite normal form of a block with
positive rational magnitudes on both sides on which the sorted lift is built.
On each shore the level of the colour `(s, a, k)` is `ρ_k² C` with `C`
independent of the colour, so the base of every colour is `ρ_k / ρ_*`; at
every power the lift is the display
`λ ρ_* ρ'_* ∏_j κ_j^{[s_j ≠ s'_j]} H(a, a') θ θ'` on the copies. Its grid
presentation has core the Hadamard factor of `F`, axes the couplings, words
the bit vectors and gauges the phases of `F`, and its moment laws hold with the
vectors `b(d)` of the two sign laws of `F`.

* `FormGrid.Shore.base_form`, `FormGrid.Shore.card_E`: one shore.
* `FormGrid.sortedGrid`: the grid presentation of the lift;
  `FormGrid.sortedGrid_reduced`.
* `SymPlGH.Paper.nonempty_grid_of_bipartiteNormalForm`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FormGrid

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
  SymPlGH.Assembly SymPlGH.Structure.SortedLift
open scoped BigOperators

namespace Shore

variable {l r e n tL tR : ℕ} (S : SortedLift.Shore l r)
  (colL : Fin l ≃ (Fin e → Fin 2) × Fin n × Fin tL)
  (colR : Fin r ≃ (Fin e → Fin 2) × Fin n × Fin tR) (lam : ℂ) (κ : Fin e → ℂ)
  (Hc : Fin n → Fin n → ℂ) (hH : ∀ a b, ‖Hc a b‖ = 1) (magL : Fin tL → ℚ) (magR : Fin tR → ℚ)
  (hmagL : ∀ k, 0 < magL k)
  (θL : (Fin e → Fin 2) → Fin n → Fin tL → ℂ) (θR : (Fin e → Fin 2) → Fin n → Fin tR → ℂ)
  (hθL : ∀ s a k, ‖θL s a k‖ = 1) (hθR : ∀ s a k, ‖θR s a k‖ = 1)
  (hA : ∀ s a k s' a' k', S.A (colL.symm (s, a, k)) (colR.symm (s', a', k')) =
    lam * gridFactor κ s s' * Hc a a' * ((magL k : ℝ) : ℂ) * ((magR k' : ℝ) : ℂ) *
      θL s a k * θR s' a' k')

/-- The constant of the levels of one shore. -/
def levelConst {e tR : ℕ} (n : ℕ) (lam : ℂ) (κ : Fin e → ℂ) (magR : Fin tR → ℚ) : ℝ :=
  Complex.normSq lam * (∏ j, (1 + Complex.normSq (κ j))) * n * ∑ k', (magR k' : ℝ) ^ 2

include hH hθL hθR hA in
theorem L_form (x : Fin l) :
    (S.L x : ℝ) = (magL (colL x).2.2 : ℝ) ^ 2 * levelConst n lam κ magR := by
  rw [← S.rowLevel_eq]
  exact rowLevel_eq_of_form S.A colL colR lam κ Hc hH (fun k => (magL k : ℝ))
    (fun k => (magR k : ℝ)) θL θR hθL hθR hA x

theorem base_sq (x : Fin l) : S.base x ^ 2 = S.L x / S.L S.ostar := by
  unfold SortedLift.Shore.base
  rw [S.β_sq, S.o_atLevel, S.atLevel_L]

include hH hmagL hθL hθR hA in
theorem base_form (x : Fin l) :
    (S.base x : ℝ) = (magL (colL x).2.2 : ℝ) / (magL (colL S.ostar).2.2 : ℝ) :=
  base_eq_of_level S.base S.L S.ostar S.base_pos S.L_pos (base_sq S)
    (fun x => (magL (colL x).2.2 : ℝ)) (fun x => by exact_mod_cast hmagL _)
    (levelConst n lam κ magR) (L_form S colL colR lam κ Hc hH magL magR θL θR hθL hθR hA) x

theorem levIdx_eq_of_L {x x' : Fin l} (h : S.L x = S.L x') : S.levIdx x = S.levIdx x' :=
  S.value_injective (by rw [S.value_levIdx, S.value_levIdx, h])

theorem card_E_ν (k : ℕ) {m : ℕ} (copies : Fin m ≃ S.Copies k) (x : Fin l) :
    (Finset.univ.filter fun i => S.E k copies i = x).card = S.νAt k (S.levIdx x) := by
  classical
  have h := S.card_copies k copies (fun x' => x' = x)
  rw [Fintype.sum_eq_single x (fun x' hx' => by simp [hx'])] at h
  split_ifs at h with hx
  swap
  · exact absurd rfl hx
  convert h using 2
  ext i
  simp

/-- The number of copies of a colour of twin number `k` on one shore. -/
def mult (hn : 0 < n) (kk : ℕ) (k : Fin tL) : ℕ :=
  S.νAt kk (S.levIdx (colL.symm (0, ⟨0, hn⟩, k)))

include hH hθL hθR hA in
theorem card_E (hn : 0 < n) (kk : ℕ) {m : ℕ} (copies : Fin m ≃ S.Copies kk) (x : Fin l) :
    (Finset.univ.filter fun i => S.E kk copies i = x).card = mult S colL hn kk (colL x).2.2 := by
  rw [card_E_ν]
  unfold mult
  rw [levIdx_eq_of_L S (x' := colL.symm (0, ⟨0, hn⟩, (colL x).2.2)) ?_]
  have e1 := L_form S colL colR lam κ Hc hH magL magR θL θR hθL hθR hA x
  have e2 := L_form S colL colR lam κ Hc hH magL magR θL θR hθL hθR hA
    (colL.symm (0, ⟨0, hn⟩, (colL x).2.2))
  simp only [Equiv.apply_symm_apply] at e2
  exact_mod_cast e1.trans e2.symm

include hH hθL hθR hA in
theorem mult_eq (hn : 0 < n) (kk : ℕ) (k k' : Fin tL) (h : magL k = magL k') :
    mult S colL hn kk k = mult S colL hn kk k' := by
  unfold mult
  refine congrArg (S.νAt kk) (levIdx_eq_of_L S ?_)
  have e1 := L_form S colL colR lam κ Hc hH magL magR θL θR hθL hθR hA
    (colL.symm (0, ⟨0, hn⟩, k))
  have e2 := L_form S colL colR lam κ Hc hH magL magR θL θR hθL hθR hA
    (colL.symm (0, ⟨0, hn⟩, k'))
  simp only [Equiv.apply_symm_apply] at e1 e2
  rw [h] at e1
  exact_mod_cast e1.trans e2.symm

end Shore

theorem gridFactor_comm {e : ℕ} {K : Type} [Field K] (κ : Fin e → K) (s s' : Fin e → Fin 2) :
    gridFactor κ s s' = gridFactor κ s' s := by
  unfold gridFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [eq_comm]

variable {l r : ℕ} (I : SortedLift.Input l r)
  (F : BipartiteNormalForm fun x y => I.F.intoQbar (I.B x y))
  (hmag : (∀ k, ∃ q : ℚ, 0 < q ∧ F.rowMagnitude k = q) ∧
    ∀ k, ∃ q : ℚ, 0 < q ∧ F.colMagnitude k = q)

/-- The rational row magnitudes. -/
def rowMag (k : Fin F.rowTwins) : ℚ := Classical.choose (hmag.1 k)

/-- The rational column magnitudes. -/
def colMag (k : Fin F.colTwins) : ℚ := Classical.choose (hmag.2 k)

theorem rowMag_pos (k : Fin F.rowTwins) : 0 < rowMag I F hmag k :=
  (Classical.choose_spec (hmag.1 k)).1

theorem colMag_pos (k : Fin F.colTwins) : 0 < colMag I F hmag k :=
  (Classical.choose_spec (hmag.2 k)).1

theorem ι_rowMagnitude (k : Fin F.rowTwins) :
    ιQ (F.rowMagnitude k) = ((rowMag I F hmag k : ℝ) : ℂ) := by
  rw [(Classical.choose_spec (hmag.1 k)).2, map_ratCast]
  push_cast
  rfl

theorem ι_colMagnitude (k : Fin F.colTwins) :
    ιQ (F.colMagnitude k) = ((colMag I F hmag k : ℝ) : ℂ) := by
  rw [(Classical.choose_spec (hmag.2 k)).2, map_ratCast]
  push_cast
  rfl

theorem rowMag_eq (k k' : Fin F.rowTwins) (h : F.rowMagnitude k = F.rowMagnitude k') :
    rowMag I F hmag k = rowMag I F hmag k' := by
  have := (Classical.choose_spec (hmag.1 k)).2.symm.trans
    (h.trans (Classical.choose_spec (hmag.1 k')).2)
  exact_mod_cast this

theorem colMag_eq (k k' : Fin F.colTwins) (h : F.colMagnitude k = F.colMagnitude k') :
    colMag I F hmag k = colMag I F hmag k' := by
  have := (Classical.choose_spec (hmag.2 k)).2.symm.trans
    (h.trans (Classical.choose_spec (hmag.2 k')).2)
  exact_mod_cast this

/-- The block in the form, on the row shore. -/
theorem rows_form (s : Fin F.bits → Fin 2) (a : Fin F.order) (k : Fin F.rowTwins)
    (s' : Fin F.bits → Fin 2) (a' : Fin F.order) (k' : Fin F.colTwins) :
    I.rows.A (F.rowColour.symm (s, a, k)) (F.colColour.symm (s', a', k')) =
      ιQ F.scale * gridFactor (fun j => ιQ (F.coupling j)) s s' * ιQ (F.hadamard a a') *
        ((rowMag I F hmag k : ℝ) : ℂ) * ((colMag I F hmag k' : ℝ) : ℂ) *
        ιQ (F.rowPhase s a k) * ιQ (F.colPhase s' a' k') := by
  change ιQ (I.F.intoQbar (I.B _ _)) = _
  rw [F.entry]
  simp only [map_mul, map_gridFactor, ι_rowMagnitude I F hmag, ι_colMagnitude I F hmag]

/-- The block in the form, on the column shore. -/
theorem cols_form (s : Fin F.bits → Fin 2) (a : Fin F.order) (k : Fin F.colTwins)
    (s' : Fin F.bits → Fin 2) (a' : Fin F.order) (k' : Fin F.rowTwins) :
    I.cols.A (F.colColour.symm (s, a, k)) (F.rowColour.symm (s', a', k')) =
      ιQ F.scale * gridFactor (fun j => ιQ (F.coupling j)) s s' * ιQ (F.hadamard a' a) *
        ((colMag I F hmag k : ℝ) : ℂ) * ((rowMag I F hmag k' : ℝ) : ℂ) *
        ιQ (F.colPhase s a k) * ιQ (F.rowPhase s' a' k') := by
  change I.rows.A (F.rowColour.symm (s', a', k')) (F.colColour.symm (s, a, k)) = _
  rw [rows_form I F hmag, gridFactor_comm _ s' s]
  ring

theorem hadamard_norm (a b : Fin F.order) : ‖ιQ (F.hadamard a b)‖ = 1 :=
  norm_eq_one_of_finOrder (map_isOfFinOrder ιQ (F.hadamard_isRootHadamard.1 a b))

theorem rowPhase_norm (s : Fin F.bits → Fin 2) (a : Fin F.order) (k : Fin F.rowTwins) :
    ‖ιQ (F.rowPhase s a k)‖ = 1 :=
  norm_eq_one_of_finOrder (map_isOfFinOrder ιQ (F.rowPhase_root s a k))

theorem colPhase_norm (s : Fin F.bits → Fin 2) (a : Fin F.order) (k : Fin F.colTwins) :
    ‖ιQ (F.colPhase s a k)‖ = 1 :=
  norm_eq_one_of_finOrder (map_isOfFinOrder ιQ (F.colPhase_root s a k))

theorem rowBase_form (x : Fin l) :
    (I.rows.base x : ℝ) = (rowMag I F hmag (F.rowColour x).2.2 : ℝ) /
      (rowMag I F hmag (F.rowColour I.rows.ostar).2.2 : ℝ) :=
  Shore.base_form I.rows F.rowColour F.colColour _ _ _ (hadamard_norm I F) _ (colMag I F hmag)
    (rowMag_pos I F hmag) _ _ (rowPhase_norm I F) (colPhase_norm I F) (rows_form I F hmag) x

theorem colBase_form (y : Fin r) :
    (I.cols.base y : ℝ) = (colMag I F hmag (F.colColour y).2.2 : ℝ) /
      (colMag I F hmag (F.colColour I.cols.ostar).2.2 : ℝ) :=
  Shore.base_form I.cols F.colColour F.rowColour _ _ (fun a' a => ιQ (F.hadamard a a'))
    (fun a' a => hadamard_norm I F a a') _ (rowMag I F hmag)
    (colMag_pos I F hmag) _ _ (colPhase_norm I F) (rowPhase_norm I F) (cols_form I F hmag) y

/-- The factor of the display at a row and a column. -/
def sortedDisplay (x : Fin l) (y : Fin r) : ℂ :=
  ιQ (gridFactor F.coupling (F.rowColour x).1 (F.colColour y).1 *
    F.hadamard (F.rowColour x).2.1 (F.colColour y).2.1 *
    F.rowPhase (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2 *
    F.colPhase (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2)

theorem sortedA_display (x : Fin l) (y : Fin r) :
    I.rows.A x y = ιQ F.scale * sortedDisplay I F x y * ((rowMag I F hmag (F.rowColour x).2.2 : ℝ) : ℂ) *
      ((colMag I F hmag (F.colColour y).2.2 : ℝ) : ℂ) := by
  have h := rows_form I F hmag (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2
    (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2
  simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h
  rw [h]
  unfold sortedDisplay
  simp only [map_mul, map_gridFactor]
  ring

/-- The scalar of the display: `λ ρ_* ρ'_*`. -/
def sortedScale : ℂ :=
  ιQ F.scale * ((rowMag I F hmag (F.rowColour I.rows.ostar).2.2 : ℝ) : ℂ) *
    ((colMag I F hmag (F.colColour I.cols.ostar).2.2 : ℝ) : ℂ)

theorem sortedScale_ne_zero : sortedScale I F hmag ≠ 0 := by
  have h1 : ιQ F.scale ≠ 0 := (map_ne_zero ιQ).mpr F.scale_ne_zero
  have h2 : ((rowMag I F hmag (F.rowColour I.rows.ostar).2.2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (rowMag_pos I F hmag _).ne'
  have h3 : ((colMag I F hmag (F.colColour I.cols.ostar).2.2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (colMag_pos I F hmag _).ne'
  unfold sortedScale
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- **Lemma 20.6, sorted mode: the lift at every power is the display without
magnitudes.** -/
theorem sorted_lift_display (k : ℕ) (i : Fin (Fintype.card (I.rows.Copies k)))
    (j : Fin (Fintype.card (I.cols.Copies k))) :
    (I.lift k).entry i j =
      sortedScale I F hmag * ιQ (gridFactor F.coupling
          (F.rowColour (I.rows.E k (I.copiesL k) i)).1 (F.colColour (I.cols.E k (I.copiesR k) j)).1 *
        F.hadamard (F.rowColour (I.rows.E k (I.copiesL k) i)).2.1
          (F.colColour (I.cols.E k (I.copiesR k) j)).2.1 *
        F.rowPhase (F.rowColour (I.rows.E k (I.copiesL k) i)).1
          (F.rowColour (I.rows.E k (I.copiesL k) i)).2.1
          (F.rowColour (I.rows.E k (I.copiesL k) i)).2.2 *
        F.colPhase (F.colColour (I.cols.E k (I.copiesR k) j)).1
          (F.colColour (I.cols.E k (I.copiesR k) j)).2.1
          (F.colColour (I.cols.E k (I.copiesR k) j)).2.2) := by
  change I.F.complexEmbedding ((I.liftPres k 0).block i j) = _
  rw [I.lift_block]
  have posR : ∀ x, (0 : ℝ) < (rowMag I F hmag (F.rowColour x).2.2 : ℝ) := fun x => by
    exact_mod_cast rowMag_pos I F hmag _
  have posC : ∀ y, (0 : ℝ) < (colMag I F hmag (F.colColour y).2.2 : ℝ) := fun y => by
    exact_mod_cast colMag_pos I F hmag _
  exact copyTable_eq I.rows.A _ _ I.rows.base I.cols.base (ιQ F.scale) (sortedDisplay I F)
    (fun x => (rowMag I F hmag (F.rowColour x).2.2 : ℝ))
    (fun y => (colMag I F hmag (F.colColour y).2.2 : ℝ))
    _ _ posR posC (posR _) (posC _) (sortedA_display I F hmag) (rowBase_form I F hmag)
    (colBase_form I F hmag) i j

include hmag in
theorem rowMoment (k : ℕ) :
    MomentLaw (fun i => (F.rowColour (I.rows.E k (I.copiesL k) i)).2.1)
      (fun i => bitWord (F.rowColour (I.rows.E k (I.copiesL k) i)).1)
      (fun i => ιQ (F.rowPhase (F.rowColour (I.rows.E k (I.copiesL k) i)).1
        (F.rowColour (I.rows.E k (I.copiesL k) i)).2.1
        (F.rowColour (I.rows.E k (I.copiesL k) i)).2.2)) :=
  momentLaw_of_signLaw ιQ F.rowColour (I.rows.E k (I.copiesL k)) F.rowPhase F.rowMagnitude
    F.rowSignLaw (Shore.mult I.rows F.rowColour F.order_pos k)
    (fun k₁ k₂ h => Shore.mult_eq I.rows F.rowColour F.colColour _ _ _ (hadamard_norm I F) _
      (colMag I F hmag) _ _ (rowPhase_norm I F) (colPhase_norm I F) (rows_form I F hmag)
      F.order_pos k k₁ k₂ (rowMag_eq I F hmag k₁ k₂ h))
    (Shore.card_E I.rows F.rowColour F.colColour _ _ _ (hadamard_norm I F) _ (colMag I F hmag)
      _ _ (rowPhase_norm I F) (colPhase_norm I F) (rows_form I F hmag) F.order_pos k
      (I.copiesL k))

include hmag in
theorem colMoment (k : ℕ) :
    MomentLaw (fun j => (F.colColour (I.cols.E k (I.copiesR k) j)).2.1)
      (fun j => bitWord (F.colColour (I.cols.E k (I.copiesR k) j)).1)
      (fun j => ιQ (F.colPhase (F.colColour (I.cols.E k (I.copiesR k) j)).1
        (F.colColour (I.cols.E k (I.copiesR k) j)).2.1
        (F.colColour (I.cols.E k (I.copiesR k) j)).2.2)) :=
  momentLaw_of_signLaw ιQ F.colColour (I.cols.E k (I.copiesR k)) F.colPhase F.colMagnitude
    F.colSignLaw (Shore.mult I.cols F.colColour F.order_pos k)
    (fun k₁ k₂ h => Shore.mult_eq I.cols F.colColour F.rowColour _ _
      (fun a' a => ιQ (F.hadamard a a')) (fun a' a => hadamard_norm I F a a') _
      (rowMag I F hmag) _ _ (colPhase_norm I F) (rowPhase_norm I F) (cols_form I F hmag)
      F.order_pos k k₁ k₂ (colMag_eq I F hmag k₁ k₂ h))
    (Shore.card_E I.cols F.colColour F.rowColour _ _ (fun a' a => ιQ (F.hadamard a a'))
      (fun a' a => hadamard_norm I F a a') _ (rowMag I F hmag)
      _ _ (colPhase_norm I F) (rowPhase_norm I F) (cols_form I F hmag) F.order_pos k
      (I.copiesR k))

/-- **The grid presentation of the sorted lift at power `k` read off the
bipartite normal form.** -/
def sortedGrid (k : ℕ) : GridPresentation (I.lift k).entry :=
  grid ιQ (I.lift k).entry F.rowColour F.colColour F.rowTwins_pos F.colTwins_pos
    (I.rows.E k (I.copiesL k)) (I.cols.E k (I.copiesR k))
    (I.rows.E_surjective k (I.copiesL k)) (I.cols.E_surjective k (I.copiesR k))
    F.rowPhase F.colPhase F.rowPhase_root F.colPhase_root F.hadamard
    F.hadamard_isRootHadamard F.coupling F.coupling_ne_zero F.coupling_pow_four_ne_one
    (sortedScale I F hmag) (sortedScale_ne_zero I F hmag) (sorted_lift_display I F hmag k)
    (rowMoment I F hmag k) (colMoment I F hmag k)

theorem sortedGrid_reduced (k : ℕ) : (sortedGrid I F hmag k).Reduced :=
  grid_reduced ιQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end SymPlGH.Paper.FormGrid

namespace SymPlGH.Paper

open SymPlGH.Structure SymPlGH.Assembly

/-- **Lemma 20.6, sorted mode.** At every power, the lift built on a block with
a bipartite normal form with positive rational magnitudes has a grid
presentation. -/
theorem nonempty_grid_of_bipartiteNormalForm {l r : ℕ} (I : SortedLift.Input l r) (k : ℕ)
    (F : BipartiteNormalForm fun x y => I.F.intoQbar (I.B x y))
    (hmag : (∀ k, ∃ q : ℚ, 0 < q ∧ F.rowMagnitude k = q) ∧
      ∀ k, ∃ q : ℚ, 0 < q ∧ F.colMagnitude k = q) :
    Nonempty (GridPresentation (I.lift k).entry) :=
  ⟨FormGrid.sortedGrid I F hmag k⟩

/-- The same, with a reduced grid presentation. -/
theorem exists_reduced_grid_of_bipartiteNormalForm {l r : ℕ} (I : SortedLift.Input l r) (k : ℕ)
    (F : BipartiteNormalForm fun x y => I.F.intoQbar (I.B x y))
    (hmag : (∀ k, ∃ q : ℚ, 0 < q ∧ F.rowMagnitude k = q) ∧
      ∀ k, ∃ q : ℚ, 0 < q ∧ F.colMagnitude k = q) :
    ∃ G : GridPresentation (I.lift k).entry, G.Reduced :=
  ⟨FormGrid.sortedGrid I F hmag k, FormGrid.sortedGrid_reduced I F hmag k⟩

end SymPlGH.Paper

end
