module

public import SymPlGH.Evaluation.Odd.Record.MoritaWords

/-!
# One column of a right-linear map between selected words

Section 14 and Lemma 13.23: a fixed outer right block `c` fixes every intermediate block and exactly one right
column of each child; a completed map between relative tensor products of partial Morita lines is a bimodule map, so
at a fixed right block the unique output block of each line fixes the next block.

For a map `X : F(Y_u) → F(Y_v)` between selected words of line letters which intertwines the right
actions and keeps the selected parts, the image of an identification of `u` at the right block `c`
is a combination of the identifications of `v` at the same right block and the same right index,
with coefficients independent of that index (`map_line`): the row of `X` at the column `c` is the
small matrix of these coefficients (`rowAt`). The row of a product is the product of the rows
(`rowAt_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M)

namespace WordLines

/-- **The coefficient** of the identification `(j', 0)` of `v` in the image of the identification
`(j, 0)` of `u` at the right block `c`, the blocks `b` of `u` and `b'` of `v` given. -/
def coeff {u v : SelWord R} (X : Matrix v.Coords u.Coords L.K) (b b' c : Fin M.blocks)
    (hc : 0 < M.size c) (j' : Fin (M.size b')) (j : Fin (M.size b)) : L.K :=
  R.inner (W.line v b' c j' ⟨0,hc⟩) (X *ᵥ W.line u b c j ⟨0,hc⟩) / W.norm v c
/-- Expansions in the identifications of a selected word of line letters are unique. -/
theorem coeff_unique {v : SelWord R} (hv : ∀ s ∈ v, M.isLine s.1)
    (f g : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K)
    (h : ∑ b, ∑ c, ∑ j, ∑ k, f b c j k • W.line v b c j k = ∑ b, ∑ c, ∑ j, ∑ k, g b c j k • W.line v b c j k)
    (b c : Fin M.blocks) (hb : M.leftOf v c = some b) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    f b c j k = g b c j k := by
  have inner_sum : ∀ F : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K,
      R.inner (W.line v b c j k) (∑ b, ∑ c, ∑ j, ∑ k, F b c j k • W.line v b c j k) = F b c j k * W.norm v c := by
    intro F
    have lin : ∀ (w : v.Coords → L.K) (x : v.Coords → L.K) (s : L.K),
        R.inner w (s • x) = s * R.inner w x := by
      intro w x s
      simp only [RecordDatum.inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have add : ∀ (w : v.Coords → L.K) {ι : Type} (s : Finset ι) (x : ι → v.Coords → L.K),
        R.inner w (∑ i ∈ s, x i) = ∑ i ∈ s, R.inner w (x i) := by
      intro w ι s x
      simp only [RecordDatum.inner, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    simp only [add, lin, W.line_orth]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single c, Finset.sum_eq_single j, Finset.sum_eq_single k]
    · simp [hb]
    · intro k' _ hk; simp [Ne.symm hk]
    · simp
    · intro j' _ hj; simp [Ne.symm hj]
    · simp
    · intro c' _ hc'; simp [Ne.symm hc']
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · simp
  have hn := W.norm_ne v b c hv hb
  have e1 := inner_sum f
  have e2 := inner_sum g
  rw [h] at e1
  exact mul_right_cancel₀ hn (e1.symm.trans e2)


/-- The selected part of the image of a vector expanded at one right block and one right index. -/
theorem expand_at {v : SelWord R} (hv : ∀ s ∈ v, M.isLine s.1) (w : v.Coords → L.K)
    (sel : selProj R laws v *ᵥ w = w) (c : Fin M.blocks) (k : Fin (M.size c)) (b' : Fin M.blocks)
    (hb' : M.leftOf v c = some b')
    (fix : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v.letters) (M.unit c k k) *ᵥ w = w) :
    w = ∑ j', (R.inner (W.line v b' c j' k) w / W.norm v c) • W.line v b' c j' k := by
  have e := W.sel_expand v hv w
  rw [sel] at e
  conv_lhs => rw [← fix, e]
  rw [Matrix.mulVec_sum]
  rw [Finset.sum_eq_single b']
  · rw [Matrix.mulVec_sum, Finset.sum_eq_single c]
    · rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Matrix.mulVec_sum, Finset.sum_eq_single k]
      · rw [Matrix.mulVec_smul, W.line_right]
        simp
      · intro k' _ hk
        rw [Matrix.mulVec_smul, W.line_right]
        simp [Ne.symm hk]
      · simp
    · intro c' _ hc'
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun k' _ => ?_
      rw [Matrix.mulVec_smul, W.line_right]
      simp [Ne.symm hc']
    · simp
  · intro b'' _ hb''
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun k' _ => ?_
    by_cases hc' : c' = c
    · subst hc'
      rw [W.line_off v b'' c' j' k' (by rw [hb']; exact fun h => hb'' (Option.some.inj h).symm)]
      simp
    · rw [Matrix.mulVec_smul, W.line_right]
      simp only [show ¬ (c = c') from fun h => hc' h.symm, ↓reduceDIte, smul_zero]
  · simp

/-- **One column of a right-linear map** (for Lemma 27.10): the image of an identification of `u` at the
right block `c` is the combination, with the coefficients at the right index `0`, of the
identifications of `v` at the same right block and right index. -/
theorem map_line {u v : SelWord R} (hv : ∀ s ∈ v, M.isLine s.1) (X : Matrix v.Coords u.Coords L.K)
    (right : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u.letters)
      (wordPassage (R.refPassage laws) v.letters) X)
    (sel : selProj R laws v * (X * selProj R laws u) = X * selProj R laws u)
    (b b' c : Fin M.blocks) (hb' : M.leftOf v c = some b') (hc : 0 < M.size c)
    (j : Fin (M.size b)) (k : Fin (M.size c)) :
    X *ᵥ W.line u b c j k = ∑ j', W.coeff X b b' c hc j' j • W.line v b' c j' k := by
  have selVec : ∀ (k₀ : Fin (M.size c)), selProj R laws v *ᵥ (X *ᵥ W.line u b c j k₀) = X *ᵥ W.line u b c j k₀ := by
    intro k₀
    conv_lhs => rw [← W.line_sel u b c j k₀]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, sel, ← Matrix.mulVec_mulVec,
      W.line_sel]
  have fixAt : ∀ (k₀ : Fin (M.size c)), passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v.letters)
      (M.unit c k₀ k₀) *ᵥ (X *ᵥ W.line u b c j k₀) = X *ᵥ W.line u b c j k₀ := by
    intro k₀
    rw [Matrix.mulVec_mulVec, ← right, ← Matrix.mulVec_mulVec, W.line_right]
    simp
  have zero := W.expand_at hv _ (selVec ⟨0,hc⟩) c ⟨0,hc⟩ b' hb' (fixAt ⟨0,hc⟩)
  have move : W.line u b c j k = passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u.letters)
      (M.unit c ⟨0,hc⟩ k) *ᵥ W.line u b c j ⟨0,hc⟩ := by
    rw [W.line_right]
    simp
  rw [move, Matrix.mulVec_mulVec, right, ← Matrix.mulVec_mulVec, zero, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Matrix.mulVec_smul, W.line_right]
  simp [coeff]

/-- The record inner product is linear in its second argument under scalar multiplication. -/
theorem inner_smul_right {X : Type} [Fintype X] (w x : X → L.K) (s : L.K) :
    R.inner w (s • x) = s * R.inner w x := by
  simp only [RecordDatum.inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The record inner product commutes with finite sums in its second argument. -/
theorem inner_sum_right {X ι : Type} [Fintype X] (w : X → L.K) (s : Finset ι) (x : ι → X → L.K) :
    R.inner w (∑ i ∈ s, x i) = ∑ i ∈ s, R.inner w (x i) := by
  simp only [RecordDatum.inner, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The coefficient of an expansion at one right block and right index is read by the
identification. -/
theorem coeff_of_expansion {v : SelWord R} (hv : ∀ s ∈ v, M.isLine s.1) (b' c : Fin M.blocks)
    (hb' : M.leftOf v c = some b') (k : Fin (M.size c)) (d : Fin (M.size b') → L.K) (j'' : Fin (M.size b')) :
    R.inner (W.line v b' c j'' k) (∑ j', d j' • W.line v b' c j' k) / W.norm v c = d j'' := by
  rw [inner_sum_right, Finset.sum_eq_single j'']
  · rw [inner_smul_right, W.line_orth]
    simp only [hb', and_self, ↓reduceDIte, ↓reduceIte]
    field_simp [W.norm_ne v b' c hv hb']
  · intro j' _ hj
    rw [inner_smul_right, W.line_orth]
    simp [Ne.symm hj]
  · simp

/-- **The row of a product is the product of the rows** (Section 14: for a composition the output line of the
completed first child forces the middle block, the arrow column `c` being common to both). -/
theorem coeff_mul {u v w : SelWord R} (hv : ∀ s ∈ v, M.isLine s.1) (hw : ∀ s ∈ w, M.isLine s.1)
    (X : Matrix v.Coords u.Coords L.K) (Y : Matrix w.Coords v.Coords L.K)
    (rightX : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u.letters)
      (wordPassage (R.refPassage laws) v.letters) X)
    (rightY : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v.letters)
      (wordPassage (R.refPassage laws) w.letters) Y)
    (selX : selProj R laws v * (X * selProj R laws u) = X * selProj R laws u)
    (selY : selProj R laws w * (Y * selProj R laws v) = Y * selProj R laws v)
    (b b' b'' c : Fin M.blocks) (hb' : M.leftOf v c = some b') (hb'' : M.leftOf w c = some b'')
    (hc : 0 < M.size c) (j'' : Fin (M.size b'')) (j : Fin (M.size b)) :
    W.coeff (Y * X) b b'' c hc j'' j = ∑ j', W.coeff Y b' b'' c hc j'' j' * W.coeff X b b' c hc j' j := by
  have image : (Y * X) *ᵥ W.line u b c j ⟨0,hc⟩ =
      ∑ j'', (∑ j', W.coeff Y b' b'' c hc j'' j' * W.coeff X b b' c hc j' j) • W.line w b'' c j'' ⟨0,hc⟩ := by
    rw [← Matrix.mulVec_mulVec, W.map_line hv X rightX selX b b' c hb' hc j, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, W.map_line hw Y rightY selY b' b'' c hb'' hc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j₁ _ => by rw [mul_comm]
  unfold coeff
  rw [image]
  exact W.coeff_of_expansion hw b'' c hb'' ⟨0,hc⟩ _ j''

end WordLines

end SymPlGH.Evaluation.Odd.Record
