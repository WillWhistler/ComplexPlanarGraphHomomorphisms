module

public import SymPlGH.Evaluation.Odd.Record.MoritaColumns

/-!
# The composition step of the column calculus on expansions in word lines

See Section 14.

A map `Y : F(Y_v) → F(Y_w)` between selected words of line letters, right-linear and keeping the
selected parts, sends every identification of `v` to the combination of the identifications of `w`
with the coefficients of its row (`map_line_all`); at a right block with no partner in `w` the image
is zero (`map_line_none`). Hence an expansion of a vector in the identifications of `v` is carried
to an expansion in those of `w` whose coefficients are the row of `Y` applied to the left index
(`map_lines`): the composition step for the three-index rows of twisted subexpressions.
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

include W in
/-- A selected vector of a word of line letters fixed by a right diagonal unit at a right block with
no partner block is zero. -/
theorem fixed_eq_zero {w : SelWord R} (hw : ∀ s ∈ w, M.isLine s.1) (y : w.Coords → L.K)
    (sel : selProj R laws w *ᵥ y = y) (c : Fin M.blocks) (k : Fin (M.size c)) (hnone : M.leftOf w c = none)
    (fix : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w.letters) (M.unit c k k) *ᵥ y = y) :
    y = 0 := by
  have e := W.sel_expand w hw y
  rw [sel] at e
  rw [← fix, e, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun c' _ => ?_
  rw [Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun k' _ => ?_
  by_cases hc : c' = c
  · subst hc
    rw [W.line_off w b c' j k' (by rw [hnone]; simp)]
    simp
  · rw [Matrix.mulVec_smul, W.line_right]
    simp only [show ¬ (c = c') from fun h => hc h.symm, ↓reduceDIte, smul_zero]

/-- **At a right block with no partner in the output word the image of a line is zero.** -/
theorem map_line_none {u v : SelWord R} (hv : ∀ s ∈ v, M.isLine s.1) (X : Matrix v.Coords u.Coords L.K)
    (right : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u.letters)
      (wordPassage (R.refPassage laws) v.letters) X)
    (sel : selProj R laws v * (X * selProj R laws u) = X * selProj R laws u)
    (b c : Fin M.blocks) (hnone : M.leftOf v c = none) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    X *ᵥ W.line u b c j k = 0 := by
  have selVec : selProj R laws v *ᵥ (X *ᵥ W.line u b c j k) = X *ᵥ W.line u b c j k := by
    conv_lhs => rw [← W.line_sel u b c j k]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, sel, ← Matrix.mulVec_mulVec,
      W.line_sel]
  have fixAt : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v.letters)
      (M.unit c k k) *ᵥ (X *ᵥ W.line u b c j k) = X *ᵥ W.line u b c j k := by
    rw [Matrix.mulVec_mulVec, ← right, ← Matrix.mulVec_mulVec, W.line_right]
    simp
  exact W.fixed_eq_zero hv _ selVec c k hnone fixAt

/-- **The image of a line in every case**: the combination of the lines of the output word at the
same right block and right index, with the coefficients of the row; the lines off the partner block
vanish. -/
theorem map_line_all (hsize : ∀ b, 0 < M.size b) {u v : SelWord R} (hv : ∀ s ∈ v, M.isLine s.1)
    (X : Matrix v.Coords u.Coords L.K)
    (right : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u.letters)
      (wordPassage (R.refPassage laws) v.letters) X)
    (sel : selProj R laws v * (X * selProj R laws u) = X * selProj R laws u)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    X *ᵥ W.line u b c j k = ∑ b', ∑ j', W.coeff X b b' c (hsize c) j' j • W.line v b' c j' k := by
  cases hl : M.leftOf v c with
  | none =>
      rw [W.map_line_none hv X right sel b c hl j k]
      symm
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun j' _ => ?_
      rw [W.line_off v b' c j' k (by rw [hl]; simp), smul_zero]
  | some b₀ =>
      rw [W.map_line hv X right sel b b₀ c hl (hsize c) j k, Finset.sum_eq_single b₀]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [W.line_off v b' c j' k (by rw [hl]; exact fun h => hb' (Option.some.inj h).symm), smul_zero]
      · simp

/-- **The composition step on expansions** (Section 14): an expansion in the lines of `v` is carried
by a right-linear map keeping the selected parts to the expansion in the lines of `w` whose
coefficients are the row of the map applied to the left index. -/
theorem map_lines (hsize : ∀ b, 0 < M.size b) {v w : SelWord R} (hw : ∀ s ∈ w, M.isLine s.1)
    (Y : Matrix w.Coords v.Coords L.K)
    (right : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v.letters)
      (wordPassage (R.refPassage laws) w.letters) Y)
    (sel : selProj R laws w * (Y * selProj R laws v) = Y * selProj R laws v)
    (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K) :
    Y *ᵥ (∑ b, ∑ c, ∑ j, ∑ k, D b c j k • W.line v b c j k) =
      ∑ b', ∑ c, ∑ j', ∑ k, (∑ b, ∑ j, W.coeff Y b b' c (hsize c) j' j * D b c j k) • W.line w b' c j' k := by
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, W.map_line_all hsize hw Y right sel, Finset.smul_sum,
    smul_smul, Finset.sum_smul]
  conv_lhs => enter [2, b, 2, c, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, b, 2, c]; rw [Finset.sum_comm]
  conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, b']; rw [Finset.sum_comm]
  conv_lhs => enter [2, b', 2, c, 2, b, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, b', 2, c, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, b', 2, c]; rw [Finset.sum_comm]
  conv_lhs => enter [2, b', 2, c, 2, j', 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, b', 2, c, 2, j']; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [mul_comm]

end WordLines

end SymPlGH.Evaluation.Odd.Record
