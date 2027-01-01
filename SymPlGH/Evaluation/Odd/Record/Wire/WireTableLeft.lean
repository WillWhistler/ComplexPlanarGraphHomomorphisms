module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTable

/-!
# The left window operators of an interval from those of its halves

Lemma 15.24 (a moving object crossing a cut keeps both compatible end supports, and its matrix indices are
summed with the prescribed balance; at an interval boundary there are at most three moving bounded indices together
with the ordinary balance ends).

The left window operators `wireLeftOp u x m · f̂` (the `R` line carried past the word `u` to the leaving wires `x`
and cut there at `m`) are closed under the cut: for `u = u₁ u₂` and `f`, `g` the halves through the wires `x'`,
`wireLeftOp (u₁ u₂) x m · M̂ = ∑_{(t, s, w)} (wireLeftOp u₁ x' (t, s, w) · f̂) ⊠ (wireLeftOp u₂ x m · ĝ)` at the window
`R × R × idx(x')` (`wireLeftOp_wire_split`): the passage of `R` past `u₁ u₂` is that past `u₁` then `u₂`
(`wireLeftOp_append_apply`), and the two passages past `u₁` contract (`c c⁻¹ = 1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The `R` line cut past a concatenation**: the cut of the `R` line past `u₁ u₂` at the leaving wires is the cut
past `u₁` at the junction, then past `u₂`. -/
theorem wireLeftOp_append_apply (u₁ u₂ x : List (Fin R.letters)) (m : R.Reg × R.Reg × WordIdx R.letterDim x)
    (r : R.Reg) (a : WordIdx R.letterDim u₁) (b : WordIdx R.letterDim u₂) (r₀ : R.Reg) (a₀ : WordIdx R.letterDim u₁)
    (b₀ : WordIdx R.letterDim u₂) (w : WordIdx R.letterDim x) :
    wireLeftOp laws (u₁ ++ u₂) x m (r, (appendEquiv R.letterDim u₁ u₂).symm (a, b))
        (r₀, (appendEquiv R.letterDim (u₁ ++ u₂) x).symm ((appendEquiv R.letterDim u₁ u₂).symm (a₀, b₀), w)) =
      ∑ t, ∑ t', (∑ y₁, (wordPassage (R.refPassage laws) u₁).cinv (r, a) (y₁, t) *
          (wordPassage (R.refPassage laws) u₁).c (y₁, t') (r₀, a₀)) *
        wireLeftOp laws u₂ x m (t, b) (t', (appendEquiv R.letterDim u₂ x).symm (b₀, w)) := by
  simp only [wireLeftOp, Matrix.of_apply, Equiv.apply_symm_apply]
  rw [← (appendEquiv R.letterDim u₁ u₂).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Expr.wordPassage_append_c, Expr.wordPassage_append_cinv, Matrix.submatrix_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.apply_symm_apply, RefPassage.cable_c_apply,
    RefPassage.cable_cinv_apply, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun v => (v.2.2.2, (v.2.2.1, (v.2.1, v.1)))
      invFun := fun u => (u.2.2.2, (u.2.2.1, (u.2.1, u.1)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

variable (laws) in
/-- The cut of the `R` line past a word at `(t, t')`: `c⁻¹ (1 ⊗ E_{t t'}) c`. -/
def lineCut (u : List (Fin R.letters)) (t t' : R.Reg) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K :=
  Matrix.of fun p q => ∑ y, (wordPassage (R.refPassage laws) u).cinv p (y, t) *
    (wordPassage (R.refPassage laws) u).c (y, t') q

/-- The line cut is the identity tensored with a matrix unit, conjugated by the word passage. -/
theorem lineCut_eq (u : List (Fin R.letters)) (t t' : R.Reg) :
    lineCut laws u t t' = (wordPassage (R.refPassage laws) u).cinv *
      ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ Matrix.single t t' 1) *
        (wordPassage (R.refPassage laws) u).c := by
  have h1 : (wordPassage (R.refPassage laws) u).cinv *
      ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ Matrix.single t t' 1) =
      Matrix.of fun p z => if z.2 = t' then (wordPassage (R.refPassage laws) u).cinv p (z.1, t) else 0 := by
    ext p ⟨y, s⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.single_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single y (fun y' _ hy => by simp [hy]) (by simp)]
    rw [Finset.sum_eq_single t (fun s' _ hs => by simp [Ne.symm hs]) (by simp)]
    by_cases hs : s = t'
    · subst hs
      simp
    · simp [hs, Ne.symm hs]
  rw [h1]
  ext p q
  simp only [lineCut, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_eq_single t' (fun s _ hs => by simp [hs]) (by simp)]
  simp

/-- Line cuts multiply as matrix units. -/
theorem lineCut_mul_lineCut (u : List (Fin R.letters)) (t t' n₁ n₂ : R.Reg) :
    lineCut laws u t t' * lineCut laws u n₁ n₂ = if t' = n₁ then lineCut laws u t n₂ else 0 := by
  set Ci := (wordPassage (R.refPassage laws) u).cinv
  set C := (wordPassage (R.refPassage laws) u).c
  have hC : C * Ci = 1 := (wordPassage (R.refPassage laws) u).c_cinv
  have e : Ci * ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ Matrix.single t t' 1) * C *
      (Ci * ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ Matrix.single n₁ n₂ 1) * C) =
      Ci * ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ
        (Matrix.single t t' (1 : L.K) * Matrix.single n₁ n₂ 1)) * C := by
    calc _ = Ci * ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ Matrix.single t t' 1) *
          (C * Ci) * ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ Matrix.single n₁ n₂ 1) *
            C := by simp only [Matrix.mul_assoc]
      _ = Ci * (((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ Matrix.single t t' 1) *
          ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ Matrix.single n₁ n₂ 1)) * C := by
            rw [hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [lineCut_eq, lineCut_eq, e]
  split_ifs with h
  · subst h
    rw [Matrix.single_mul_single_same, mul_one, lineCut_eq]
  · rw [Matrix.single_mul_single_of_ne (1 : L.K) t t' n₁ h 1, Matrix.kronecker_zero, Matrix.mul_zero,
      Matrix.zero_mul]

/-- The slice of a word with leaving wires at the wire index `w`. -/
def wireSlice (u x : List (Fin R.letters)) (w : WordIdx R.letterDim x) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim (u ++ x)) L.K :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = (appendEquiv R.letterDim u x q.2).1 ∧
    (appendEquiv R.letterDim u x q.2).2 = w then 1 else 0

/-- The wire left operator is the line cut times the wire slice. -/
theorem wireLeftOp_eq (u x : List (Fin R.letters)) (n : R.Reg × R.Reg × WordIdx R.letterDim x) :
    wireLeftOp laws u x n = lineCut laws u n.1 n.2.1 * wireSlice u x n.2.2 := by
  ext p q
  simp only [wireLeftOp, lineCut, wireSlice, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_eq_single q.1 (fun s _ hs => by simp [hs]) (by simp)]
  conv_rhs => rw [Finset.sum_eq_single (appendEquiv R.letterDim u x q.2).1 (fun s _ hs => by simp [hs]) (by simp)]
  by_cases hw : (appendEquiv R.letterDim u x q.2).2 = n.2.2
  · simp only [hw, and_self, ite_true, mul_one, Finset.sum_mul]
  · simp [hw]

/-- **Two cuts of the `R` line contract**: `c⁻¹ (1 ⊗ E_{t t'}) c · c⁻¹ (1 ⊗ E_{n₁ n₂}) c π_w = δ_{t' n₁} c⁻¹ (1 ⊗ E_{t n₂}) c π_w`. -/
theorem lineCut_mul_wireLeftOp (u x : List (Fin R.letters)) (t t' : R.Reg) (n : R.Reg × R.Reg × WordIdx R.letterDim x) :
    lineCut laws u t t' * wireLeftOp laws u x n = if t' = n.1 then wireLeftOp laws u x (t, n.2.1, n.2.2) else 0 := by
  rw [wireLeftOp_eq, ← Matrix.mul_assoc, lineCut_mul_lineCut]
  split_ifs
  · rw [wireLeftOp_eq]
  · rw [Matrix.zero_mul]

/-- Casting an index back along associativity regroups the parts. -/
theorem cast_assoc_back {n : ℕ} (dim : Fin n → ℕ) (u₁ u₂ x : List (Fin n)) (a : WordIdx dim u₁)
    (b : WordIdx dim u₂) (w : WordIdx dim x) :
    cast (congrArg (WordIdx dim) (List.append_assoc u₁ u₂ x))
        ((appendEquiv dim (u₁ ++ u₂) x).symm ((appendEquiv dim u₁ u₂).symm (a, b), w)) =
      (appendEquiv dim u₁ (u₂ ++ x)).symm (a, (appendEquiv dim u₂ x).symm (b, w)) := by
  have h := appendEquiv_cast_assoc_split dim u₁ u₂ x a b w
  rw [← h, Equiv.symm_apply_apply, cast_cast, cast_eq]

/-- **The left window operators of an interval from those of its halves** (Section 15): for `f : v u₁ → u₁ x'` and
`g : x' u₂ → u₂ x`, the left window operator of `(1 ⊗ g)(f ⊗ 1)` at `m` is
`∑_{n ∈ R × R × idx(x')} (wireLeftOp u₁ x' n · f̂) ⊠ (wireLeftOp u₂ x m · ĝ)` (entries). -/
theorem wireLeftOp_wire_split {v u₁ x' u₂ x : List (Fin R.letters)} (f : R.OMap (v ++ u₁) (u₁ ++ x'))
    (g : R.OMap (x' ++ u₂) (u₂ ++ x)) (m : R.Reg × R.Reg × WordIdx R.letterDim x) (r : R.Reg)
    (a : WordIdx R.letterDim u₁) (b : WordIdx R.letterDim u₂) (r₁ : R.Reg) (j : WordIdx R.letterDim (v ++ u₁))
    (b₁ : WordIdx R.letterDim u₂) :
    (wireLeftOp laws (u₁ ++ u₂) x m * (atUnit (R.regAlgebra laws) (ocomp laws (otensor laws (oid laws u₁) g)
        (ocast R rfl (List.append_assoc u₁ x' u₂) (otensor laws f (oid laws u₂))))).submatrix
          (fun (k : R.Reg × WordIdx R.letterDim ((u₁ ++ u₂) ++ x)) =>
            (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc u₁ u₂ x)) k.2)) id)
        (r, (appendEquiv R.letterDim u₁ u₂).symm (a, b)) (r₁, (appendEquiv R.letterDim (v ++ u₁) u₂).symm (j, b₁)) =
      ∑ n : R.Reg × R.Reg × WordIdx R.letterDim x',
        (wireLeftOp laws u₁ x' n * atUnit (R.regAlgebra laws) f) (r, a) (r₁, j) *
          (wireLeftOp laws u₂ x m * atUnit (R.regAlgebra laws) g) (n.1, b)
            (n.2.1, (appendEquiv R.letterDim x' u₂).symm (n.2.2, b₁)) := by
  -- expand the left side over `(r₀, a₀, b₀, w₀)`
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hA : ∀ r₀ : R.Reg, (∑ k : WordIdx R.letterDim ((u₁ ++ u₂) ++ x),
      wireLeftOp laws (u₁ ++ u₂) x m (r, (appendEquiv R.letterDim u₁ u₂).symm (a, b)) (r₀, k) *
        (atUnit (R.regAlgebra laws) (ocomp laws (otensor laws (oid laws u₁) g)
          (ocast R rfl (List.append_assoc u₁ x' u₂) (otensor laws f (oid laws u₂))))).submatrix
          (fun (k : R.Reg × WordIdx R.letterDim ((u₁ ++ u₂) ++ x)) =>
            (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc u₁ u₂ x)) k.2)) id (r₀, k)
          (r₁, (appendEquiv R.letterDim (v ++ u₁) u₂).symm (j, b₁))) =
      ∑ a₀, ∑ b₀, ∑ w₀, (∑ t, ∑ t', lineCut laws u₁ t t' (r, a) (r₀, a₀) *
        wireLeftOp laws u₂ x m (t, b) (t', (appendEquiv R.letterDim u₂ x).symm (b₀, w₀))) *
        (∑ n : R.Reg × R.Reg × WordIdx R.letterDim x',
          (wireLeftOp laws u₁ x' n * atUnit (R.regAlgebra laws) f) (r₀, a₀) (r₁, j) *
            atUnit (R.regAlgebra laws) g (n.1, (appendEquiv R.letterDim u₂ x).symm (b₀, w₀))
              (n.2.1, (appendEquiv R.letterDim x' u₂).symm (n.2.2, b₁))) := by
    intro r₀
    rw [← (appendEquiv R.letterDim (u₁ ++ u₂) x).symm.sum_comp, Fintype.sum_prod_type,
      ← (appendEquiv R.letterDim u₁ u₂).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a₀ _
    apply Finset.sum_congr rfl; intro b₀ _
    apply Finset.sum_congr rfl; intro w₀ _
    rw [Matrix.submatrix_apply, id, wireLeftOp_append_apply, cast_assoc_back, atUnit_wire_split]
    rfl
  rw [Finset.sum_congr rfl fun r₀ _ => hA r₀]
  -- the contraction of the two cuts of the `R` line past `u₁`
  have hB : ∀ (t t' : R.Reg) (n : R.Reg × R.Reg × WordIdx R.letterDim x'),
      (∑ r₀, ∑ a₀, lineCut laws u₁ t t' (r, a) (r₀, a₀) *
        (wireLeftOp laws u₁ x' n * atUnit (R.regAlgebra laws) f) (r₀, a₀) (r₁, j)) =
      if t' = n.1 then (wireLeftOp laws u₁ x' (t, n.2.1, n.2.2) * atUnit (R.regAlgebra laws) f) (r, a) (r₁, j)
      else 0 := by
    intro t t' n
    have e : (∑ r₀, ∑ a₀, lineCut laws u₁ t t' (r, a) (r₀, a₀) *
        (wireLeftOp laws u₁ x' n * atUnit (R.regAlgebra laws) f) (r₀, a₀) (r₁, j)) =
        (lineCut laws u₁ t t' * (wireLeftOp laws u₁ x' n * atUnit (R.regAlgebra laws) f)) (r, a) (r₁, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [e, ← Matrix.mul_assoc, lineCut_mul_wireLeftOp]
    split_ifs <;> simp
  have hM : (∑ r₀, ∑ a₀, ∑ b₀, ∑ w₀, (∑ t, ∑ t', lineCut laws u₁ t t' (r, a) (r₀, a₀) *
        wireLeftOp laws u₂ x m (t, b) (t', (appendEquiv R.letterDim u₂ x).symm (b₀, w₀))) *
        (∑ n : R.Reg × R.Reg × WordIdx R.letterDim x',
          (wireLeftOp laws u₁ x' n * atUnit (R.regAlgebra laws) f) (r₀, a₀) (r₁, j) *
            atUnit (R.regAlgebra laws) g (n.1, (appendEquiv R.letterDim u₂ x).symm (b₀, w₀))
              (n.2.1, (appendEquiv R.letterDim x' u₂).symm (n.2.2, b₁)))) =
      ∑ t, ∑ n : R.Reg × R.Reg × WordIdx R.letterDim x', ∑ t', ∑ b₀, ∑ w₀,
        wireLeftOp laws u₂ x m (t, b) (t', (appendEquiv R.letterDim u₂ x).symm (b₀, w₀)) *
          atUnit (R.regAlgebra laws) g (n.1, (appendEquiv R.letterDim u₂ x).symm (b₀, w₀))
            (n.2.1, (appendEquiv R.letterDim x' u₂).symm (n.2.2, b₁)) *
          (∑ r₀, ∑ a₀, lineCut laws u₁ t t' (r, a) (r₀, a₀) *
            (wireLeftOp laws u₁ x' n * atUnit (R.regAlgebra laws) f) (r₀, a₀) (r₁, j)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    simp only [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv
      { toFun := fun (v : R.Reg × WordIdx R.letterDim u₁ × WordIdx R.letterDim u₂ × WordIdx R.letterDim x ×
            (R.Reg × R.Reg × WordIdx R.letterDim x') × R.Reg × R.Reg) =>
          (v.2.2.2.2.2.1, (v.2.2.2.2.1, (v.2.2.2.2.2.2, (v.2.2.1, (v.2.2.2.1, (v.1, v.2.1))))))
        invFun := fun (u : R.Reg × (R.Reg × R.Reg × WordIdx R.letterDim x') × R.Reg × WordIdx R.letterDim u₂ ×
            WordIdx R.letterDim x × R.Reg × WordIdx R.letterDim u₁) =>
          (u.2.2.2.2.2.1, (u.2.2.2.2.2.2, (u.2.2.2.1, (u.2.2.2.2.1, (u.2.1, (u.1, u.2.2.1))))))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    intro v
    obtain ⟨r₀, a₀, b₀, w₀, n, t, t'⟩ := v
    simp only [Equiv.coe_fn_mk]
    ring
  rw [hM]
  simp only [hB, mul_ite, mul_zero]
  have hC : ∀ (t : R.Reg) (n : R.Reg × R.Reg × WordIdx R.letterDim x'),
      (∑ t', ∑ b₀, ∑ w₀, if t' = n.1 then
        wireLeftOp laws u₂ x m (t, b) (t', (appendEquiv R.letterDim u₂ x).symm (b₀, w₀)) *
          atUnit (R.regAlgebra laws) g (n.1, (appendEquiv R.letterDim u₂ x).symm (b₀, w₀))
            (n.2.1, (appendEquiv R.letterDim x' u₂).symm (n.2.2, b₁)) *
          (wireLeftOp laws u₁ x' (t, n.2.1, n.2.2) * atUnit (R.regAlgebra laws) f) (r, a) (r₁, j) else 0) =
      ∑ b₀, ∑ w₀, wireLeftOp laws u₂ x m (t, b) (n.1, (appendEquiv R.letterDim u₂ x).symm (b₀, w₀)) *
          atUnit (R.regAlgebra laws) g (n.1, (appendEquiv R.letterDim u₂ x).symm (b₀, w₀))
            (n.2.1, (appendEquiv R.letterDim x' u₂).symm (n.2.2, b₁)) *
          (wireLeftOp laws u₁ x' (t, n.2.1, n.2.2) * atUnit (R.regAlgebra laws) f) (r, a) (r₁, j) := by
    intro t n
    rw [Finset.sum_eq_single n.1 (fun t' _ ht => by simp [ht]) (by simp)]
    simp
  simp only [hC]
  -- the right side
  have hR : ∀ n' : R.Reg × R.Reg × WordIdx R.letterDim x',
      (wireLeftOp laws u₁ x' n' * atUnit (R.regAlgebra laws) f) (r, a) (r₁, j) *
          (wireLeftOp laws u₂ x m * atUnit (R.regAlgebra laws) g) (n'.1, b)
            (n'.2.1, (appendEquiv R.letterDim x' u₂).symm (n'.2.2, b₁)) =
        ∑ t'', ∑ b₀, ∑ w₀, wireLeftOp laws u₂ x m (n'.1, b) (t'', (appendEquiv R.letterDim u₂ x).symm (b₀, w₀)) *
          atUnit (R.regAlgebra laws) g (t'', (appendEquiv R.letterDim u₂ x).symm (b₀, w₀))
            (n'.2.1, (appendEquiv R.letterDim x' u₂).symm (n'.2.2, b₁)) *
          (wireLeftOp laws u₁ x' n' * atUnit (R.regAlgebra laws) f) (r, a) (r₁, j) := by
    intro n'
    rw [Matrix.mul_apply (M := wireLeftOp laws u₂ x m), Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t'' _
    rw [← (appendEquiv R.letterDim u₂ x).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b₀ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w₀ _
    ring
  rw [Finset.sum_congr rfl fun n' _ => hR n']
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun v => ((v.1, v.2.1.2.1, v.2.1.2.2), (v.2.1.1, v.2.2))
      invFun := fun u => (u.1.1, ((u.2.1, u.1.2.1, u.1.2.2), u.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
