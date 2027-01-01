module

public import SymPlGH.Problem.Masked.MaskedFineMultiplication
public import SymPlGH.Problem.Masked.MaskedHadamardClassRefinement
public import SymPlGH.Core.SupportedFrobeniusProduct
public import SymPlGH.Core.HermitianProjectionCoordinates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre of the fine host (Corollary 15.10 and Lemma 15.16)

See Corollary 15.10 and Lemma 15.16.

At two double Hadamard forms `F` (rows of `H` in left fine classes `λ ∈ S`, columns in right outer
classes) and `G` (the same for `Hᵀ`), whose fine classes refine the opposite outer classes:

* `MaskedDoubleHadamardForm.sum_outer_mul_star_eq_zero`, `sum_fine_mul_star_eq_zero`: rows of different
  fine classes are orthogonal on every outer column class, and columns of different outer classes on every
  fine row class;
* `fineLeftOuter`, `fineRightOuter`, `fineClassPair`: the outer corners `z^L_I`, `z^R_J` and the class-pair
  units `z_c = z^L_I z^R_J`; `fineRowCorner_comm_rightOuter`, `fineColumnCorner_comm_leftOuter` (Corollary 15.10),
  `fineClassPair_mul`, `sum_fineClassPair`, `trace_fineClassPair` (`Tr z_c = |T| |S| / q`);
* `fineHostMat w = Σ w(μ,λ) Q'_μ P_λ`: an injective algebra map from the fine host (`fineHostMultiplication`)
  into the matrices (`fineHostMat_injective`, `fineHostMat_mul`), with values in the class-pair corners
  (`fineClassPair_sandwich`); by dimension (`finrank_classPairCorners_le`) it fills them
  (Lemma 15.16; `range_fineHostMatLin`);
* `corner_scalar_of_commute`: an operator commuting with a full corner is scalar on it;
* `fineClassPairVec`: the class-pair unit as the indicator vector of its label pairs, read as `z_c`
  (`fineHostMat_fineClassPairVec`);
* `fineHostMultiplication_centre`: **the centre of the fine host** is spanned by the class-pair units: an
  element is central iff its coefficients depend only on the pair of outer classes.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

section Reindex

/-- A sum over one fibre of the second coordinate of a numbering. -/
theorem sum_filter_snd_eq {I W A : Type} [Fintype I] [Fintype W] [DecidableEq A] (e : I ≃ W × A) (a : A)
    (f : I → ℂ) : ∑ j ∈ Finset.univ.filter (fun j => (e j).2 = a), f j = ∑ w : W, f (e.symm (w, a)) := by
  refine Finset.sum_bij (fun j _ => (e j).1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact e.injective (Prod.ext hw (hj₁.trans hj₂.symm))
  · intro w _
    exact ⟨e.symm (w, a), by simp, by simp⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj' : e.symm ((e j).1, a) = j := by
      rw [← hj]
      exact e.symm_apply_apply j
    rw [hj']

/-- A sum over one fibre of the first coordinate of a numbering. -/
theorem sum_filter_fst_eq {I W A : Type} [Fintype I] [Fintype A] [DecidableEq W] (e : I ≃ W × A) (w : W)
    (f : I → ℂ) : ∑ j ∈ Finset.univ.filter (fun j => (e j).1 = w), f j = ∑ a : A, f (e.symm (w, a)) := by
  refine Finset.sum_bij (fun j _ => (e j).2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact e.injective (Prod.ext (hj₁.trans hj₂.symm) ha)
  · intro a _
    exact ⟨e.symm (w, a), by simp, by simp⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj' : e.symm (w, (e j).2) = j := by
      rw [← hj]
      exact e.symm_apply_apply j
    rw [hj']

end Reindex

section Orthogonal

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **Rows of different fine classes are orthogonal on every outer column class** (Corollary 15.10):
`Σ_(j ∈ J) H(x, j) conj H(y, j) = 0` when `x` and `y` lie in different fine row classes. -/
theorem MaskedDoubleHadamardForm.sum_outer_mul_star_eq_zero (F : MaskedDoubleHadamardForm C) {x y : I}
    (h : (C.row x).2 ≠ (C.row y).2) (J : Fin (Fintype.card I / S.card)) :
    ∑ j ∈ Finset.univ.filter (fun j => (C.column j).1 = J), H x j * star (H y j) = 0 := by
  rw [sum_filter_fst_eq C.column J]
  have term : ∀ s : S, H x (C.column.symm (J, s)) * star (H y (C.column.symm (J, s))) =
      (H x C.anchor.val * star (H y C.anchor.val) *
        (F.rowFactor (C.row x).2 (C.row x).1 J * star (F.rowFactor (C.row y).2 (C.row y).1 J))) *
        (F.columnFactor J (C.row x).2 s * star (F.columnFactor J (C.row y).2 s)) := by
    intro s
    rw [F.exactValue x, F.exactValue y]
    simp only [Equiv.apply_symm_apply, star_mul]
    ring
  simp only [term, ← Finset.mul_sum]
  have had := (F.columnHadamard J).mul_conjTranspose
  have entry := congrFun (congrFun had (C.row x).2) (C.row y).2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, h,
    ite_false, smul_zero] at entry
  rw [show ∑ s : S, F.columnFactor J (C.row x).2 s * star (F.columnFactor J (C.row y).2 s) = 0 from entry,
    mul_zero]

/-- **Columns of different outer classes are orthogonal on every fine row class** (Corollary 15.10):
`Σ_(x ∈ λ) H(x, j) conj H(x, j') = 0` when `j` and `j'` lie in different outer column classes (the factor
`K_λ` is a Hadamard matrix and the row gauge is unimodular). -/
theorem MaskedDoubleHadamardForm.sum_fine_mul_star_eq_zero (F : MaskedDoubleHadamardForm C)
    (hadamard : H.IsHadamard) {j j' : I} (h : (C.column j).1 ≠ (C.column j').1) (l : S) :
    ∑ x ∈ Finset.univ.filter (fun x => (C.row x).2 = l), H x j * star (H x j') = 0 := by
  rw [sum_filter_snd_eq C.row l]
  have term : ∀ w : Fin (Fintype.card I / S.card),
      H (C.row.symm (w, l)) j * star (H (C.row.symm (w, l)) j') =
        (star (H (C.row.symm (w, l)) C.anchor.val) * H (C.row.symm (w, l)) C.anchor.val) *
          (F.columnFactor (C.column j).1 l (C.column j).2 *
            star (F.columnFactor (C.column j').1 l (C.column j').2)) *
          (F.rowFactor l w (C.column j).1 * star (F.rowFactor l w (C.column j').1)) := by
    intro w
    rw [F.exactValue _ j, F.exactValue _ j']
    simp only [Equiv.apply_symm_apply, star_mul]
    ring
  have unit : ∀ w : Fin (Fintype.card I / S.card),
      star (H (C.row.symm (w, l)) C.anchor.val) * H (C.row.symm (w, l)) C.anchor.val = 1 :=
    fun w => Unitary.star_mul_self_of_mem (hadamard.apply_mem _ _)
  simp only [term, unit, one_mul, ← Finset.mul_sum]
  have had := (F.rowHadamard l).conjTranspose_mul
  have entry := congrFun (congrFun had (C.column j').1) (C.column j).1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    Ne.symm h, ite_false, smul_zero] at entry
  rw [show ∑ w, F.rowFactor l w (C.column j).1 * star (F.rowFactor l w (C.column j').1) = 0 by
    rw [← entry]
    exact Finset.sum_congr rfl fun w _ => mul_comm _ _, mul_zero]

end Orthogonal

section CornerCentre

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The centre of a full corner is the scalars**: an operator commuting with every `z Y z`, `z` a
Hermitian projection, is a scalar on the range of `z`. -/
theorem corner_scalar_of_commute {z X : Matrix ι ι ℂ} (hz : z * z = z) (hza : zᴴ = z)
    (hX : ∀ Y : Matrix ι ι ℂ, X * (z * Y * z) = z * Y * z * X) : ∃ a : ℂ, z * X * z = a • z := by
  obtain ⟨d, W, iso, rng⟩ := hermitianProjection_coordinates z hz hza
  set B := Wᴴ * X * W
  have hB : ∀ E : Matrix (Fin d) (Fin d) ℂ, B * E = E * B := by
    intro E
    have hzY : z * (W * E * Wᴴ) * z = W * E * Wᴴ := by
      rw [← rng]
      calc W * Wᴴ * (W * E * Wᴴ) * (W * Wᴴ) = W * (Wᴴ * W) * E * (Wᴴ * W) * Wᴴ := by
            simp only [Matrix.mul_assoc]
        _ = W * E * Wᴴ := by rw [iso, Matrix.mul_one, Matrix.mul_one]
    have h := hX (W * E * Wᴴ)
    rw [hzY] at h
    calc B * E = Wᴴ * X * W * E * (Wᴴ * W) := by rw [iso, Matrix.mul_one]
      _ = Wᴴ * (X * (W * E * Wᴴ)) * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (W * E * Wᴴ * X) * W := by rw [h]
      _ = (Wᴴ * W) * E * (Wᴴ * X * W) := by simp only [Matrix.mul_assoc]
      _ = E * B := by rw [iso, Matrix.one_mul]
  obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_of_commute_single (M := B) fun i j _ => (hB _).symm
  refine ⟨a, ?_⟩
  have hBa : B = a • 1 := by
    rw [← ha]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  calc z * X * z = W * B * Wᴴ := by rw [← rng]; simp only [B, Matrix.mul_assoc]
    _ = a • z := by rw [hBa, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, rng]

end CornerCentre

section Corners

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S) (D : MaskedHadamardClassNumbering Hᵀ T)

/-- The entries of a fine row corner: the diagonal projection onto the rows of the class. -/
theorem fineRowCorner_apply (a : S) (x z : Fin q) :
    fineRowCorner C a x z = if x = z ∧ (C.row x).2 = a then 1 else 0 := by
  have key : ∀ w, (x = C.row.symm (w, a) ∧ z = C.row.symm (w, a)) ↔
      (w = (C.row x).1 ∧ ((C.row x).2 = a ∧ x = z)) := by
    intro w
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : C.row x = (w, a) := by rw [h1]; exact C.row.apply_symm_apply _
      exact ⟨(congrArg Prod.fst h3).symm, congrArg Prod.snd h3, h1.trans h2.symm⟩
    · rintro ⟨hw, ha, hxz⟩
      have hx : C.row.symm (w, a) = x := by
        rw [hw, ← ha]
        exact C.row.symm_apply_apply x
      exact ⟨hx.symm, hxz ▸ hx.symm⟩
  simp only [fineRowCorner, Matrix.sum_apply, checkerboardRowProjection_apply, key, ite_and]
  rw [Finset.sum_ite_eq' Finset.univ ((C.row x).1)]
  simp only [Finset.mem_univ, ite_true]
  by_cases hxz : x = z
  · subst hxz
    by_cases ha : (C.row x).2 = a <;> simp [ha]
  · simp [hxz]

/-- The entries of a fine column corner: `q⁻¹ Σ_(j ∈ μ) H(x, j) conj H(z, j)`. -/
theorem fineColumnCorner_apply (b : T) (x z : Fin q) :
    fineColumnCorner D b x z = (Fintype.card (Fin q) : ℂ)⁻¹ *
      ∑ j ∈ Finset.univ.filter (fun j => (D.row j).2 = b), H x j * star (H z j) := by
  rw [sum_filter_snd_eq D.row b, Finset.mul_sum]
  simp only [fineColumnCorner, Matrix.sum_apply, checkerboardColumnProjection_apply]

/-- **The left outer corner** `z^L_I`: the sum of the fine row corners of the left fine classes in the
left outer class `I` (Corollary 15.10). -/
def fineLeftOuter (i : Fin (Fintype.card (Fin q) / T.card)) : Matrix (Fin q) (Fin q) ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a : S => C.outerOfFine D a = i), fineRowCorner C a

/-- **The right outer corner** `z^R_J`: the sum of the fine column corners of the right fine classes in
the right outer class `J` (Corollary 15.10). -/
def fineRightOuter (j : Fin (Fintype.card (Fin q) / S.card)) : Matrix (Fin q) (Fin q) ℂ :=
  ∑ b ∈ Finset.univ.filter (fun b : T => D.outerOfFine C b = j), fineColumnCorner D b

variable {C D}

/-- The left outer corner is the diagonal projection onto the rows of the left outer class. -/
theorem fineLeftOuter_apply
    (hC : ∀ a b, (C.row a).2 = (C.row b).2 → (D.column a).1 = (D.column b).1)
    (i : Fin (Fintype.card (Fin q) / T.card)) (x z : Fin q) :
    fineLeftOuter C D i x z = if x = z ∧ (D.column x).1 = i then 1 else 0 := by
  rw [fineLeftOuter, Matrix.sum_apply]
  simp only [fineRowCorner_apply]
  rw [Finset.sum_filter]
  by_cases hxz : x = z
  · subst hxz
    simp only [true_and]
    have hsw : ∀ a : S, (if C.outerOfFine D a = i then (if (C.row x).2 = a then (1 : ℂ) else 0) else 0) =
        if (C.row x).2 = a then (if C.outerOfFine D a = i then 1 else 0) else 0 := by
      intro a
      split_ifs <;> rfl
    simp only [hsw]
    rw [Finset.sum_ite_eq Finset.univ ((C.row x).2)]
    simp only [Finset.mem_univ, ite_true]
    rw [C.outerOfFine_read D hC x]
  · simp [hxz]

/-- The right outer corner is `q⁻¹ H P_J H^*` with `P_J` the columns of the right outer class. -/
theorem fineRightOuter_apply
    (hD : ∀ a b, (D.row a).2 = (D.row b).2 → (C.column a).1 = (C.column b).1)
    (j : Fin (Fintype.card (Fin q) / S.card)) (x z : Fin q) :
    fineRightOuter C D j x z = (Fintype.card (Fin q) : ℂ)⁻¹ *
      ∑ j' ∈ Finset.univ.filter (fun j' => (C.column j').1 = j), H x j' * star (H z j') := by
  rw [fineRightOuter, Matrix.sum_apply]
  simp only [fineColumnCorner_apply, ← Finset.mul_sum]
  congr 1
  have hread : ∀ j' : Fin q, D.outerOfFine C (D.row j').2 = (C.column j').1 := D.outerOfFine_read C hD
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun j' => (C.column j').1 = j))
    (t := Finset.univ.filter (fun b : T => D.outerOfFine C b = j)) (g := fun j' => (D.row j').2)
    (fun j' hj' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      rw [hread, hj'])]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨by rw [← hread, h, hb], h⟩
  · exact fun h => h.2

variable (C D)

theorem fineRowCorner_mul_apply (a : S) (M : Matrix (Fin q) (Fin q) ℂ) (x z : Fin q) :
    (fineRowCorner C a * M) x z = if (C.row x).2 = a then M x z else 0 := by
  rw [Matrix.mul_apply]
  simp only [fineRowCorner_apply, ite_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ x]
  simp

theorem mul_fineRowCorner_apply (a : S) (M : Matrix (Fin q) (Fin q) ℂ) (x z : Fin q) :
    (M * fineRowCorner C a) x z = if (C.row z).2 = a then M x z else 0 := by
  rw [Matrix.mul_apply]
  simp only [fineRowCorner_apply, ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ z]
  simp only [Finset.mem_univ, ite_true]

theorem fineLeftOuter_mul_apply
    (hC : ∀ a b, (C.row a).2 = (C.row b).2 → (D.column a).1 = (D.column b).1)
    (i : Fin (Fintype.card (Fin q) / T.card)) (M : Matrix (Fin q) (Fin q) ℂ) (x z : Fin q) :
    (fineLeftOuter C D i * M) x z = if (D.column x).1 = i then M x z else 0 := by
  rw [Matrix.mul_apply]
  simp only [fineLeftOuter_apply hC, ite_and, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ x]
  simp

theorem mul_fineLeftOuter_apply
    (hC : ∀ a b, (C.row a).2 = (C.row b).2 → (D.column a).1 = (D.column b).1)
    (i : Fin (Fintype.card (Fin q) / T.card)) (M : Matrix (Fin q) (Fin q) ℂ) (x z : Fin q) :
    (M * fineLeftOuter C D i) x z = if (D.column z).1 = i then M x z else 0 := by
  rw [Matrix.mul_apply]
  simp only [fineLeftOuter_apply hC, ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ z]
  simp only [Finset.mem_univ, ite_true]

/-- **`P_λ` commutes with every `z^R_J`** (Corollary 15.10). -/
theorem fineRowCorner_comm_rightOuter (F : MaskedDoubleHadamardForm C)
    (hD : ∀ a b, (D.row a).2 = (D.row b).2 → (C.column a).1 = (C.column b).1)
    (a : S) (j : Fin (Fintype.card (Fin q) / S.card)) :
    fineRowCorner C a * fineRightOuter C D j = fineRightOuter C D j * fineRowCorner C a := by
  ext x z
  rw [fineRowCorner_mul_apply, mul_fineRowCorner_apply]
  by_cases hxz : (C.row x).2 = (C.row z).2
  · rw [hxz]
  · have h0 : fineRightOuter C D j x z = 0 := by
      rw [fineRightOuter_apply hD, F.sum_outer_mul_star_eq_zero hxz, mul_zero]
    rw [h0]
    simp

/-- **`Q'_μ` commutes with every `z^L_I`** (Corollary 15.10). -/
theorem fineColumnCorner_comm_leftOuter (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard)
    (hC : ∀ a b, (C.row a).2 = (C.row b).2 → (D.column a).1 = (D.column b).1)
    (b : T) (i : Fin (Fintype.card (Fin q) / T.card)) :
    fineColumnCorner D b * fineLeftOuter C D i = fineLeftOuter C D i * fineColumnCorner D b := by
  ext x z
  rw [fineLeftOuter_mul_apply C D hC, mul_fineLeftOuter_apply C D hC]
  by_cases hxz : (D.column x).1 = (D.column z).1
  · rw [hxz]
  · have h0 : fineColumnCorner D b x z = 0 := by
      rw [fineColumnCorner_apply]
      have e := G.sum_fine_mul_star_eq_zero hadamard.transpose hxz b
      simp only [Matrix.transpose_apply] at e
      rw [e, mul_zero]
    rw [h0]
    simp

section Laws

variable (hC : ∀ a b, (C.row a).2 = (C.row b).2 → (D.column a).1 = (D.column b).1)
  (hD : ∀ a b, (D.row a).2 = (D.row b).2 → (C.column a).1 = (C.column b).1)

include hC in
theorem fineLeftOuter_conjTranspose (i : Fin (Fintype.card (Fin q) / T.card)) :
    (fineLeftOuter C D i)ᴴ = fineLeftOuter C D i := by
  ext x z
  rw [Matrix.conjTranspose_apply, fineLeftOuter_apply hC, fineLeftOuter_apply hC]
  by_cases hxz : x = z
  · subst hxz
    split_ifs <;> simp
  · simp [hxz, Ne.symm hxz]

include hC in
theorem fineLeftOuter_mul (i i' : Fin (Fintype.card (Fin q) / T.card)) :
    fineLeftOuter C D i * fineLeftOuter C D i' = if i = i' then fineLeftOuter C D i else 0 := by
  ext x z
  rw [fineLeftOuter_mul_apply C D hC]
  by_cases h : i = i'
  · subst h
    simp only [ite_true, fineLeftOuter_apply hC]
    by_cases hx : (D.column x).1 = i <;> simp [hx]
  · simp only [h, ite_false, Matrix.zero_apply, fineLeftOuter_apply hC]
    by_cases hx : (D.column x).1 = i
    · simp [hx, h]
    · simp [hx]

include hC in
theorem sum_fineLeftOuter : ∑ i, fineLeftOuter C D i = 1 := by
  ext x z
  rw [Matrix.sum_apply]
  simp only [fineLeftOuter_apply hC, ite_and, Matrix.one_apply]
  by_cases hxz : x = z
  · subst hxz
    simp
  · simp [hxz]

theorem fineColumnCorner_conjTranspose (b : T) : (fineColumnCorner D b)ᴴ = fineColumnCorner D b := by
  ext x z
  rw [Matrix.conjTranspose_apply, fineColumnCorner_apply, fineColumnCorner_apply, star_mul', star_sum,
    star_inv₀, star_natCast]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [star_mul', star_star, mul_comm]

theorem fineRightOuter_conjTranspose (j : Fin (Fintype.card (Fin q) / S.card)) :
    (fineRightOuter C D j)ᴴ = fineRightOuter C D j := by
  rw [fineRightOuter, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun b _ => fineColumnCorner_conjTranspose D b

theorem fineRightOuter_mul (hadamard : H.IsHadamard) (j j' : Fin (Fintype.card (Fin q) / S.card)) :
    fineRightOuter C D j * fineRightOuter C D j' = if j = j' then fineRightOuter C D j else 0 := by
  rw [fineRightOuter, fineRightOuter, Finset.sum_mul]
  simp only [Finset.mul_sum, fineColumnCorner_mul D hadamard]
  by_cases h : j = j'
  · subst h
    simp only [ite_true]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_ite_eq, ite_eq_left hb]
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun b' hb' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
    have hbb : b ≠ b' := fun e => h (hb.symm.trans (e ▸ hb'))
    simp [hbb]

theorem sum_fineRightOuter (hadamard : H.IsHadamard) : ∑ j, fineRightOuter C D j = 1 := by
  rw [← sum_fineColumnCorner D hadamard]
  simp only [fineRightOuter]
  exact Finset.sum_fiberwise Finset.univ (fun b : T => D.outerOfFine C b) (fineColumnCorner D)

include hD in
theorem fineLeftOuter_comm_rightOuter (F : MaskedDoubleHadamardForm C)
    (i : Fin (Fintype.card (Fin q) / T.card)) (j : Fin (Fintype.card (Fin q) / S.card)) :
    fineLeftOuter C D i * fineRightOuter C D j = fineRightOuter C D j * fineLeftOuter C D i := by
  rw [fineLeftOuter, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => fineRowCorner_comm_rightOuter C D F hD a j

theorem fineRightOuter_mul_column (hadamard : H.IsHadamard) {b : T}
    {j : Fin (Fintype.card (Fin q) / S.card)} (hb : D.outerOfFine C b = j) :
    fineRightOuter C D j * fineColumnCorner D b = fineColumnCorner D b := by
  rw [fineRightOuter, Finset.sum_mul]
  simp only [fineColumnCorner_mul D hadamard]
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [hb])]

theorem column_mul_fineRightOuter (hadamard : H.IsHadamard) {b : T}
    {j : Fin (Fintype.card (Fin q) / S.card)} (hb : D.outerOfFine C b = j) :
    fineColumnCorner D b * fineRightOuter C D j = fineColumnCorner D b := by
  have h := congrArg Matrix.conjTranspose (fineRightOuter_mul_column C D hadamard hb)
  rwa [Matrix.conjTranspose_mul, fineRightOuter_conjTranspose, fineColumnCorner_conjTranspose] at h

theorem fineLeftOuter_mul_row {a : S} {i : Fin (Fintype.card (Fin q) / T.card)}
    (ha : C.outerOfFine D a = i) : fineLeftOuter C D i * fineRowCorner C a = fineRowCorner C a := by
  rw [fineLeftOuter, Finset.sum_mul]
  simp only [fineRowCorner_mul C]
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [ha])]

theorem row_mul_fineLeftOuter {a : S} {i : Fin (Fintype.card (Fin q) / T.card)}
    (ha : C.outerOfFine D a = i) : fineRowCorner C a * fineLeftOuter C D i = fineRowCorner C a := by
  rw [fineLeftOuter, Finset.mul_sum]
  simp only [fineRowCorner_mul C]
  rw [Finset.sum_ite_eq, ite_eq_left (by simp [ha])]

/-- **The class-pair unit** `z_(I,J) = z^L_I z^R_J` (Corollary 15.10). -/
def fineClassPair (c : Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) :
    Matrix (Fin q) (Fin q) ℂ :=
  fineLeftOuter C D c.1 * fineRightOuter C D c.2

include hC hD in
theorem fineClassPair_mul (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (c c' : Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) :
    fineClassPair C D c * fineClassPair C D c' = if c = c' then fineClassPair C D c else 0 := by
  unfold fineClassPair
  calc fineLeftOuter C D c.1 * fineRightOuter C D c.2 * (fineLeftOuter C D c'.1 * fineRightOuter C D c'.2)
      = fineLeftOuter C D c.1 * (fineRightOuter C D c.2 * fineLeftOuter C D c'.1) *
          fineRightOuter C D c'.2 := by simp only [Matrix.mul_assoc]
    _ = fineLeftOuter C D c.1 * fineLeftOuter C D c'.1 *
          (fineRightOuter C D c.2 * fineRightOuter C D c'.2) := by
        rw [← fineLeftOuter_comm_rightOuter C D hD F]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [fineLeftOuter_mul C D hC, fineRightOuter_mul C D hadamard]
        by_cases h1 : c.1 = c'.1 <;> by_cases h2 : c.2 = c'.2
        · have : c = c' := Prod.ext h1 h2
          simp [this]
        · have : c ≠ c' := fun e => h2 (e ▸ rfl)
          simp [h2, this]
        · have : c ≠ c' := fun e => h1 (e ▸ rfl)
          simp [h1, this]
        · have : c ≠ c' := fun e => h1 (e ▸ rfl)
          simp [h1, this]

include hC in
theorem sum_fineClassPair (hadamard : H.IsHadamard) : ∑ c, fineClassPair C D c = 1 := by
  simp only [fineClassPair, Fintype.sum_prod_type, ← Finset.mul_sum, sum_fineRightOuter C D hadamard,
    Matrix.mul_one, sum_fineLeftOuter C D hC]

include hC hD in
/-- **`Q'_μ P_λ` lies in the corner of its class pair** (Lemma 15.16): `z_c Q'_μ P_λ z_c = Q'_μ P_λ` for
`c = (I(λ), J(μ))`. -/
theorem fineClassPair_sandwich (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D)
    (hadamard : H.IsHadamard) (b : T) (a : S) :
    fineClassPair C D (C.outerOfFine D a, D.outerOfFine C b) * (fineColumnCorner D b * fineRowCorner C a) *
        fineClassPair C D (C.outerOfFine D a, D.outerOfFine C b) =
      fineColumnCorner D b * fineRowCorner C a := by
  set zL := fineLeftOuter C D (C.outerOfFine D a)
  set zR := fineRightOuter C D (D.outerOfFine C b)
  set Q := fineColumnCorner D b
  set P := fineRowCorner C a
  have h_rq : zR * Q = Q := fineRightOuter_mul_column C D hadamard rfl
  have hQR : Q * zR = Q := column_mul_fineRightOuter C D hadamard rfl
  have hLP : zL * P = P := fineLeftOuter_mul_row C D rfl
  have hPL : P * zL = P := row_mul_fineLeftOuter C D rfl
  have hQL : Q * zL = zL * Q := fineColumnCorner_comm_leftOuter C D G hadamard hC b _
  have hPR : P * zR = zR * P := fineRowCorner_comm_rightOuter C D F hD a _
  change zL * zR * (Q * P) * (zL * zR) = Q * P
  calc zL * zR * (Q * P) * (zL * zR) = zL * (zR * Q) * P * zL * zR := by simp only [Matrix.mul_assoc]
    _ = (zL * Q) * (P * zL) * zR := by rw [h_rq]; simp only [Matrix.mul_assoc]
    _ = Q * (zL * P) * zR := by rw [hPL, ← hQL]; simp only [Matrix.mul_assoc]
    _ = Q * (P * zR) := by rw [hLP, Matrix.mul_assoc]
    _ = (Q * zR) * P := by rw [hPR, Matrix.mul_assoc]
    _ = Q * P := by rw [hQR]

end Laws

/-- **The fine host in the matrices of the core** (Lemma 15.16): `w ↦ Σ_(μ,λ) w(μ,λ) Q'_μ P_λ`. -/
def fineHostMat (w : Matrix (T × S) Unit ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  ∑ u, w u () • (fineColumnCorner D u.1 * fineRowCorner C u.2)

include C D in
theorem fineHostRoot_ne_zero (hadamard : H.IsHadamard) : fineHostRoot S T ≠ 0 := by
  intro h
  have overlap := fineCorners_trace C D hadamard C.anchor D.anchor
  rw [← fineHostRoot_sq] at overlap
  rw [h, star_zero, zero_mul, zero_mul] at overlap
  exact zero_ne_one overlap

theorem vec_fineHostMat (w : Matrix (T × S) Unit ℂ) (x : Fin q × Fin q) :
    fineHostRoot S T * (fineHostMat C D w).vec x =
      (projectionProductChart (fineHostRoot S T) (fineColumnCorner D) (fineRowCorner C) * w) x () := by
  simp only [fineHostMat, Matrix.vec, Matrix.mul_apply, projectionProductChart, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The fine host embeds in the matrices** (Lemma 15.16; `G` is an isometry). -/
theorem fineHostMat_injective (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D)
    (hadamard : H.IsHadamard) {w : Matrix (T × S) Unit ℂ} (hw : fineHostMat C D w = 0) : w = 0 := by
  set J := projectionProductChart (fineHostRoot S T) (fineColumnCorner D) (fineRowCorner C)
  have iso : Jᴴ * J = 1 := (fineHostProductCharts F G hadamard (fineHostRoot S T) (fineHostRoot_sq S T)).1
  have hJ : J * w = 0 := by
    ext x u
    cases u
    rw [← vec_fineHostMat C D w x, hw]
    simp [Matrix.vec]
  calc w = Jᴴ * J * w := by rw [iso, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, hJ, Matrix.mul_zero]

/-- The product of two basis elements of the fine host in the matrices of the core (Lemma 15.16). -/
theorem fineHostBasis_mul (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D)
    (hadamard : H.IsHadamard) (u v : T × S) :
    fineColumnCorner D u.1 * fineRowCorner C u.2 * (fineColumnCorner D v.1 * fineRowCorner C v.2) =
      ((doubleFineFourCycle C D).map (starRingEnd ℂ)) (u.1, v.2) (u.2, v.1) •
        (fineColumnCorner D u.1 * fineRowCorner C v.2) := by
  have h := fineHostBasis_product F G hadamard u v
  simp only [fineHostBasis, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  have hs := fineHostRoot_ne_zero C D hadamard
  rw [show (fineHostRoot S T)⁻¹ * (fineHostRoot S T * fineHostRoot S T) = fineHostRoot S T by
    field_simp, mul_comm _ (fineHostRoot S T), ← smul_smul] at h
  exact smul_right_injective _ hs h

/-- The entries of `w ↦ m (w ⊗ ·)` applied to `v`, for the fine product. -/
theorem fineHostMultiplication_apply (w v : Matrix (T × S) Unit ℂ) (out : T × S) :
    (fineHostMultiplication C D * insertLeftUnit w * v) out () =
      ∑ p : T × S, ∑ r : T × S, (if out = (p.1, r.2) then
        ((doubleFineFourCycle C D).map (starRingEnd ℂ)) out (p.2, r.1) else 0) * w p () * v r () := by
  have hins : ∀ (p p' r : T × S), insertLeftUnit w (p, p') r = w p () * (if p' = r then 1 else 0) := by
    intro p p' r
    simp only [insertLeftUnit, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hL : ∀ r : T × S, (fineHostMultiplication C D * insertLeftUnit w) out r =
      ∑ p : T × S, fineHostMultiplication C D out (p, r) * w p () := by
    intro r
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hins, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply]
  simp only [hL, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  simp only [fineHostMultiplication, Matrix.of_apply]

/-- **The fine host is an algebra of matrices** (Lemma 15.16): the product of the fine host is the matrix
product. -/
theorem fineHostMat_mul (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D)
    (hadamard : H.IsHadamard) (w v : Matrix (T × S) Unit ℂ) :
    fineHostMat C D (fineHostMultiplication C D * insertLeftUnit w * v) =
      fineHostMat C D w * fineHostMat C D v := by
  set W' := (doubleFineFourCycle C D).map (starRingEnd ℂ)
  have lhs : fineHostMat C D (fineHostMultiplication C D * insertLeftUnit w * v) =
      ∑ p : T × S, ∑ r : T × S, (w p () * v r () * W' (p.1, r.2) (p.2, r.1)) •
        (fineColumnCorner D p.1 * fineRowCorner C r.2) := by
    rw [fineHostMat]
    simp only [fineHostMultiplication_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (p.1, r.2)]
    · simp only [ite_true]
      congr 1
      ring
    · intro out _ hout
      simp [hout]
    · simp
  have rhs : fineHostMat C D w * fineHostMat C D v =
      ∑ p : T × S, ∑ r : T × S, (w p () * v r () * W' (p.1, r.2) (p.2, r.1)) •
        (fineColumnCorner D p.1 * fineRowCorner C r.2) := by
    rw [fineHostMat, fineHostMat, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mul_smul_comm, fineHostBasis_mul C D F G hadamard, smul_smul]
  rw [lhs, rhs]

section Span

variable (hC : ∀ a b, (C.row a).2 = (C.row b).2 → (D.column a).1 = (D.column b).1)
  (hD : ∀ a b, (D.row a).2 = (D.row b).2 → (C.column a).1 = (C.column b).1)
  (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard)

include hC hD F in
theorem fineClassPair_conjTranspose
    (c : Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) :
    (fineClassPair C D c)ᴴ = fineClassPair C D c := by
  rw [fineClassPair, Matrix.conjTranspose_mul, fineRightOuter_conjTranspose, fineLeftOuter_conjTranspose C D hC,
    ← fineLeftOuter_comm_rightOuter C D hD F]

include hC hD F hadamard in
theorem fineClassPair_idem
    (c : Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) :
    fineClassPair C D c * fineClassPair C D c = fineClassPair C D c := by
  rw [fineClassPair_mul C D hC hD F hadamard, ite_eq_left rfl]

include hC hD F G hadamard in
/-- **The basis element `Q'_μ P_λ` is fixed by the class-pair compression** `Y ↦ Σ_c z_c Y z_c`. -/
theorem sum_fineClassPair_sandwich (b : T) (a : S) :
    ∑ c, fineClassPair C D c * (fineColumnCorner D b * fineRowCorner C a) * fineClassPair C D c =
      fineColumnCorner D b * fineRowCorner C a := by
  set c₀ := (C.outerOfFine D a, D.outerOfFine C b)
  have hs := fineClassPair_sandwich C D hC hD F G hadamard b a
  rw [Finset.sum_eq_single c₀]
  · exact hs
  · intro c _ hc
    rw [← hs]
    calc fineClassPair C D c * (fineClassPair C D c₀ * (fineColumnCorner D b * fineRowCorner C a) *
          fineClassPair C D c₀) * fineClassPair C D c
        = (fineClassPair C D c * fineClassPair C D c₀) * (fineColumnCorner D b * fineRowCorner C a) *
            (fineClassPair C D c₀ * fineClassPair C D c) := by simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [fineClassPair_mul C D hC hD F hadamard, ite_eq_right hc, Matrix.zero_mul, Matrix.zero_mul]
  · simp

/-- **The fine host as a linear map into the matrices.** -/
def fineHostMatLin : Matrix (T × S) Unit ℂ →ₗ[ℂ] Matrix (Fin q) (Fin q) ℂ where
  toFun := fineHostMat C D
  map_add' w v := by
    simp only [fineHostMat, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [fineHostMat, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- **The class-pair corners** `Z = {Y : Σ_c z_c Y z_c = Y}` (Lemma 15.16). -/
def classPairCorners : Submodule ℂ (Matrix (Fin q) (Fin q) ℂ) where
  carrier := {Y | ∑ c, fineClassPair C D c * Y * fineClassPair C D c = Y}
  add_mem' {Y Y'} hY hY' := by
    simp only [Set.mem_ofPred_eq] at hY hY' ⊢
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, hY, hY']
  zero_mem' := by simp
  smul_mem' a Y hY := by
    simp only [Set.mem_ofPred_eq] at hY ⊢
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, hY]

include hC hD F G hadamard in
theorem range_fineHostMatLin_le : LinearMap.range (fineHostMatLin C D) ≤ classPairCorners C D := by
  rintro _ ⟨w, rfl⟩
  change ∑ c, fineClassPair C D c * fineHostMat C D w * fineClassPair C D c = fineHostMat C D w
  simp only [fineHostMat, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.smul_sum, sum_fineClassPair_sandwich C D hC hD F G hadamard]

include hC hD hadamard in
/-- **The trace of a class-pair unit** is `|T| |S| / q` (Corollary 15.10; `Tr z_(I; J) = m`). -/
theorem trace_fineClassPair
    (c : Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) :
    (fineClassPair C D c).trace * (Fintype.card (Fin q) : ℂ) = (T.card : ℂ) * S.card := by
  have hq : (Fintype.card (Fin q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨C.anchor.val⟩).ne'
  have hSw : (Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨C.referenceClass⟩).ne'
  have hTw : (Fintype.card (Fin (Fintype.card (Fin q) / T.card)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨D.referenceClass⟩).ne'
  have hPQ : ∀ (a : S) (b : T), (fineRowCorner C a * fineColumnCorner D b).trace * (Fintype.card (Fin q) : ℂ) =
      (Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℂ) *
        Fintype.card (Fin (Fintype.card (Fin q) / T.card)) := by
    intro a b
    have h := fineCorners_trace C D hadamard a b
    unfold fineHostNorm at h
    field_simp at h
    linear_combination h
  have hA := C.card_outerOfFine_fibre D hC c.1
  have hB := D.card_outerOfFine_fibre C hD c.2
  rw [fineClassPair, fineLeftOuter, fineRightOuter, Finset.sum_mul_sum, Matrix.trace_sum, Finset.sum_mul]
  simp only [Matrix.trace_sum, Finset.sum_mul, hPQ, Finset.sum_const, nsmul_eq_mul]
  rw [Fintype.card_subtype] at hA hB
  have hA' := congrArg (fun n : ℕ => (n : ℂ)) hA
  have hB' := congrArg (fun n : ℕ => (n : ℂ)) hB
  push_cast at hA' hB'
  rw [← hA', ← hB']
  ring

include hC hD F hadamard in
/-- **The class-pair corners have dimension at most `|T| |S|`** (Lemma 15.16; `Σ_c (rank z_c)² = a b`). -/
theorem finrank_classPairCorners_le :
    Module.finrank ℂ (classPairCorners C D) ≤ T.card * S.card := by
  classical
  have coords : ∀ c, ∃ (d : ℕ) (W : Matrix (Fin q) (Fin d) ℂ), Wᴴ * W = 1 ∧ W * Wᴴ = fineClassPair C D c :=
    fun c => hermitianProjection_coordinates _ (fineClassPair_idem C D hC hD F hadamard c)
      (fineClassPair_conjTranspose C D hC hD F c)
  choose d W iso rng using coords
  let ψ : classPairCorners C D →ₗ[ℂ] (∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ) :=
    { toFun := fun Y c => (W c)ᴴ * (Y : Matrix (Fin q) (Fin q) ℂ) * W c
      map_add' := fun Y Y' => by
        funext c
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a Y => by
        funext c
        simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro Y hY
    have h0 : ∀ c, (W c)ᴴ * (Y : Matrix (Fin q) (Fin q) ℂ) * W c = 0 := fun c => congrFun hY c
    apply Subtype.ext
    change (Y : Matrix (Fin q) (Fin q) ℂ) = 0
    have hYZ : ∑ c, fineClassPair C D c * (Y : Matrix (Fin q) (Fin q) ℂ) * fineClassPair C D c = Y := Y.2
    rw [← hYZ]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← rng c]
    calc W c * (W c)ᴴ * (Y : Matrix (Fin q) (Fin q) ℂ) * (W c * (W c)ᴴ) =
        W c * ((W c)ᴴ * (Y : Matrix (Fin q) (Fin q) ℂ) * W c) * (W c)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0 c, Matrix.mul_zero, Matrix.zero_mul]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hle
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hle
  have hdq : ∀ c, d c * Fintype.card (Fin q) = T.card * S.card := by
    intro c
    have h1 : ((d c : ℕ) : ℂ) = (fineClassPair C D c).trace := by
      have h := congrArg Matrix.trace (rng c)
      rw [Matrix.trace_mul_comm, iso c, Matrix.trace_one, Fintype.card_fin] at h
      exact h
    have h2 := trace_fineClassPair C D hC hD hadamard c
    rw [← h1] at h2
    exact_mod_cast h2
  have hqT : Fintype.card (Fin (Fintype.card (Fin q) / T.card)) * T.card = Fintype.card (Fin q) := by
    have h := Fintype.card_congr D.column
    rw [Fintype.card_prod, Fintype.card_coe] at h
    exact h.symm
  have hqS : Fintype.card (Fin (Fintype.card (Fin q) / S.card)) * S.card = Fintype.card (Fin q) := by
    have h := Fintype.card_congr C.column
    rw [Fintype.card_prod, Fintype.card_coe] at h
    exact h.symm
  have hq : 0 < Fintype.card (Fin q) := Fintype.card_pos_iff.mpr ⟨C.anchor.val⟩
  have hsum : ∑ c, d c * d c = T.card * S.card := by
    have hall : ∀ c, d c = T.card * S.card / Fintype.card (Fin q) := fun c => by
      rw [← hdq c, Nat.mul_div_cancel _ hq]
    simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
    set n := T.card * S.card / Fintype.card (Fin q)
    have hn : n * Fintype.card (Fin q) = T.card * S.card := by
      rw [← hall (D.referenceClass, C.referenceClass)]
      exact hdq _
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hq hq)
    calc Fintype.card (Fin (Fintype.card (Fin q) / T.card)) * Fintype.card (Fin (Fintype.card (Fin q) / S.card)) *
          (n * n) * (Fintype.card (Fin q) * Fintype.card (Fin q))
        = Fintype.card (Fin (Fintype.card (Fin q) / T.card)) * Fintype.card (Fin (Fintype.card (Fin q) / S.card)) *
            ((n * Fintype.card (Fin q)) * (n * Fintype.card (Fin q))) := by ring
      _ = (Fintype.card (Fin (Fintype.card (Fin q) / T.card)) * T.card) *
            (Fintype.card (Fin (Fintype.card (Fin q) / S.card)) * S.card) * (T.card * S.card) := by
          rw [hn]; ring
      _ = T.card * S.card * (Fintype.card (Fin q) * Fintype.card (Fin q)) := by rw [hqT, hqS]; ring
  rw [hsum] at hle
  exact hle

include F G hadamard in
theorem fineHostMatLin_injective : Function.Injective (fineHostMatLin C D) := by
  intro w v h
  have h' : fineHostMat C D w = fineHostMat C D v := h
  have h0 : fineHostMat C D (w - v) = 0 := by
    have e : fineHostMatLin C D (w - v) = fineHostMatLin C D w - fineHostMatLin C D v := map_sub _ _ _
    change fineHostMat C D (w - v) = fineHostMat C D w - fineHostMat C D v at e
    rw [e, h', sub_self]
  exact sub_eq_zero.mp (fineHostMat_injective C D F G hadamard h0)

include hC hD F G hadamard in
/-- **Lemma 15.16, onto**: the fine host fills the class-pair corners. -/
theorem range_fineHostMatLin : LinearMap.range (fineHostMatLin C D) = classPairCorners C D := by
  refine Submodule.eq_of_le_of_finrank_le (range_fineHostMatLin_le C D hC hD F G hadamard) ?_
  rw [LinearMap.finrank_range_of_inj (fineHostMatLin_injective C D F G hadamard), Module.finrank_matrix,
    Module.finrank_self, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_unit, mul_one,
    mul_one]
  exact finrank_classPairCorners_le C D hC hD F hadamard

include hC hD F hadamard in
theorem fineClassPair_comm_of_mem {Y : Matrix (Fin q) (Fin q) ℂ} (hY : Y ∈ classPairCorners C D)
    (c : Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) :
    fineClassPair C D c * Y = Y * fineClassPair C D c := by
  have hY' : ∑ c', fineClassPair C D c' * Y * fineClassPair C D c' = Y := hY
  have left : fineClassPair C D c * Y = fineClassPair C D c * Y * fineClassPair C D c := by
    conv_lhs => rw [← hY']
    rw [Finset.mul_sum, Finset.sum_eq_single c]
    · simp only [← Matrix.mul_assoc, fineClassPair_idem C D hC hD F hadamard]
    · intro c' _ hc'
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fineClassPair_mul C D hC hD F hadamard,
        ite_eq_right (Ne.symm hc'), Matrix.zero_mul, Matrix.zero_mul]
    · simp
  have right : Y * fineClassPair C D c = fineClassPair C D c * Y * fineClassPair C D c := by
    conv_lhs => rw [← hY']
    rw [Finset.sum_mul, Finset.sum_eq_single c]
    · rw [Matrix.mul_assoc _ _ (fineClassPair C D c), fineClassPair_idem C D hC hD F hadamard]
    · intro c' _ hc'
      rw [Matrix.mul_assoc _ (fineClassPair C D c'), fineClassPair_mul C D hC hD F hadamard,
        ite_eq_right hc', Matrix.mul_zero]
    · simp
  rw [left, right]

include hC hD F hadamard in
theorem fineClassPair_sandwich_mem (c : Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card))
    (Y : Matrix (Fin q) (Fin q) ℂ) :
    fineClassPair C D c * Y * fineClassPair C D c ∈ classPairCorners C D := by
  change ∑ c', fineClassPair C D c' * (fineClassPair C D c * Y * fineClassPair C D c) * fineClassPair C D c' =
    fineClassPair C D c * Y * fineClassPair C D c
  rw [Finset.sum_eq_single c]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fineClassPair_idem C D hC hD F hadamard, Matrix.mul_assoc _ _
      (fineClassPair C D c), fineClassPair_idem C D hC hD F hadamard]
  · intro c' _ hc'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fineClassPair_mul C D hC hD F hadamard,
      ite_eq_right hc', Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  · simp

include hD F in
/-- **A class-constant element of the fine host is a combination of the class-pair units.** -/
theorem fineHostMat_classConstant
    (f : Fin (Fintype.card (Fin q) / S.card) → Fin (Fintype.card (Fin q) / T.card) → ℂ) :
    fineHostMat C D (Matrix.of fun u _ => f (D.outerOfFine C u.1) (C.outerOfFine D u.2)) =
      ∑ c, f c.2 c.1 • fineClassPair C D c := by
  rw [fineHostMat]
  simp only [Matrix.of_apply]
  rw [← Finset.sum_fiberwise Finset.univ (fun u : T × S => (C.outerOfFine D u.2, D.outerOfFine C u.1))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hterm : ∀ u ∈ Finset.univ.filter (fun u : T × S => (C.outerOfFine D u.2, D.outerOfFine C u.1) = c),
      f (D.outerOfFine C u.1) (C.outerOfFine D u.2) • (fineColumnCorner D u.1 * fineRowCorner C u.2) =
        f c.2 c.1 • (fineColumnCorner D u.1 * fineRowCorner C u.2) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [← hu]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
  congr 1
  rw [fineClassPair, fineLeftOuter_comm_rightOuter C D hD F, fineRightOuter, fineLeftOuter,
    Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  exact and_comm

/-- **The class-pair unit of the fine host** as a vector: the indicator of the label pairs `(μ, λ)` of
the class pair `c = (I, J)`, `J(μ) = J`, `I(λ) = I`. -/
def fineClassPairVec (c : Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) :
    Matrix (T × S) Unit ℂ :=
  Matrix.of fun u _ => if D.outerOfFine C u.1 = c.2 ∧ C.outerOfFine D u.2 = c.1 then 1 else 0

include hD F in
/-- The class-pair unit of the fine host reads in the matrices of the core as `z_c = z^L_I z^R_J`. -/
theorem fineHostMat_fineClassPairVec
    (c : Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) :
    fineHostMat C D (fineClassPairVec C D c) = fineClassPair C D c := by
  have h := fineHostMat_classConstant C D hD F (fun j i => if j = c.2 ∧ i = c.1 then 1 else 0)
  change fineHostMat C D (Matrix.of fun u _ =>
    if D.outerOfFine C u.1 = c.2 ∧ C.outerOfFine D u.2 = c.1 then (1 : ℂ) else 0) = _
  rw [h, Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    have : ¬ (c'.2 = c.2 ∧ c'.1 = c.1) := fun e => hc' (Prod.ext e.2 e.1)
    simp [this]
  · simp

end Span

end Corners

section Centre

/-- The right multiplication through a unit on the right is the left multiplication through a unit on
the left with the factors exchanged: `m (v ⊗ w)` both ways. -/
theorem mul_insertRightUnit_mul {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X (X × X) ℂ)
    (w v : Matrix X Unit ℂ) : M * insertRightUnit w * v = M * insertLeftUnit v * w := by
  have L : ∀ out, (M * insertRightUnit w * v) out () = ∑ p : X, ∑ p' : X, M out (p, p') * v p () * w p' () := by
    intro out
    simp only [Matrix.mul_apply, insertRightUnit, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.sum_eq_single p]
    · simp only [ite_true]
      ring
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  have R : ∀ out, (M * insertLeftUnit v * w) out () = ∑ p : X, ∑ p' : X, M out (p, p') * v p () * w p' () := by
    intro out
    simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.sum_eq_single p']
    · simp only [ite_true]
      ring
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  ext out u
  cases u
  rw [L, R]

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} {D : MaskedHadamardClassNumbering Hᵀ T}

/-- **The centre of the fine host** (Lemma 15.16 and Corollary 15.10): an element of the fine host
`D_R ⊗ D_L` (the product `fineHostMultiplication`) is central iff its coefficients depend only on the
class pair `(J(μ), I(λ))` of outer classes, i.e. iff it is a combination of the class-pair units
`z_(I,J)`. -/
theorem fineHostMultiplication_centre (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D)
    (hadamard : H.IsHadamard)
    (hC : ∀ a b, (C.row a).2 = (C.row b).2 → (D.column a).1 = (D.column b).1)
    (hD : ∀ a b, (D.row a).2 = (D.row b).2 → (C.column a).1 = (C.column b).1)
    (w : Matrix (T × S) Unit ℂ) :
    fineHostMultiplication C D * insertLeftUnit w = fineHostMultiplication C D * insertRightUnit w ↔
      ∃ f : Fin (Fintype.card (Fin q) / S.card) → Fin (Fintype.card (Fin q) / T.card) → ℂ,
        ∀ (μ : T) (l : S), w (μ, l) () = f (D.outerOfFine C μ) (C.outerOfFine D l) := by
  have mulL : ∀ v, fineHostMat C D (fineHostMultiplication C D * insertLeftUnit w * v) =
      fineHostMat C D w * fineHostMat C D v := fineHostMat_mul C D F G hadamard w
  have mulR : ∀ v, fineHostMat C D (fineHostMultiplication C D * insertRightUnit w * v) =
      fineHostMat C D v * fineHostMat C D w := fun v => by
    rw [mul_insertRightUnit_mul, fineHostMat_mul C D F G hadamard]
  have hle := range_fineHostMatLin_le C D hC hD F G hadamard
  have hrange := range_fineHostMatLin C D hC hD F G hadamard
  constructor
  · intro hc
    set X := fineHostMat C D w with hXdef
    have hcomm : ∀ v, X * fineHostMat C D v = fineHostMat C D v * X := fun v => by
      rw [← mulL, ← mulR, hc]
    have hmemX : X ∈ classPairCorners C D := hle ⟨w, rfl⟩
    have hcorner : ∀ c, ∃ a : ℂ, fineClassPair C D c * X * fineClassPair C D c = a • fineClassPair C D c := by
      intro c
      apply corner_scalar_of_commute (fineClassPair_idem C D hC hD F hadamard c)
        (fineClassPair_conjTranspose C D hC hD F c)
      intro Y
      have hmem : fineClassPair C D c * Y * fineClassPair C D c ∈ LinearMap.range (fineHostMatLin C D) := by
        rw [hrange]
        exact fineClassPair_sandwich_mem C D hC hD F hadamard c Y
      obtain ⟨v, hv⟩ := hmem
      change fineHostMat C D v = _ at hv
      rw [← hv]
      exact hcomm v
    choose a ha using hcorner
    have hX : X = ∑ c, a c • fineClassPair C D c := by
      have h1 : ∑ c, fineClassPair C D c * X * fineClassPair C D c = X := hmemX
      rw [← h1]
      exact Finset.sum_congr rfl fun c _ => ha c
    refine ⟨fun j i => a (i, j), fun μ l => ?_⟩
    have hw : w = Matrix.of fun u _ => (fun j i => a (i, j)) (D.outerOfFine C u.1) (C.outerOfFine D u.2) := by
      apply fineHostMatLin_injective C D F G hadamard
      have hcc := fineHostMat_classConstant C D hD F (fun j i => a (i, j))
      change fineHostMat C D w = fineHostMat C D (Matrix.of fun u _ =>
        a (C.outerOfFine D u.2, D.outerOfFine C u.1))
      rw [hcc]
      exact hX
    rw [hw]
    rfl
  · rintro ⟨f, hf⟩
    have hw : w = Matrix.of fun u _ => f (D.outerOfFine C u.1) (C.outerOfFine D u.2) := by
      ext u t
      cases t
      exact hf u.1 u.2
    have hX : fineHostMat C D w = ∑ c, f c.2 c.1 • fineClassPair C D c := by
      rw [hw]
      exact fineHostMat_classConstant C D hD F f
    have key : ∀ v : Matrix (T × S) Unit ℂ, fineHostMultiplication C D * insertLeftUnit w * v =
        fineHostMultiplication C D * insertRightUnit w * v := by
      intro v
      apply fineHostMatLin_injective C D F G hadamard
      change fineHostMat C D (fineHostMultiplication C D * insertLeftUnit w * v) =
        fineHostMat C D (fineHostMultiplication C D * insertRightUnit w * v)
      rw [mulL, mulR, hX, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hv : fineHostMat C D v ∈ classPairCorners C D := hle ⟨v, rfl⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, fineClassPair_comm_of_mem C D hC hD F hadamard hv c]
    ext out r
    have h := congrFun (congrFun (key (Matrix.of fun x _ => if x = r then (1 : ℂ) else 0)) out) ()
    simpa [Matrix.mul_apply] using h

end Centre

end SymPlGH.TwoSorted
