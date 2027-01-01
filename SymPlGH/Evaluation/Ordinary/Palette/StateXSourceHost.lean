module

public import SymPlGH.Evaluation.Ordinary.OddStrand

/-!
# The source conjugate of the passage through an odd strand, in class coordinates

Lemmas 17.7 and 17.20, in the class
coordinates of the odd strand. The block `(y, x)` of the four-cycle is the rank-one map `v_yx v_yx* / n` with
`v_yx(e) = S(y, e) S̄(e, x)` (`fourBlock_apply`). Let `C` be a passage of the strand through the odd strand with blocks
`M_yx` (`c(e_a ⊗ e_x) = Σ_y e_y ⊗ M_yx e_a`, `oddPassBlock`) and `U = S / s` the source in class coordinates.

* If the range of every block on the range of `Q` lies in the range of the four-cycle block, `P_yx M_yx Q = M_yx Q`
  (Lemma 17.7, the naturality of the passage for the right balanced action), then the conjugate
  `U ρ (U* ⊗ 1) C (Q ⊗ 1)` of the right action is diagonal in the class basis (`sourceRight_offDiag`): its
  `(l, (a, x))` entry is `Σ_y Σ_e U(l, e) Ū(y, e) (P_yx M_yx Q)(e, a)`, and `Σ_e U(l, e) Ū(y, e) v_yx(e) = [l = x]` by
  `|S| = 1` and the orthogonality of the rows of `S`. So it is the left action of the matrix of its diagonal
  (`eq_leftAct_of_offDiag`): this is the source relation of the right action after the passage.
* In the mirror, if `P_yx M_yx* Q = M_yx* Q` (the naturality for the left balanced action), the conjugate
  `U* λ (1 ⊗ U) C* (1 ⊗ Q)` of the left action is the right action of the matrix of its diagonal
  (`sourceLeft_offDiag`, `eq_rightAct_of_offDiag`): this is the source relation of the left action after the passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Parity
open scoped BigOperators Matrix Kronecker

variable {n : ℕ} (D : TriangleData n)

/-- The vector `v_yx(e) = S(y, e) S̄(e, x)` of the block `(y, x)` of the four-cycle. -/
def fourVec (y x : Fin n) : Fin n → ℂ := fun e => D.H y e * star (D.H e x)

/-- **The block `(y, x)` of the four-cycle** as a map of the passing strand: `R((y, e), (a, x))`, the coefficient of
`e_y ⊗ e_e` in the passage of `e_a` across `e_x`. -/
def fourBlock (y x : Fin n) : Matrix (Fin n) (Fin n) ℂ := fun e a => fourCycle D (y, e) (a, x)

/-- **The four-cycle block is rank one**: `R((y, e), (a, x)) = v_yx(e) v̄_yx(a) / n`. -/
theorem fourBlock_apply (y x e a : Fin n) :
    fourBlock D y x e a = fourVec D y x e * star (fourVec D y x a) / n := by
  simp only [fourBlock, fourCycle, fourVec, star_mul', star_star]
  ring

/-- **The block `(y, x)` of a passage through the odd strand** in class coordinates: `C((y, e), (a, x))`, so that the
passage sends `e_a ⊗ e_x` to `Σ_y e_y ⊗ M_yx e_a`. -/
def oddPassBlock (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (y x : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun e a => C (y, e) (a, x)

/-- The source in class coordinates, `U = S / s`. -/
abbrev sourceMat : Matrix (Fin n) (Fin n) ℂ := D.scale⁻¹ • D.H

/-- The inverse scale of the triangle data is real. -/
theorem star_scale_inv : star D.scale⁻¹ = D.scale⁻¹ := by
  rw [star_inv₀, D.scale_real]

/-- The squared modulus of the inverse scale is `1 / n`. -/
theorem scale_inv_mul_star : D.scale⁻¹ * star D.scale⁻¹ = (n : ℂ)⁻¹ := by
  rw [star_scale_inv, ← mul_inv, ← sq, D.scale_sq]

/-- `Σ_e U(l, e) Ū(y, e) v_yx(e) = [l = x]`: the source cancels the first factor of the block vector. -/
theorem source_fourVec_right (l y x : Fin n) :
    ∑ e, sourceMat D l e * star (sourceMat D y e) * fourVec D y x e = if l = x then 1 else 0 := by
  have hn := D.n_ne_zero
  have key : ∀ e, sourceMat D l e * star (sourceMat D y e) * fourVec D y x e =
      (D.scale⁻¹ * star D.scale⁻¹) * (D.H l e * star (D.H x e)) := by
    intro e
    simp only [sourceMat, Matrix.smul_apply, smul_eq_mul, fourVec, star_mul']
    have hu := D.entry_unit y e
    rw [D.symmetric e x]
    calc D.scale⁻¹ * D.H l e * (star D.scale⁻¹ * star (D.H y e)) * (D.H y e * star (D.H x e))
        = (D.scale⁻¹ * star D.scale⁻¹) * (D.H l e * star (D.H x e)) * (D.H y e * star (D.H y e)) := by ring
      _ = _ := by rw [hu, mul_one]
  rw [Finset.sum_congr rfl fun e _ => key e, ← Finset.mul_sum, H_rows' D l x, scale_inv_mul_star]
  split_ifs
  · exact inv_mul_cancel₀ hn
  · exact mul_zero _

/-- `Σ_a Ū(a, l) U(a, x) v_yx(a) = [y = l]`: the source cancels the second factor of the block vector. -/
theorem source_fourVec_left (l y x : Fin n) :
    ∑ a, star (sourceMat D a l) * sourceMat D a x * fourVec D y x a = if y = l then 1 else 0 := by
  have hn := D.n_ne_zero
  have key : ∀ a, star (sourceMat D a l) * sourceMat D a x * fourVec D y x a =
      (D.scale⁻¹ * star D.scale⁻¹) * (D.H y a * star (D.H l a)) := by
    intro a
    simp only [sourceMat, Matrix.smul_apply, smul_eq_mul, fourVec, star_mul']
    have hu := D.entry_unit a x
    rw [D.symmetric a l]
    calc star D.scale⁻¹ * star (D.H l a) * (D.scale⁻¹ * D.H a x) * (D.H y a * star (D.H a x))
        = (D.scale⁻¹ * star D.scale⁻¹) * (D.H y a * star (D.H l a)) * (D.H a x * star (D.H a x)) := by ring
      _ = _ := by rw [hu, mul_one]
  rw [Finset.sum_congr rfl fun a _ => key a, ← Finset.mul_sum, H_rows' D y l, scale_inv_mul_star]
  split_ifs
  · exact inv_mul_cancel₀ hn
  · exact mul_zero _

section Entries

variable (V : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)

/-- The entries of the adjoint class copy. -/
theorem classCopy_conjTranspose_apply (c y e : Fin n) :
    (classCopy (n := n))ᴴ c (y, e) = if y = c ∧ e = c then 1 else 0 := by
  simp only [conjTranspose_apply, classCopy]
  split_ifs <;> simp

/-- The entries of `V` times the adjoint class copy. -/
theorem mul_classCopy_conjTranspose_apply (l y e : Fin n) :
    (V * (classCopy (n := n))ᴴ) l (y, e) = if y = e then V l y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y (fun c _ hc => by
      rw [classCopy_conjTranspose_apply, ite_eq_right (fun h => hc h.1.symm), mul_zero])
    (fun h => absurd (Finset.mem_univ y) h)]
  rw [classCopy_conjTranspose_apply]
  by_cases h : y = e
  · subst h
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, mul_one]
  · rw [ite_eq_right (fun h' => h h'.2.symm), ite_eq_right h, mul_zero]

/-- The entries of the conjugate of the right action of the odd strand. -/
theorem sourceRight_apply (l a x : Fin n) :
    (V * (classCopy (n := n))ᴴ * (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))
        l (a, x) =
      ∑ y, ∑ e, V l e * star (V y e) * (oddPassBlock C y x * Q) e a := by
  have h2 : ∀ y e, (V * (classCopy (n := n))ᴴ * (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) l (y, e) =
      V l e * star (V y e) := by
    intro y e
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single e (fun c _ hc => Finset.sum_eq_zero fun d _ => by
        rw [mul_classCopy_conjTranspose_apply, kroneckerMap_apply]
        by_cases hcd : c = d
        · subst hcd
          rw [one_apply_ne hc, mul_zero, mul_zero]
        · rw [ite_eq_right hcd, zero_mul])
      (fun h => absurd (Finset.mem_univ e) h)]
    rw [Finset.sum_eq_single e (fun d _ hd => by
        rw [kroneckerMap_apply, one_apply_ne hd, mul_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ e) h)]
    rw [mul_classCopy_conjTranspose_apply, ite_eq_left rfl, kroneckerMap_apply, one_apply_eq, mul_one,
      conjTranspose_apply]
  have h3 : ∀ a', (V * (classCopy (n := n))ᴴ * (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C) l (a', x) =
      ∑ y, ∑ e, V l e * star (V y e) * C (y, e) (a', x) := by
    intro a'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [h2]
  have h4 : (V * (classCopy (n := n))ᴴ * (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C *
      (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) l (a, x) =
      ∑ a', (V * (classCopy (n := n))ᴴ * (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C) l (a', x) * Q a' a := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single x (fun x' _ hx' => by rw [kroneckerMap_apply, one_apply_ne hx', mul_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ x) h)]
    rw [kroneckerMap_apply, one_apply_eq, mul_one]
  rw [h4]
  simp only [h3]
  simp only [Matrix.mul_apply, oddPassBlock, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- The entries of `Vᴴ` times the adjoint class copy. -/
theorem conjTranspose_mul_classCopy_conjTranspose_apply (l a x : Fin n) :
    (Vᴴ * (classCopy (n := n))ᴴ) l (a, x) = if a = x then star (V a l) else 0 := by
  rw [mul_classCopy_conjTranspose_apply, conjTranspose_apply]

/-- The entries of the conjugate of the left action of the odd strand after the inverse passage. -/
theorem sourceLeft_apply (l y b : Fin n) :
    (Vᴴ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) * Cᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q))
        l (y, b) =
      ∑ x, ∑ a, star (V a l) * V a x * ((oddPassBlock C y x)ᴴ * Q) a b := by
  have h2 : ∀ a x, (Vᴴ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V)) l (a, x) =
      star (V a l) * V a x := by
    intro a x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun d _ => by
        rw [conjTranspose_mul_classCopy_conjTranspose_apply, kroneckerMap_apply, one_apply_ne hc, zero_mul,
          mul_zero])
      (fun h => absurd (Finset.mem_univ a) h)]
    rw [Finset.sum_eq_single a (fun d _ hd => by
        rw [conjTranspose_mul_classCopy_conjTranspose_apply, ite_eq_right (Ne.symm hd), zero_mul])
      (fun h => absurd (Finset.mem_univ a) h)]
    rw [conjTranspose_mul_classCopy_conjTranspose_apply, ite_eq_left rfl, kroneckerMap_apply, one_apply_eq,
      one_mul]
  have h3 : ∀ e, (Vᴴ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) * Cᴴ) l (y, e) =
      ∑ a, ∑ x, star (V a l) * V a x * star (C (y, e) (a, x)) := by
    intro e
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [h2, conjTranspose_apply]
  have h4 : (Vᴴ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) * Cᴴ *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) l (y, b) =
      ∑ e, (Vᴴ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) * Cᴴ) l (y, e) * Q e b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y (fun y' _ hy' => Finset.sum_eq_zero fun e _ => by
        rw [kroneckerMap_apply, one_apply_ne hy', zero_mul, mul_zero])
      (fun h => absurd (Finset.mem_univ y) h)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [kroneckerMap_apply, one_apply_eq, one_mul]
  rw [h4]
  simp only [h3]
  simp only [Matrix.mul_apply, oddPassBlock, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ e, ∑ a, ∑ x, star (V a l) * V a x * star (C (y, e) (a, x)) * Q e b
      = ∑ e, ∑ x, ∑ a, star (V a l) * V a x * star (C (y, e) (a, x)) * Q e b :=
        Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ x, ∑ e, ∑ a, star (V a l) * V a x * star (C (y, e) (a, x)) * Q e b := Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ e, star (V a l) * V a x * star (C (y, e) (a, x)) * Q e b :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring

end Entries

/-- **The conjugate of the right action of the odd strand after the passage is diagonal** (Lemma 17.20): if
the range of every block of the passage on the range of `Q` lies in the range of the four-cycle block
(`P_yx M_yx Q = M_yx Q`, Lemma 17.7), the entry `(l, (a, x))` of `U ρ (U* ⊗ 1) C (Q ⊗ 1)` vanishes for `l ≠ x`. -/
theorem sourceRight_offDiag_core (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q) (l a x : Fin n)
    (hlx : l ≠ x) :
    (sourceMat D * (classCopy (n := n))ᴴ * ((sourceMat D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C *
      (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) l (a, x) = 0 := by
  rw [sourceRight_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hb : ∀ e, (oddPassBlock C y x * Q) e a =
      ∑ f, fourVec D y x e * (star (fourVec D y x f) / n * (oddPassBlock C y x * Q) f a) := by
    intro e
    conv_lhs => rw [← hblock y x, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [fourBlock_apply]
    ring
  have hz := source_fourVec_right D l y x
  rw [ite_eq_right hlx] at hz
  calc ∑ e, sourceMat D l e * star (sourceMat D y e) * (oddPassBlock C y x * Q) e a
      = ∑ e, ∑ f, sourceMat D l e * star (sourceMat D y e) * fourVec D y x e *
          (star (fourVec D y x f) / n * (oddPassBlock C y x * Q) f a) :=
        Finset.sum_congr rfl fun e _ => by
          rw [hb e, Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by ring
    _ = ∑ f, (∑ e, sourceMat D l e * star (sourceMat D y e) * fourVec D y x e) *
          (star (fourVec D y x f) / n * (oddPassBlock C y x * Q) f a) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => by rw [Finset.sum_mul]
    _ = 0 := by rw [hz]; simp

/-- **The conjugate of the left action of the odd strand after the inverse passage is diagonal** (Lemma 17.20): if
`P_yx M_yx* Q = M_yx* Q` (Lemma 17.7, the naturality for the left balanced action), the entry `(l, (y, b))` of
`U* λ (1 ⊗ U) C* (1 ⊗ Q)` vanishes for `l ≠ y`. -/
theorem sourceLeft_offDiag (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hblock : ∀ y x, fourBlock D y x * (oddPassBlock C y x)ᴴ * Q = (oddPassBlock C y x)ᴴ * Q) (l y b : Fin n)
    (hly : l ≠ y) :
    ((sourceMat D)ᴴ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) * Cᴴ *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) l (y, b) = 0 := by
  rw [sourceLeft_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hb : ∀ a, ((oddPassBlock C y x)ᴴ * Q) a b =
      ∑ f, fourVec D y x a * (star (fourVec D y x f) / n * ((oddPassBlock C y x)ᴴ * Q) f b) := by
    intro a
    conv_lhs => rw [← hblock y x, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [fourBlock_apply]
    ring
  have hz := source_fourVec_left D l y x
  rw [ite_eq_right (Ne.symm hly)] at hz
  calc ∑ a, star (sourceMat D a l) * sourceMat D a x * ((oddPassBlock C y x)ᴴ * Q) a b
      = ∑ a, ∑ f, star (sourceMat D a l) * sourceMat D a x * fourVec D y x a *
          (star (fourVec D y x f) / n * ((oddPassBlock C y x)ᴴ * Q) f b) :=
        Finset.sum_congr rfl fun a _ => by
          rw [hb a, Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by ring
    _ = ∑ f, (∑ a, star (sourceMat D a l) * sourceMat D a x * fourVec D y x a) *
          (star (fourVec D y x f) / n * ((oddPassBlock C y x)ᴴ * Q) f b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => by rw [Finset.sum_mul]
    _ = 0 := by rw [hz]; simp

/-- **A map `A ⊗ X → X` diagonal in the class basis is the left action of the matrix of its diagonal**:
`G = λ (Θ ⊗ 1)` with `Θ(x, a) = G(x, (a, x))`. -/
theorem eq_leftAct_of_offDiag (G : Matrix (Fin n) (Fin n × Fin n) ℂ) (h : ∀ l a x, l ≠ x → G l (a, x) = 0) :
    G = (classCopy (n := n))ᴴ * (Matrix.of (fun x a => G x (a, x)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  ext l ⟨a, x⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l (fun b _ hb => Finset.sum_eq_zero fun c _ => by
      rw [classCopy_conjTranspose_apply, ite_eq_right (fun h' => hb h'.1), zero_mul])
    (fun h' => absurd (Finset.mem_univ l) h')]
  rw [Finset.sum_eq_single l (fun c _ hc => by
      rw [classCopy_conjTranspose_apply, ite_eq_right (fun h' => hc h'.2), zero_mul])
    (fun h' => absurd (Finset.mem_univ l) h')]
  rw [classCopy_conjTranspose_apply, ite_eq_left ⟨rfl, rfl⟩, one_mul, kroneckerMap_apply, Matrix.of_apply]
  by_cases hx : l = x
  · subst hx
    rw [one_apply_eq, mul_one]
  · rw [one_apply_ne hx, mul_zero, h l a x hx]

/-- **A map `X ⊗ A → X` diagonal in the class basis is the right action of the matrix of its diagonal**:
`G = ρ (1 ⊗ Θ)` with `Θ(y, b) = G(y, (y, b))`. -/
theorem eq_rightAct_of_offDiag (G : Matrix (Fin n) (Fin n × Fin n) ℂ) (h : ∀ l y b, l ≠ y → G l (y, b) = 0) :
    G = (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Matrix.of (fun y b => G y (y, b))) := by
  ext l ⟨y, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l (fun c _ hc => Finset.sum_eq_zero fun d _ => by
      rw [classCopy_conjTranspose_apply, ite_eq_right (fun h' => hc h'.1), zero_mul])
    (fun h' => absurd (Finset.mem_univ l) h')]
  rw [Finset.sum_eq_single l (fun d _ hd => by
      rw [classCopy_conjTranspose_apply, ite_eq_right (fun h' => hd h'.2), zero_mul])
    (fun h' => absurd (Finset.mem_univ l) h')]
  rw [classCopy_conjTranspose_apply, ite_eq_left ⟨rfl, rfl⟩, one_mul, kroneckerMap_apply, Matrix.of_apply]
  by_cases hy : l = y
  · subst hy
    rw [one_apply_eq, one_mul]
  · rw [one_apply_ne hy, zero_mul, h l y b hy]

/-- **The source is unitary in class coordinates.** -/
theorem sourceMat_mul_conjTranspose : sourceMat D * (sourceMat D)ᴴ = 1 := by
  ext l x
  rw [Matrix.mul_apply]
  simp only [sourceMat, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
  have key : ∀ e, D.scale⁻¹ * D.H l e * (star D.scale⁻¹ * star (D.H x e)) =
      (D.scale⁻¹ * star D.scale⁻¹) * (D.H l e * star (D.H x e)) := fun e => by ring
  rw [Finset.sum_congr rfl fun e _ => key e, ← Finset.mul_sum, H_rows' D l x, scale_inv_mul_star, Matrix.one_apply]
  split_ifs
  · exact inv_mul_cancel₀ D.n_ne_zero
  · exact mul_zero _

/-- The source matrix is an isometry. -/
theorem sourceMat_conjTranspose_mul : (sourceMat D)ᴴ * sourceMat D = 1 :=
  mul_eq_one_comm.mp (sourceMat_mul_conjTranspose D)

end SymPlGH.Evaluation.Ordinary
