module

public import SymPlGH.Paper.Section15PairsOfLoopsLaws
public import SymPlGH.Paper.Section15CentreLoopsClosed
public import SymPlGH.Paper.Section15CutsGradeCornerSelf
public import SymPlGH.Paper.Section15GradeZeroEmbedding

@[expose] public section

/-!
# Lemmas 15.66, 15.67: the centre inside the pairs of loops, on the strings

The centre `Z = Q Λ` of the doubled wire `𝖢` sits in the pairs of loops `E_J = P₄ (Λ ⊗ Λ)` in two ways, as the first
letter beside the unit, `z ↦ z ⊗ 𝟙`, and as the second, `z ↦ 𝟙 ⊗ z` (`pairPV`). On the strings:

* `pairsMul_pv_ones_right`: `v((w ⊗ x) ⊗ (𝟙 ⊗ y)) = w ⊗ x y`, the passed letter `𝟙` crossing literally;
* `pairsMul_pv_centre_left`: `v((z ⊗ 𝟙) ⊗ (x ⊗ y)) = z x ⊗ y` for `z` of grade zero and `x` a loop: the unit crosses
  literally, and `z` passes the loop `x` with `m c (z ⊗ x) = m (z ⊗ x)`;
* `pairLoopsProj_pv`: `E_J (z ⊗ z') = z ⊗ z'` for `z`, `z'` in the centre.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

variable (b : Bool)

/-- **A pair of vectors of the doubled wire as a vector of `𝖢 𝖢`**: `x ⊗ y`. -/
def pairPV (x y : stringWire d (loopWord b) → ℂ) : stringWire d (pairWord b) → ℂ :=
  fun r => x (pairSplit d b r).1 * y (pairSplit d b r).2

theorem pairPV_apply (x y : stringWire d (loopWord b) → ℂ) (r : stringWire d (pairWord b)) :
    pairPV d b x y r = x (pairSplit d b r).1 * y (pairSplit d b r).2 := rfl

theorem pairPV_symm (x y : stringWire d (loopWord b) → ℂ) (u w : stringWire d (loopWord b)) :
    pairPV d b x y ((pairSplit d b).symm (u, w)) = x u * y w := by
  simp only [pairPV, Equiv.apply_symm_apply]

/-- The product of pairs on two vectors, entrywise. -/
theorem pairsMul_mulVec_apply (s t : stringWire d (pairWord b) → ℂ) (z : stringWire d (pairWord b)) :
    (pairsMul d b *ᵥ tv s t) z = ∑ x : stringWire d (loopWord b), ∑ r : stringWire d (pairWord b),
      ∑ p : stringWire d (pairWord b), ∑ a : stringWire d (loopWord b), ∑ c : stringWire d (loopWord b),
        stringCross d (pairWord b) (loopWord b) (x, r) (p, a) *
          loopMul d b (pairSplit d b z).1 (x, (pairSplit d b r).1) *
          loopMul d b (pairSplit d b z).2 ((pairSplit d b r).2, c) *
          (s p * t ((pairSplit d b).symm (a, c))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [tv, pairsMul_apply, Finset.sum_mul]
  have e1 : ∀ p : stringWire d (pairWord b), (∑ p2 : stringWire d (pairWord b), ∑ x : stringWire d (loopWord b),
      ∑ r : stringWire d (pairWord b),
        stringCross d (pairWord b) (loopWord b) (x, r) (p, (pairSplit d b p2).1) *
          loopMul d b (pairSplit d b z).1 (x, (pairSplit d b r).1) *
          loopMul d b (pairSplit d b z).2 ((pairSplit d b r).2, (pairSplit d b p2).2) * (s p * t p2)) =
      ∑ x : stringWire d (loopWord b), ∑ r : stringWire d (pairWord b), ∑ a : stringWire d (loopWord b),
        ∑ c : stringWire d (loopWord b),
        stringCross d (pairWord b) (loopWord b) (x, r) (p, a) *
          loopMul d b (pairSplit d b z).1 (x, (pairSplit d b r).1) *
          loopMul d b (pairSplit d b z).2 ((pairSplit d b r).2, c) * (s p * t ((pairSplit d b).symm (a, c))) := by
    intro p
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pairWord_sum d b]
    simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun p _ => e1 p, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

/-- **The product of pairs with the unit as the passed letter**: `v((w ⊗ x) ⊗ (𝟙 ⊗ y)) = w ⊗ x y`. -/
theorem pairsMul_pv_ones_right (w x y : stringWire d (loopWord b) → ℂ) :
    pairsMul d b *ᵥ tv (pairPV d b w x) (pairPV d b (fun _ => 1) y) = pairPV d b w (loopMul d b *ᵥ tv x y) := by
  funext z
  rw [pairsMul_mulVec_apply]
  simp only [pairPV_symm, one_mul]
  have e1 : ∀ (x' : stringWire d (loopWord b)) (r : stringWire d (pairWord b)),
      ∑ p : stringWire d (pairWord b), ∑ a : stringWire d (loopWord b), ∑ c : stringWire d (loopWord b),
        stringCross d (pairWord b) (loopWord b) (x', r) (p, a) *
          loopMul d b (pairSplit d b z).1 (x', (pairSplit d b r).1) *
          loopMul d b (pairSplit d b z).2 ((pairSplit d b r).2, c) * (pairPV d b w x p * y c) =
        loopMul d b (pairSplit d b z).1 (x', (pairSplit d b r).1) *
          (pairPV d b w x r * ∑ c, loopMul d b (pairSplit d b z).2 ((pairSplit d b r).2, c) * y c) := by
    intro x' r
    have hw : ∀ p, ∑ a : stringWire d (loopWord b), stringCross d (pairWord b) (loopWord b) (x', r) (p, a) =
        if r = p then 1 else 0 := fun p => stringCross_wire_ones d (pairWord b) (loopWord b) x' r p
    calc _ = ∑ p : stringWire d (pairWord b), (∑ a : stringWire d (loopWord b),
            stringCross d (pairWord b) (loopWord b) (x', r) (p, a)) *
          (loopMul d b (pairSplit d b z).1 (x', (pairSplit d b r).1) * (pairPV d b w x p *
            ∑ c, loopMul d b (pairSplit d b z).2 ((pairSplit d b r).2, c) * y c)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
      _ = _ := by
          simp only [hw, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [e1]
  have e2 : ∀ r : stringWire d (pairWord b),
      ∑ x' : stringWire d (loopWord b), loopMul d b (pairSplit d b z).1 (x', (pairSplit d b r).1) =
        if (pairSplit d b z).1 = (pairSplit d b r).1 then 1 else 0 := fun r =>
    loopMul_left_unit d b _ _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e2, ite_mul, one_mul, zero_mul]
  rw [pairWord_sum d b]
  simp only [Equiv.apply_symm_apply, pairPV_symm]
  rw [pairPV_apply, mulVec_tv_apply]
  rw [Finset.sum_eq_single (pairSplit d b z).1 (fun u _ hu => Finset.sum_eq_zero fun v _ => by
    rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hu)]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The passage of `𝖢 𝖢` through `𝖢` on a pair whose second letter is summed against `𝟙`: the passage of the first
letter alone. -/
theorem pairCross_ones_second (x' : stringWire d (loopWord b)) (r : stringWire d (pairWord b))
    (u : stringWire d (loopWord b)) (a : stringWire d (loopWord b)) :
    ∑ v : stringWire d (loopWord b), stringCross d (pairWord b) (loopWord b) (x', r) ((pairSplit d b).symm (u, v), a) =
      loopCross d b (x', (pairSplit d b r).1) (u, a) := by
  rw [stringCross_append_left d (loopWord b) (loopWord b) (loopWord b)]
  simp only [Matrix.submatrix_apply, Prod.map_apply, id]
  have hs : ∀ v, stringAppendEquiv d (loopWord b) (loopWord b) ((pairSplit d b).symm (u, v)) = (u, v) :=
    fun v => (pairSplit d b).apply_symm_apply (u, v)
  simp only [hs]
  rcases hr : stringAppendEquiv d (loopWord b) (loopWord b) r with ⟨r1, r2⟩
  have hr' : pairSplit d b r = (r1, r2) := hr
  rw [hr']
  simp only [successiveCablePassage_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, stringCross_passed_ones, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rfl

/-- **The product of pairs with the centre beside the unit on the left**: for `z` of grade zero and a loop `x`,
`v((z ⊗ 𝟙) ⊗ (x ⊗ y)) = z x ⊗ y`. The unit crosses `x` literally; `z` passes `x`, and `m c (z ⊗ x) = m (z ⊗ x)`
since `x` is a loop. -/
theorem pairsMul_pv_centre_left {z x : stringWire d (loopWord b) → ℂ}
    (hz : gradeZeroProj d (loopWord b) *ᵥ z = z) (hx : loopProj d b *ᵥ x = x) (y : stringWire d (loopWord b) → ℂ) :
    pairsMul d b *ᵥ tv (pairPV d b z (fun _ => 1)) (pairPV d b x y) = pairPV d b (loopMul d b *ᵥ tv z x) y := by
  have hl := ((isLoop_iff_loopProj d b x).mpr hx) z hz
  funext w
  rw [pairsMul_mulVec_apply, pairPV_apply, hl]
  simp only [pairPV_symm]
  have e1 : ∀ (x' : stringWire d (loopWord b)) (r : stringWire d (pairWord b)),
      ∑ p : stringWire d (pairWord b), ∑ a : stringWire d (loopWord b), ∑ c : stringWire d (loopWord b),
        stringCross d (pairWord b) (loopWord b) (x', r) (p, a) *
          loopMul d b (pairSplit d b w).1 (x', (pairSplit d b r).1) *
          loopMul d b (pairSplit d b w).2 ((pairSplit d b r).2, c) * (pairPV d b z (fun _ => 1) p * (x a * y c)) =
        loopMul d b (pairSplit d b w).1 (x', (pairSplit d b r).1) *
          ((∑ u : stringWire d (loopWord b), ∑ a : stringWire d (loopWord b),
              loopCross d b (x', (pairSplit d b r).1) (u, a) * (z u * x a)) *
            ∑ c, loopMul d b (pairSplit d b w).2 ((pairSplit d b r).2, c) * y c) := by
    intro x' r
    rw [pairWord_sum d b]
    simp only [pairPV_symm, mul_one]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← pairCross_ones_second d b x' r u a, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [e1]
  set C : stringWire d (loopWord b) → stringWire d (loopWord b) → ℂ := fun x' r₁ =>
    ∑ u : stringWire d (loopWord b), ∑ a : stringWire d (loopWord b), loopCross d b (x', r₁) (u, a) * (z u * x a)
    with hC
  have e2 : ∀ (x' r₁ : stringWire d (loopWord b)),
      ∑ r₂ : stringWire d (loopWord b), loopMul d b (pairSplit d b w).1 (x', r₁) *
        (C x' r₁ * ∑ c, loopMul d b (pairSplit d b w).2 (r₂, c) * y c) =
        loopMul d b (pairSplit d b w).1 (x', r₁) * C x' r₁ * y (pairSplit d b w).2 := by
    intro x' r₁
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, loopMul_left_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  calc _ = ∑ x' : stringWire d (loopWord b), ∑ r₁ : stringWire d (loopWord b), ∑ r₂ : stringWire d (loopWord b),
        loopMul d b (pairSplit d b w).1 (x', r₁) *
          (C x' r₁ * ∑ c, loopMul d b (pairSplit d b w).2 (r₂, c) * y c) := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [pairWord_sum d b]
        simp only [Equiv.apply_symm_apply, hC]
    _ = ∑ x' : stringWire d (loopWord b), ∑ r₁ : stringWire d (loopWord b),
        loopMul d b (pairSplit d b w).1 (x', r₁) * C x' r₁ * y (pairSplit d b w).2 := by
        simp only [e2]
    _ = _ := by
        simp only [hC, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tv, Finset.sum_mul, Finset.mul_sum]

/-! ### The two insertions of the centre and the identity of pairs, as matrices -/

/-- **The insertion of the doubled wire as the first letter beside the unit**: `x ↦ x ⊗ 𝟙`. -/
def pairLeftIns : Matrix (stringWire d (pairWord b)) (stringWire d (loopWord b)) ℂ :=
  Matrix.of fun r x => if (pairSplit d b r).1 = x then 1 else 0

/-- **The insertion of the doubled wire as the second letter beside the unit**: `x ↦ 𝟙 ⊗ x`. -/
def pairRightIns : Matrix (stringWire d (pairWord b)) (stringWire d (loopWord b)) ℂ :=
  Matrix.of fun r x => if (pairSplit d b r).2 = x then 1 else 0

/-- **The coordinates of `𝖢 𝖢` as pairs**: `x ⊗ y ↦ x ⊗ y`. -/
def pairSplitIns : Matrix (stringWire d (pairWord b)) (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ :=
  Matrix.of fun r p => if pairSplit d b r = p then 1 else 0

theorem pairLeftIns_mulVec (x : stringWire d (loopWord b) → ℂ) : pairLeftIns d b *ᵥ x = pairPV d b x (fun _ => 1) := by
  funext r
  simp [pairLeftIns, pairPV, Matrix.mulVec, dotProduct]

theorem pairRightIns_mulVec (x : stringWire d (loopWord b) → ℂ) : pairRightIns d b *ᵥ x = pairPV d b (fun _ => 1) x := by
  funext r
  simp [pairRightIns, pairPV, Matrix.mulVec, dotProduct]

theorem pairSplitIns_mulVec_tv (x y : stringWire d (loopWord b) → ℂ) : pairSplitIns d b *ᵥ tv x y = pairPV d b x y := by
  funext r
  simp only [pairSplitIns, pairPV, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, tv]

theorem kron_mulVec_single_tv {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix W A ℂ) (Q : Matrix W B ℂ) (a : A) (c : B) :
    (P ⊗ₖ Q) *ᵥ Pi.single (a, c) 1 = tv (P *ᵥ Pi.single a 1) (Q *ᵥ Pi.single c 1) := by
  funext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, tv, Pi.single_apply,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

theorem pairPV_single (r : stringWire d (pairWord b)) :
    (Pi.single r 1 : stringWire d (pairWord b) → ℂ) =
      pairPV d b (Pi.single (pairSplit d b r).1 1) (Pi.single (pairSplit d b r).2 1) := by
  funext r'
  have hz : r' = r ↔ pairSplit d b r' = pairSplit d b r := (pairSplit d b).apply_eq_iff_eq.symm
  simp only [pairPV, Pi.single_apply, hz, Prod.ext_iff]
  split_ifs <;> simp_all

theorem submatrix_equiv_mulVec_comp {A B : Type} [Fintype A] [Fintype B] (N : Matrix A A ℂ) (e : B ≃ A)
    (v : A → ℂ) : N.submatrix e e *ᵥ (v ∘ e) = (N *ᵥ v) ∘ e := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp e (fun p => N (e r) p * v p)

theorem pairPV_eq_comp (x y : stringWire d (loopWord b) → ℂ) :
    pairPV d b x y = tv x y ∘ stringAppendEquiv d (loopWord b) (loopWord b) := rfl

theorem loopPairProj_pairPV (x y : stringWire d (loopWord b) → ℂ) :
    loopPairProj d b *ᵥ pairPV d b x y = pairPV d b (loopProj d b *ᵥ x) (loopProj d b *ᵥ y) := by
  rw [pairPV_eq_comp, pairPV_eq_comp, loopPairProj, submatrix_equiv_mulVec_comp, loop_kron_mulVec_tv]

theorem juxtProj_pairPV (x y : stringWire d (loopWord b) → ℂ) :
    juxtProj d (loopWord b) (loopWord b) *ᵥ pairPV d b x y =
      pairPV d b (gradeZeroProj d (loopWord b) *ᵥ x) (gradeZeroProj d (loopWord b) *ᵥ y) := by
  rw [pairPV_eq_comp, pairPV_eq_comp, juxtProj, submatrix_equiv_mulVec_comp, loop_kron_mulVec_tv]

/-- **The pairs of loops fix a pair of loops of grade zero**: `E_J (x ⊗ y) = x ⊗ y` for `x`, `y` fixed by `Q` and `Λ`. -/
theorem pairLoopsProj_pairPV {x y : stringWire d (loopWord b) → ℂ}
    (hxq : gradeZeroProj d (loopWord b) *ᵥ x = x) (hxl : loopProj d b *ᵥ x = x)
    (hyq : gradeZeroProj d (loopWord b) *ᵥ y = y) (hyl : loopProj d b *ᵥ y = y) :
    pairLoopsProj d b *ᵥ pairPV d b x y = pairPV d b x y := by
  have hJ : juxtProj d (loopWord b) (loopWord b) *ᵥ pairPV d b x y = pairPV d b x y := by
    rw [juxtProj_pairPV, hxq, hyq]
  rw [pairLoopsProj, ← Matrix.mulVec_mulVec, loopPairProj_pairPV, hxl, hyl, ← hJ, Matrix.mulVec_mulVec,
    gradeZeroProj_append_juxtProj]

theorem loopOnes_fixed : gradeZeroProj d (loopWord b) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 :=
  gradeZeroProj_ones d (loopWord b)

theorem centre_mulVec_fixed (x : stringWire d (loopWord b) → ℂ) :
    centreProj d b *ᵥ (centreProj d b *ᵥ x) = centreProj d b *ᵥ x := by
  rw [Matrix.mulVec_mulVec, (centreProj_spec d b).2.1]

/-- **The centre beside the unit is a pair of loops**: `E_J ℓ Z = ℓ Z`. -/
theorem pairLoopsProj_pairLeftIns : pairLoopsProj d b * pairLeftIns d b * centreProj d b = pairLeftIns d b * centreProj d b := by
  refine loop_matrix_ext_mulVec fun a => ?_
  obtain ⟨hq, hl⟩ := centre_fixed d b (centre_mulVec_fixed d b (Pi.single a 1))
  simp only [← Matrix.mulVec_mulVec, pairLeftIns_mulVec]
  exact pairLoopsProj_pairPV d b hq hl (loopOnes_fixed d b) (loopProj_spec d b).2.2.2.2.1

/-- **The centre beside the unit on the right is a pair of loops**: `E_J ρ Z = ρ Z`. -/
theorem pairLoopsProj_pairRightIns :
    pairLoopsProj d b * pairRightIns d b * centreProj d b = pairRightIns d b * centreProj d b := by
  refine loop_matrix_ext_mulVec fun a => ?_
  obtain ⟨hq, hl⟩ := centre_fixed d b (centre_mulVec_fixed d b (Pi.single a 1))
  simp only [← Matrix.mulVec_mulVec, pairRightIns_mulVec]
  exact pairLoopsProj_pairPV d b (loopOnes_fixed d b) (loopProj_spec d b).2.2.2.2.1 hq hl

/-- **The product of pairs on two copies of the centre beside the unit on the left**:
`v (ℓ Z ⊗ ℓ Z) = ℓ m (Z ⊗ Z)`. -/
theorem pairsMul_pairLeftIns : pairsMul d b * ((pairLeftIns d b * centreProj d b) ⊗ₖ (pairLeftIns d b * centreProj d b)) =
    pairLeftIns d b * loopMul d b * (centreProj d b ⊗ₖ centreProj d b) := by
  refine loop_matrix_ext_mulVec fun ⟨a, c⟩ => ?_
  obtain ⟨hq, -⟩ := centre_fixed d b (centre_mulVec_fixed d b (Pi.single a 1))
  obtain ⟨-, hl⟩ := centre_fixed d b (centre_mulVec_fixed d b (Pi.single c 1))
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_single_tv, pairLeftIns_mulVec]
  rw [pairsMul_pv_centre_left d b hq hl]

/-- **The product of pairs on two letters beside the unit on the right**: `v (ρ ⊗ ρ) = ρ m`. -/
theorem pairsMul_pairRightIns : pairsMul d b * (pairRightIns d b ⊗ₖ pairRightIns d b) = pairRightIns d b * loopMul d b := by
  refine loop_matrix_ext_mulVec fun ⟨a, c⟩ => ?_
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_single_tv, pairRightIns_mulVec]
  rw [pairsMul_pv_ones_right, tv_single]

/-- **The product of pairs on the centre beside the unit on the left and on the right**: `v (ℓ ⊗ ρ) = ι`, the
coordinates of pairs: `v((x ⊗ 𝟙) ⊗ (𝟙 ⊗ y)) = x ⊗ y`. -/
theorem pairsMul_pairLeftIns_pairRightIns : pairsMul d b * (pairLeftIns d b ⊗ₖ pairRightIns d b) = pairSplitIns d b := by
  refine loop_matrix_ext_mulVec fun ⟨a, c⟩ => ?_
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_single_tv, pairLeftIns_mulVec, pairRightIns_mulVec]
  rw [pairsMul_pv_ones_right, loopMul_ones_left, ← tv_single, pairSplitIns_mulVec_tv]

theorem pairLeftIns_ones : pairLeftIns d b *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  rw [pairLeftIns_mulVec]; funext r; simp [pairPV]

theorem pairRightIns_ones : pairRightIns d b *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  rw [pairRightIns_mulVec]; funext r; simp [pairPV]

theorem pairLeftIns_adj_pairPV (x y : stringWire d (loopWord b) → ℂ) :
    (pairLeftIns d b)ᴴ *ᵥ pairPV d b x y = (∑ w, y w) • x := by
  funext u
  simp only [pairLeftIns, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply, pairPV, Pi.smul_apply,
    smul_eq_mul]
  rw [pairWord_sum d b]
  simp only [Equiv.apply_symm_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single u (fun v _ hv => Finset.sum_eq_zero fun w _ => by rw [if_neg hv])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

/-! ### The grade of a product with a factor of grade zero -/

theorem eq_zero_of_mul_conjTranspose_self {A B : Type} [Fintype A] [Fintype B] {N : Matrix A B ℂ} (h : N * Nᴴ = 0) : N = 0 := by
  have h' : (Nᴴ)ᴴ * Nᴴ = 0 := by rw [Matrix.conjTranspose_conjTranspose]; exact h
  have := Matrix.conjTranspose_mul_self_eq_zero.mp h'
  rw [← Matrix.conjTranspose_conjTranspose N, this, Matrix.conjTranspose_zero]

/-- **The product with a factor of grade zero keeps the grade** (Lemma 15.63): `Q m (Q ⊗ 1) = m (Q ⊗ Q)`. -/
theorem gradeZero_mul_left :
    gradeZeroProj d (loopWord b) * loopMul d b *
        (gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) =
      loopMul d b * (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)) := by
  set Q := gradeZeroProj d (loopWord b) with hQd
  set m := loopMul d b
  set s : ℂ := (((fineCount d b * fineCount d (!b) : ℕ) : ℂ))⁻¹
  have hQ := gradeZeroProj_isOrth d (loopWord b)
  have hQh : Qᴴ = Q := hQ.hermitian
  have hQi : Q * Q = Q := hQ.idempotent
  have hL : m * (Q ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) * mᴴ = s • 1 :=
    loopMul_gram_left d b
  have hG : m * (Q ⊗ₖ Q) * mᴴ = s • Q := loopMul_gram d b
  set I : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ := 1
  have hIQ : (I - Q) * (I - Q) = I - Q := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQi]
    simp only [I, Matrix.one_mul, Matrix.mul_one]
    abel
  have hks : Q ⊗ₖ (I - Q) = Q ⊗ₖ I - Q ⊗ₖ Q := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [Matrix.kroneckerMap_apply, mul_sub]
  have hB : (Q * (m * (Q ⊗ₖ (I - Q)))) * (Q * (m * (Q ⊗ₖ (I - Q))))ᴴ = 0 := by
    have e1 : (Q ⊗ₖ (I - Q)) * (Q ⊗ₖ (I - Q))ᴴ = Q ⊗ₖ (I - Q) := by
      rw [Matrix.conjTranspose_kronecker, hQh, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh,
        ← Matrix.mul_kronecker_mul, hQi, hIQ]
    have e2 : m * (Q ⊗ₖ (I - Q)) * mᴴ = s • (I - Q) := by
      rw [hks, Matrix.mul_sub, Matrix.sub_mul, hL, hG, smul_sub]
    calc (Q * (m * (Q ⊗ₖ (I - Q)))) * (Q * (m * (Q ⊗ₖ (I - Q))))ᴴ
        = Q * (m * ((Q ⊗ₖ (I - Q)) * (Q ⊗ₖ (I - Q))ᴴ) * mᴴ) * Qᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by
          rw [e1, e2, hQh, Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_sub, I, Matrix.mul_one, hQi, sub_self, Matrix.zero_mul, smul_zero]
  have hC : ((I - Q) * (m * (Q ⊗ₖ Q))) * ((I - Q) * (m * (Q ⊗ₖ Q)))ᴴ = 0 := by
    have e1 : (Q ⊗ₖ Q) * (Q ⊗ₖ Q)ᴴ = Q ⊗ₖ Q := by
      rw [Matrix.conjTranspose_kronecker, hQh, ← Matrix.mul_kronecker_mul, hQi]
    calc ((I - Q) * (m * (Q ⊗ₖ Q))) * ((I - Q) * (m * (Q ⊗ₖ Q)))ᴴ
        = (I - Q) * (m * ((Q ⊗ₖ Q) * (Q ⊗ₖ Q)ᴴ) * mᴴ) * (I - Q)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by
          rw [e1, hG, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh, Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.sub_mul, I, Matrix.one_mul, hQi, sub_self, Matrix.zero_mul, smul_zero]
  have hB0 := eq_zero_of_mul_conjTranspose_self hB
  have hC0 := eq_zero_of_mul_conjTranspose_self hC
  have hsplit : Q ⊗ₖ I = Q ⊗ₖ Q + Q ⊗ₖ (I - Q) := by rw [← Matrix.kronecker_add, add_sub_cancel]
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hC0
  rw [hsplit, Matrix.mul_add, Matrix.mul_assoc Q m, Matrix.mul_assoc Q m, ← hC0, hB0, add_zero]

/-- The loops are closed under the product, as matrices: `Λ m (Λ ⊗ Λ) = m (Λ ⊗ Λ)`. -/
theorem loopProj_mul_loops :
    loopProj d b * loopMul d b * (loopProj d b ⊗ₖ loopProj d b) = loopMul d b * (loopProj d b ⊗ₖ loopProj d b) := by
  have hP := (loopProj_spec d b).2.2.2.1
  refine loop_matrix_ext_mulVec fun ⟨a, c⟩ => ?_
  have fa : loopProj d b *ᵥ (loopProj d b *ᵥ Pi.single a 1) = loopProj d b *ᵥ Pi.single a 1 := by
    rw [Matrix.mulVec_mulVec, hP.idempotent]
  have fc : loopProj d b *ᵥ (loopProj d b *ᵥ Pi.single c 1) = loopProj d b *ᵥ Pi.single c 1 := by
    rw [Matrix.mulVec_mulVec, hP.idempotent]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_single_tv]
  exact loopProj_mul_closed d b (loopMul_assoc d b) fa fc

/-- **The centre times a loop, cut to the centre, is the centre times the cut loop**:
`Z m (Z ⊗ Λ) = m (Z ⊗ Z)`. -/
theorem centre_mul_loop :
    centreProj d b * loopMul d b * (centreProj d b ⊗ₖ loopProj d b) =
      loopMul d b * (centreProj d b ⊗ₖ centreProj d b) := by
  have hP := (loopProj_spec d b).2.2.2.1
  obtain ⟨-, hZi, hQZ, -, -⟩ := centreProj_spec d b
  have hΛZ : loopProj d b * centreProj d b = centreProj d b := by
    rw [centreProj, ← Matrix.mul_assoc, loopProj_comm, Matrix.mul_assoc, hP.idempotent]
  have e1 : centreProj d b ⊗ₖ loopProj d b = (loopProj d b ⊗ₖ loopProj d b) * (centreProj d b ⊗ₖ loopProj d b) := by
    rw [← Matrix.mul_kronecker_mul, hΛZ, hP.idempotent]
  have e2 : centreProj d b ⊗ₖ loopProj d b =
      (gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *
        (centreProj d b ⊗ₖ loopProj d b) := by
    rw [← Matrix.mul_kronecker_mul, hQZ, Matrix.one_mul]
  have e3 : (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)) * (centreProj d b ⊗ₖ loopProj d b) =
      centreProj d b ⊗ₖ centreProj d b := by
    rw [← Matrix.mul_kronecker_mul, hQZ]; rfl
  calc centreProj d b * loopMul d b * (centreProj d b ⊗ₖ loopProj d b)
      = gradeZeroProj d (loopWord b) * (loopProj d b * loopMul d b * (loopProj d b ⊗ₖ loopProj d b)) *
          (centreProj d b ⊗ₖ loopProj d b) := by
        conv_lhs => rw [e1]
        simp only [centreProj, Matrix.mul_assoc]
    _ = gradeZeroProj d (loopWord b) * loopMul d b *
          (gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *
          (centreProj d b ⊗ₖ loopProj d b) := by
        rw [loopProj_mul_loops]
        simp only [Matrix.mul_assoc]
        rw [← e1]
        conv_lhs => rw [e2]
    _ = _ := by rw [gradeZero_mul_left, Matrix.mul_assoc, e3]

/-- **The left insertion read back on the first letter** (the Frobenius premise, on the strings):
`ℓ^* v (ℓ Z ⊗ (Λ ⊗ Λ)) = m (Z ⊗ ℓ^* (Λ ⊗ Λ))`. -/
theorem pairLeftIns_adj_pairsMul :
    (pairLeftIns d b)ᴴ * pairsMul d b * ((pairLeftIns d b * centreProj d b) ⊗ₖ loopPairProj d b) =
      loopMul d b * (centreProj d b ⊗ₖ ((pairLeftIns d b)ᴴ * loopPairProj d b)) := by
  have hP := (loopProj_spec d b).2.2.2.1
  refine loop_matrix_ext_mulVec fun ⟨a, p⟩ => ?_
  obtain ⟨hq, -⟩ := centre_fixed d b (centre_mulVec_fixed d b (Pi.single a 1))
  have fx : loopProj d b *ᵥ (loopProj d b *ᵥ Pi.single (pairSplit d b p).1 1) =
      loopProj d b *ᵥ Pi.single (pairSplit d b p).1 1 := by
    rw [Matrix.mulVec_mulVec, hP.idempotent]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_single_tv, pairLeftIns_mulVec]
  rw [pairPV_single d b p, loopPairProj_pairPV, pairsMul_pv_centre_left d b hq fx, pairLeftIns_adj_pairPV,
    pairLeftIns_adj_pairPV]
  funext u
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_tv_apply, tv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end SymPlGH.Paper.Section15Steps
