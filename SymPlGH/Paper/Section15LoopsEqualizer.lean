module

public import SymPlGH.Paper.Section15LoopsEndCutForm

@[expose] public section

/-!
# Section 15.12, Step 4 (Lemma 15.64): the range of the projection `Λ` is the space of the loops

A **loop** is an element `x` of the doubled wire `𝖢` with `y x = x ◁ y` for every `y` of the grade-zero algebra
`𝔅 = Q 𝖢`, where `x ◁ y = m c (y ⊗ x)`. The range of the projection `Λ` of Step 4 is the equalizer of the two maps
`A x = λ* x` and `B x = Σ 𝔴₁ ⊗ (x ◁ 𝔴₂)`. Here:

* the cup of `𝖢` is the matrix `V = m* 𝟙`, `V_{(a,b),(c,d)} = conj τ_{(a,d),(b,c)}`, a symmetric unitary
  (`loopMul_adj_ones`, `loopCupV_unitary`, `loopCupV_symm`), and `m* x = (1 ⊗ m)(V ⊗ x)` (`loopMul_frobenius`);
* hence `A x = Σ 𝔴₁ ⊗ 𝔴₂ x` (`loopLeft_apply`), and with `D = L_x - R_x`, `L_x y = y x`, `R_x y = x ◁ y`,
  `A x - B x` is the flattening `W Dᵀ` of the cup `W = Q V = V Qᵀ`;
* `W Dᵀ = 0` exactly when `D Q = 0`.

So `Λ x = x` exactly when `x` is a loop (`loopProj_fixed_iff`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-! ### Two identities of the passage `τ` -/

/-- `Σ_v conj τ_{(i,v),(j,k)} τ_{(k,l),(v,a)} = [i = a] conj τ_{(i,l),(j,k)}`. -/
theorem finePass_frob (b : Bool) (i : fineWire d b) (j : fineWire d (!b)) (k : fineWire d b)
    (l : fineWire d (!b)) (a : fineWire d b) :
    ∑ v, star (finePass d (!b) b (i, v) (j, k)) * finePass d (!b) b (k, l) (v, a) =
      if i = a then star (finePass d (!b) b (i, l) (j, k)) else 0 := by
  have hB := finePass_adjoint_blocks d (!b) b
  have hr : ∀ v, finePass d (!b) b (k, l) (v, a) = finePass d (!b) b (a, v) (l, k) := fun v =>
    finePass_reflect d (!b) b (k, l) (v, a)
  have hh' : ∀ v, finePass d (!b) b (a, v) (l, k) = star (finePass d (!b) b (a, l) (v, k)) := by
    intro v
    have hv := congrFun (congrFun (hB.hermitian k a).eq v) l
    simpa only [Matrix.conjTranspose_apply, passageBlock, star_star] using hv
  have e := congrFun (congrFun (hB.rowProduct k i a) j) l
  simp only [Matrix.mul_apply, passageBlock, Matrix.conjTranspose_apply] at e
  calc ∑ v, star (finePass d (!b) b (i, v) (j, k)) * finePass d (!b) b (k, l) (v, a)
      = ∑ v, star (finePass d (!b) b (i, v) (j, k)) * star (finePass d (!b) b (a, l) (v, k)) :=
        Finset.sum_congr rfl fun v _ => by rw [hr v, hh' v]
    _ = _ := by
        rw [e]
        split_ifs <;> rfl

/-- **The cup of the doubled wire is unitary**: `Σ_{c,f} conj τ_{(a,f),(e,c)} τ_{(a',f),(e',c)} = [a = a'][e = e']`. -/
theorem finePass_realign_unitary (b : Bool) (a a' : fineWire d b) (e e' : fineWire d (!b)) :
    ∑ c : fineWire d b, ∑ f : fineWire d (!b), star (finePass d (!b) b (a, f) (e, c)) *
      finePass d (!b) b (a', f) (e', c) = if a = a' ∧ e = e' then 1 else 0 := by
  have P := finePass_checkerboard d (!b) b
  have h1 : ∀ c f, star (finePass d (!b) b (a, f) (e, c)) = finePass d (!b) b (c, f) (e, a) := by
    intro c f
    have hv := congrFun (congrFun (P.hermitian f e).eq c) a
    simpa only [Matrix.conjTranspose_apply, passageBlock] using hv
  have h2 : ∀ c f, finePass d (!b) b (a', f) (e', c) = star (finePass d (!b) b (c, f) (e', a')) := by
    intro c f
    have hv := congrFun (congrFun (P.hermitian f e').eq a') c
    simp only [Matrix.conjTranspose_apply, passageBlock] at hv
    exact hv.symm
  have hu := congrFun (congrFun ((fine_passages d).1 (!b) b).2.1 (e', a')) (e, a)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply] at hu
  calc ∑ c : fineWire d b, ∑ f : fineWire d (!b), star (finePass d (!b) b (a, f) (e, c)) *
        finePass d (!b) b (a', f) (e', c)
      = ∑ c : fineWire d b, ∑ f : fineWire d (!b), star (finePass d (!b) b (c, f) (e', a')) *
          finePass d (!b) b (c, f) (e, a) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => by rw [h1, h2, mul_comm]
    _ = _ := by
        rw [hu]
        by_cases ha : a = a'
        · subst ha
          by_cases he : e = e'
          · subst he; simp
          · simp [he, Ne.symm he]
        · simp [ha, Ne.symm ha]

/-! ### The cup of the doubled wire -/

/-- **The cup `V = m* 𝟙` of the doubled wire**: `V_{(a,b),(c,d)} = conj τ_{(a,d),(b,c)}`. -/
def loopCupV (b : Bool) : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ :=
  Matrix.of fun y₁ y₂ => star (finePass d (!b) b ((loopPair d b y₁).1, (loopPair d b y₂).2)
    ((loopPair d b y₁).2, (loopPair d b y₂).1))

theorem loopMul_adj_ones (b : Bool) (y₁ y₂ : stringWire d (loopWord b)) :
    ∑ z, star (loopMul d b z (y₁, y₂)) = loopCupV d b y₁ y₂ := by
  rw [loopWire_sum]
  simp only [loopMul_apply, Equiv.apply_symm_apply, ite_and, star_ite, star_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', loopCupV]

/-- **The Frobenius identity** `m* x = (1 ⊗ m)(V ⊗ x)`: `conj m_{x',(p₁,p₂)} = Σ_y V_{p₁,y} m_{p₂,(y,x')}`. -/
theorem loopMul_frobenius (b : Bool) (x' : stringWire d (loopWord b))
    (p₁ p₂ : stringWire d (loopWord b)) :
    star (loopMul d b x' (p₁, p₂)) = ∑ y, loopCupV d b p₁ y * loopMul d b p₂ (y, x') := by
  rw [loopWire_sum]
  simp only [loopMul_apply, loopCupV, Matrix.of_apply, Equiv.apply_symm_apply, ite_and, mul_ite, mul_zero, star_ite,
    star_zero]
  generalize loopPair d b x' = xp
  generalize loopPair d b p₁ = pp₁
  generalize loopPair d b p₂ = pp₂
  obtain ⟨x₁, x₂⟩ := xp
  obtain ⟨i, j⟩ := pp₁
  obtain ⟨k, l⟩ := pp₂
  dsimp only
  rw [Finset.sum_eq_single k (fun u _ hu => Finset.sum_eq_zero fun v _ => by simp [Ne.symm hu]) (by simp)]
  simp only [↓reduceIte, ite_true]
  by_cases hl : l = x₂
  · subst hl
    simp only [↓reduceIte, ite_true]
    rw [finePass_frob d b i j k l x₁]
    by_cases h1 : x₁ = i
    · subst h1; simp
    · simp [h1, Ne.symm h1]
  · simp [hl, Ne.symm hl]

theorem loopCupV_unitary (b : Bool) : loopCupV d b * (loopCupV d b)ᴴ = 1 := by
  ext y₁ y₁'
  rw [Matrix.mul_apply, loopWire_sum]
  simp only [loopCupV, Matrix.of_apply, Matrix.conjTranspose_apply, star_star, Equiv.apply_symm_apply]
  have e := finePass_realign_unitary d b (loopPair d b y₁).1 (loopPair d b y₁').1 (loopPair d b y₁).2
    (loopPair d b y₁').2
  rw [e, Matrix.one_apply]
  have hz : (y₁ = y₁') ↔ ((loopPair d b y₁).1 = (loopPair d b y₁').1 ∧ (loopPair d b y₁).2 = (loopPair d b y₁').2) := by
    rw [← Prod.ext_iff, (loopPair d b).apply_eq_iff_eq]
  simp only [hz]

theorem loopCupV_symm (b : Bool) : (loopCupV d b)ᵀ = loopCupV d b := by
  ext y₁ y₂
  simp only [Matrix.transpose_apply, loopCupV, Matrix.of_apply]
  rw [finePass_reflect d (!b) b]
  rfl

/-! ### The map `A` is the left multiplication bent on the cup -/

/-- The flattened cup `W_{k₁,k₂} = 𝔴(k₁, k₂)`. -/
def loopCupMat (b : Bool) : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ :=
  Matrix.of fun k₁ k₂ => loopCup d b (k₁, k₂)

theorem loopLeft_eq (b : Bool) : loopLeft d b = (gradeZeroProj d (loopWord b) ⊗ₖ
    (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) * (loopMul d b)ᴴ := by
  rw [loopLeft, loopLam, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    (gradeZeroProj_isOrth' d (loopWord b)).2, Matrix.conjTranspose_one]

theorem loopLeft_entry' (b : Bool) (k : stringWire d (loopWord b) × stringWire d (loopWord b))
    (x' : stringWire d (loopWord b)) :
    loopLeft d b k x' = ∑ y₁, gradeZeroProj d (loopWord b) k.1 y₁ * star (loopMul d b x' (y₁, k.2)) := by
  rw [loopLeft_eq, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_eq_single k.2 (fun w _ hw => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hw])
    (by simp)]
  simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]

theorem loopCupMat_eq (b : Bool) : loopCupMat d b = gradeZeroProj d (loopWord b) * loopCupV d b := by
  ext k₁ k₂
  simp only [loopCupMat, Matrix.of_apply, loopCup, Matrix.mulVec, dotProduct, mul_one, Matrix.mul_apply]
  simp only [loopLeft_entry']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, loopMul_adj_ones]

theorem loopCupMat_eq_both (b : Bool) :
    loopCupMat d b = gradeZeroProj d (loopWord b) * loopCupV d b * (gradeZeroProj d (loopWord b))ᵀ := by
  ext k₁ k₂
  rw [loopCupMat, Matrix.of_apply, loopCup_eq]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, loopOnes, Matrix.of_apply, mul_one]
  simp only [← loopMul_adj_ones d b]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [SymPlGH.Evaluation.Odd.Fine.sum_three_rev]
  refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun z _ => ?_
  ring

theorem loopCupMat_transpose (b : Bool) : (loopCupMat d b)ᵀ = loopCupMat d b := by
  rw [loopCupMat_eq_both, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, loopCupV_symm,
    Matrix.mul_assoc]

/-- `Q V = V Qᵀ`. -/
theorem loopCupV_comm (b : Bool) :
    gradeZeroProj d (loopWord b) * loopCupV d b = loopCupV d b * (gradeZeroProj d (loopWord b))ᵀ := by
  have h := loopCupMat_transpose d b
  rw [loopCupMat_eq, Matrix.transpose_mul, loopCupV_symm] at h
  exact h.symm

/-- **The map `A` is the left multiplication bent on the cup**: `A x = Σ 𝔴₁ ⊗ 𝔴₂ x`. -/
theorem loopLeft_apply (b : Bool) (x : stringWire d (loopWord b) → ℂ)
    (k : stringWire d (loopWord b) × stringWire d (loopWord b)) :
    (loopLeft d b *ᵥ x) k = ∑ y, loopCup d b (k.1, y) * ∑ x', loopMul d b k.2 (y, x') * x x' := by
  have hc : ∀ k₁ y, loopCup d b (k₁, y) = ∑ y₁, gradeZeroProj d (loopWord b) k₁ y₁ * loopCupV d b y₁ y := by
    intro k₁ y
    have := congrFun (congrFun (loopCupMat_eq d b) k₁) y
    simpa [loopCupMat, Matrix.mul_apply] using this
  have hA : ∀ x', loopLeft d b k x' = ∑ y, loopCup d b (k.1, y) * loopMul d b k.2 (y, x') := by
    intro x'
    rw [loopLeft_entry']
    simp only [loopMul_frobenius, hc, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y₁ _ => ?_
    ring
  simp only [Matrix.mulVec, dotProduct, hA, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

/-! ### The equalizer is the space of the loops -/

/-- `D = L_x - R_x`: `D y = y x - x ◁ y`, as a matrix. -/
def loopDefect (b : Bool) (x : stringWire d (loopWord b) → ℂ) :
    Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ :=
  Matrix.of fun z y => ∑ x', (loopMul d b z (y, x') - loopRightMul d b z (y, x')) * x x'

theorem loopLeft_sub_right (b : Bool) (x : stringWire d (loopWord b) → ℂ)
    (k : stringWire d (loopWord b) × stringWire d (loopWord b)) :
    (loopLeft d b *ᵥ x) k - (loopRight d b *ᵥ x) k = (loopCupMat d b * (loopDefect d b x)ᵀ) k.1 k.2 := by
  rw [loopLeft_apply]
  simp only [loopRight, loopCupMat, loopDefect, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

theorem loopEqualizer_iff (b : Bool) (x : stringWire d (loopWord b) → ℂ) :
    loopLeft d b *ᵥ x = loopRight d b *ᵥ x ↔ loopDefect d b x * gradeZeroProj d (loopWord b) = 0 := by
  set Q := gradeZeroProj d (loopWord b)
  set V := loopCupV d b
  set Dm := loopDefect d b x
  have hW : loopCupMat d b = V * Qᵀ := by rw [loopCupMat_eq, loopCupV_comm]
  have hW' : loopCupMat d b = Q * V := loopCupMat_eq d b
  have hV : Vᴴ * V = 1 := mul_eq_one_comm.mp (loopCupV_unitary d b)
  have step : loopLeft d b *ᵥ x = loopRight d b *ᵥ x ↔ loopCupMat d b * Dmᵀ = 0 := by
    constructor
    · intro h
      ext k₁ k₂
      rw [← loopLeft_sub_right d b x (k₁, k₂), h, sub_self, Matrix.zero_apply]
    · intro h
      funext k
      have e := loopLeft_sub_right d b x k
      rw [h, Matrix.zero_apply, sub_eq_zero] at e
      exact e
  rw [step]
  constructor
  · intro h
    -- `Qᵀ Dᵀ = Vᴴ (Q V) Dᵀ = Vᴴ W Dᵀ = 0`
    have e : Qᵀ * Dmᵀ = Vᴴ * (loopCupMat d b * Dmᵀ) := by
      rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
    rw [h, Matrix.mul_zero] at e
    have e2 := congrArg Matrix.transpose e
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.transpose_zero] at e2
  · intro h
    have e : (Dm * Q)ᵀ = 0 := by rw [h, Matrix.transpose_zero]
    rw [Matrix.transpose_mul] at e
    rw [hW, Matrix.mul_assoc, e, Matrix.mul_zero]

/-- **The range of `Λ` is the space of the loops** (Step 4): `Λ x = x` exactly when `y x = x ◁ y` for every `y` of
the grade-zero algebra, `Q y = y`. -/
theorem loopProj_fixed_iff (b : Bool) (x : stringWire d (loopWord b) → ℂ) :
    loopProj d b *ᵥ x = x ↔ ∀ y : stringWire d (loopWord b) → ℂ, gradeZeroProj d (loopWord b) *ᵥ y = y →
      loopMul d b *ᵥ (fun p => y p.1 * x p.2) = loopRightMul d b *ᵥ (fun p => y p.1 * x p.2) := by
  rw [(loopProj_spec d b).2.2.2.2.2.1 x, loopEqualizer_iff]
  have hD : ∀ y : stringWire d (loopWord b) → ℂ, loopDefect d b x *ᵥ y =
      loopMul d b *ᵥ (fun p => y p.1 * x p.2) - loopRightMul d b *ᵥ (fun p => y p.1 * x p.2) := by
    intro y
    funext z
    simp only [loopDefect, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Fintype.sum_prod_type,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x' _ => ?_
    ring
  constructor
  · intro h y hy
    have e : loopDefect d b x *ᵥ y = 0 := by
      rw [← hy, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
    rw [hD, sub_eq_zero] at e
    exact e
  · intro h
    ext z y
    have hy : gradeZeroProj d (loopWord b) *ᵥ (gradeZeroProj d (loopWord b)).col y =
        (gradeZeroProj d (loopWord b)).col y := by
      funext w
      have := congrFun (congrFun (gradeZeroProj_idem d (loopWord b)) w) y
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
    have e := h _ hy
    have e2 : loopDefect d b x *ᵥ (gradeZeroProj d (loopWord b)).col y = 0 := by rw [hD, e, sub_self]
    have e3 := congrFun e2 z
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using e3

end SymPlGH.Paper.Section15Steps
