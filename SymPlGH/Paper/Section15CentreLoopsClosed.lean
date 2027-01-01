module

public import SymPlGH.Paper.Section15LoopsPassageLaw
public import SymPlGH.Paper.Section15LoopsSubalgebra
public import SymPlGH.Paper.Section15GradeZeroKeeps

@[expose] public section

/-!
# Section 15.12, Step 4 (Lemma 15.64 (ii)): the loops of the doubled wire form a subalgebra

On the doubled wire `𝖢` the passage of the grade-zero algebra `𝔅` keeps `𝔅` in the passing letter (15.keeps), and its
passage through a product is the passage through the first factor, then through the second (`loopCross_mul_law`,
`stringCross_append_right`). So the product of two loops is a loop (`isLoop_mul`): the range of the projection `Λ` of
the loops is closed under the product (`loopProj_mul_closed`).

* `loopCross_keep_vec`, `loopCross_pass_vec`: the two hypotheses on the vectors;
* `isLoop_iff_loopProj`: the loops are the fixed vectors of `Λ`;
* `loopProj_mul_closed`: **the product of two loops is a loop**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

theorem kron_one_mulVec_tv {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix A A ℂ) (y : A → ℂ) (u : B → ℂ) :
    (P ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ (fun p : A × B => y p.1 * u p.2) = fun p => (P *ᵥ y) p.1 * u p.2 := by
  funext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem loop_one_kron_mulVec_apply {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix B B ℂ) (V : A × B → ℂ) (a : A) (z : B) :
    (((1 : Matrix A A ℂ) ⊗ₖ P) *ᵥ V) (a, z) = (P *ᵥ fun z' => V (a, z')) z := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx])
    (fun h => absurd (Finset.mem_univ a) h)]
  simp

/-- **The passage keeps the grade-zero algebra in the passing letter.** -/
theorem loopCross_keep_vec (b : Bool) (y : stringWire d (loopWord b) → ℂ)
    (hy : gradeZeroProj d (loopWord b) *ᵥ y = y) (u : stringWire d (loopWord b) → ℂ) (u' : stringWire d (loopWord b)) :
    gradeZeroProj d (loopWord b) *ᵥ (fun z => (loopCross d b *ᵥ tv y u) (u', z)) =
      fun z => (loopCross d b *ᵥ tv y u) (u', z) := by
  have hK : KeepsPart (gradeZeroProj d (loopWord b)) (loopCross d b) :=
    keeps_gradeZero (stringWireA d (loopWord b)) (loopWord b) (GradeZeroString.ofActual d _ (gradeZeroProj_actual d _))
      (stringOnes_ne d (loopWord b)) (fun l _ => stringWireA_ones d (loopWord b) l.1)
  have e : loopCross d b *ᵥ tv y u = ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ
      gradeZeroProj d (loopWord b)) *ᵥ (loopCross d b *ᵥ tv y u) := by
    have h1 : tv y u = (gradeZeroProj d (loopWord b) ⊗ₖ
        (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *ᵥ tv y u := by
      rw [show tv y u = (fun p => y p.1 * u p.2) from rfl, kron_one_mulVec_tv, hy]
    conv_lhs => rw [h1]
    rw [Matrix.mulVec_mulVec, hK, ← Matrix.mulVec_mulVec]
  funext z
  rw [congrFun e (u', z), loop_one_kron_mulVec_apply]

theorem loopKron_one_mulVec_apply {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {A' : Type}
    [Fintype A'] (P : Matrix A A' ℂ) (V : A' × B → ℂ) (a : A) (z : B) :
    ((P ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ V) (a, z) = ∑ a', P a a' * V (a', z) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single z (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ z) h)]
  simp

theorem one_kron_mulVec_tv' {A B B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype B']
    (P : Matrix B B' ℂ) (y : A → ℂ) (u : B' → ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ P) *ᵥ (fun p : A × B' => y p.1 * u p.2) = fun p => y p.1 * (P *ᵥ u) p.2 := by
  funext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx])
    (fun h => absurd (Finset.mem_univ a) h)]
  simp only [ite_true, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **The passage of an element of the grade-zero algebra through a product**, on the vectors: the passage through
the first factor, then the passage of the passing letter through the second. -/
theorem loopCross_pass_vec (b : Bool) (y : stringWire d (loopWord b) → ℂ)
    (hy : gradeZeroProj d (loopWord b) *ᵥ y = y) (u v : stringWire d (loopWord b) → ℂ)
    (o y'' : stringWire d (loopWord b)) :
    (loopCross d b *ᵥ tv y (loopMul d b *ᵥ tv u v)) (o, y'') =
      ∑ u', ∑ v', loopMul d b o (u', v') * ∑ z, (loopCross d b *ᵥ tv y u) (u', z) *
        (loopCross d b *ᵥ tv (Pi.single z 1) v) (v', y'') := by
  set w' : stringWire d (loopWord b ++ loopWord b) → ℂ := fun q => tv u v (stringAppendEquiv d (loopWord b) (loopWord b) q) with hw'
  have h1 : loopMul d b *ᵥ tv u v = loopMulJ d b *ᵥ w' := by
    funext z
    simp only [loopMulJ, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, hw']
    exact (Equiv.sum_comp (stringAppendEquiv d (loopWord b) (loopWord b)) (fun p => loopMul d b z p * tv u v p)).symm
  have hQ : (gradeZeroProj d (loopWord b) ⊗ₖ
      (1 : Matrix (stringWire d (loopWord b ++ loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ)) *ᵥ
        (fun p : stringWire d (loopWord b) × stringWire d (loopWord b ++ loopWord b) => y p.1 * w' p.2) = (fun p : stringWire d (loopWord b) × stringWire d (loopWord b ++ loopWord b) => y p.1 * w' p.2) := by
    rw [kron_one_mulVec_tv, hy]
  have h2 : tv y (loopMulJ d b *ᵥ w') = ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ
      loopMulJ d b) *ᵥ (fun p : stringWire d (loopWord b) × stringWire d (loopWord b ++ loopWord b) => y p.1 * w' p.2) := by
    rw [one_kron_mulVec_tv']
    rfl
  have h3 : loopCross d b *ᵥ tv y (loopMul d b *ᵥ tv u v) =
      (loopMulJ d b ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *ᵥ
        (stringCross d (loopWord b) (loopWord b ++ loopWord b) *ᵥ (fun p : stringWire d (loopWord b) × stringWire d (loopWord b ++ loopWord b) => y p.1 * w' p.2)) := by
    rw [h1, h2, ← hQ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hl := loopCross_mul_law d b
    rw [show loopCross d b = stringCross d (loopWord b) (loopWord b) from rfl, hl,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h3, loopKron_one_mulVec_apply]
  rw [← (stringAppendEquiv d (loopWord b) (loopWord b)).symm.sum_comp]
  simp only [loopMulJ, Matrix.submatrix_apply, id, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
  congr 1
  have hr : ∀ z, (loopCross d b *ᵥ tv (Pi.single z 1) v) (v', y'') =
      ∑ x2, loopCross d b (v', y'') (z, x2) * v x2 := fun z => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tv]
    rw [Finset.sum_eq_single z (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [Pi.single_apply, hx])
      (fun h => absurd (Finset.mem_univ z) h)]
    simp
  simp only [hr]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [stringCross_append_right, Equiv.apply_symm_apply]
  have hx : ∀ p, (∑ x' : stringWire d (loopWord b ++ loopWord b),
      (∑ z, stringCross d (loopWord b) (loopWord b) (u', z) (p, (stringAppendEquiv d (loopWord b) (loopWord b) x').1) *
        stringCross d (loopWord b) (loopWord b) (v', y'') (z, (stringAppendEquiv d (loopWord b) (loopWord b) x').2)) *
          (y p * w' x')) =
      ∑ x1, ∑ x2, ∑ z, stringCross d (loopWord b) (loopWord b) (u', z) (p, x1) *
        stringCross d (loopWord b) (loopWord b) (v', y'') (z, x2) * (y p * (u x1 * v x2)) := by
    intro p
    rw [← (stringAppendEquiv d (loopWord b) (loopWord b)).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, hw', tv, Fintype.sum_prod_type, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun p _ => hx p).trans ?_
  simp only [tv, Finset.sum_mul, Finset.mul_sum]
  exact sum4_eq ⟨fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1), fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1),
    fun _ => rfl, fun _ => rfl⟩ fun _ => by
      rw [show loopCross d b = stringCross d (loopWord b) (loopWord b) from rfl]; simp only [Equiv.coe_fn_mk]; ring

/-- **The loops are the fixed vectors of `Λ`** (Step 4). -/
theorem isLoop_iff_loopProj (b : Bool) (x : stringWire d (loopWord b) → ℂ) :
    IsLoop (loopMul d b) (loopCross d b) (gradeZeroProj d (loopWord b)) x ↔ loopProj d b *ᵥ x = x := by
  rw [loopProj_fixed_iff]
  unfold IsLoop loopRightMul
  simp only [← Matrix.mulVec_mulVec]
  rfl

/-- **The product of two loops is a loop** (Step 4 (ii)), given the associativity of the product. -/
theorem loopProj_mul_closed (b : Bool)
    (ha : loopMul d b * multiplyFirstPair (loopMul d b) =
      loopMul d b * ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ loopMul d b))
    {x y : stringWire d (loopWord b) → ℂ} (hx : loopProj d b *ᵥ x = x) (hy : loopProj d b *ᵥ y = y) :
    loopProj d b *ᵥ (loopMul d b *ᵥ tv x y) = loopMul d b *ᵥ tv x y := by
  rw [← isLoop_iff_loopProj] at hx hy ⊢
  exact isLoop_mul ha (fun y' hy' u v o z => loopCross_pass_vec d b y' hy' u v o z)
    (fun y' hy' u u' => loopCross_keep_vec d b y' hy' u u') hx hy

end SymPlGH.Paper.Section15Steps
