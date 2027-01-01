module

public import SymPlGH.Paper.Section15SecondWirePsi
public import SymPlGH.Paper.Section15SecondWireBundleW
public import SymPlGH.Paper.Section15DualLegLiftsObjects
public import SymPlGH.Paper.Section15StepsLiftsJunctions
public import SymPlGH.Paper.Section15StepsLiftsMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsConcatRules
public import SymPlGH.Paper.Section15DualLegPlaceLawsInstances
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete

/-!
# Lemma 15.43(iv) and Lemma 15.68 for `J′`: the lift of the object of `J′` at the dual leg

At the charts `K′ = dualLegCharts M` (Lemma 15.17(a)) the leg is `Vᵛ` and its dual `V`: the leg `M′ = l(p_c)(𝒩 ⊗ Vᵛ)`,
the leg `H′ = r(p_c)(𝒩 ⊗ V)` and the host `E′ = M′ ⊗_𝒩 H′ = (Vᵛ V)^c`. The lift `X^♮` of an object at the shore, with
its passages `R_{X,T}` and the map `W` of rule (L3), is a lift of the object at `K′`: with the insertion at the place
`placeCutV = W (p_c ⊗ 1)`,

* `φ′ = R_{X,Vᵛ} (placeCutV ⊗ 1) : X ⊗ M′ → M′ ⊗_𝒩 X^♮` (`phiDualV`) and `ψ′ = (1 ⊗ placeCutV^*) R_{X,V}` (`psiV`);
* the sources, ranges and actions of `φ′` and `ψ′` (`phiDualV_source`, `phiDualV_range`, `phiDualV_right`,
  `psiV_source`, `psiV_leftAct`): the two actions of the place agree on the lift, and `r(e_g) placeCutV = p_c(g) placeCutV`;
* `placeCut_pass_eq`: rule (L3) on the whole space, `(1 ⊗ placeCutV^*) R_T (placeCutV ⊗ 1) = c_T`;
* `host_dualV`: **the host identity** — through `M′ ⊗_𝒩 X^♮ ⊗_𝒩 H′`, `φ′` followed by `ψ′` is the passage of the object
  through `E′` (rule (L1) for `Vᵛ`, `V` and rule (L3) at `Vᵛ V`);
* `morita_dualV`: **the Morita clause**, by rule (L1) for `V Vᵛ`, the passage of the cup of `V Vᵛ` (Lemma 15.45) and
  the right linearity of the cap of the leg of `K′`;
* `liftAtDualV`, `bundleLiftK'`: the lift at `K′`, and at every bundle (with the map `bundlePlaceW` of rule (L3)) a lift
  of its object read at the strings of `K′` (`bundleRangeK'`).

Paper: Lemma 15.43(iv), (L1), (L3); Lemma 15.45; Lemma 15.17(a); Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Reassoc
variable {A B E L X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]

theorem one_kron_one_kron_submatrix_assocDV (Q : Matrix X L ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ Q)).submatrix (Equiv.prodAssoc A B X) (Equiv.prodAssoc A B L) =
      (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ Q := by
  ext ⟨⟨a, b⟩, x⟩ ⟨⟨a', b'⟩, l⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]

theorem kron_one_kron_one_submatrix_assocDV (P : Matrix L X ℂ) :
    ((P ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc L A B).symm
        (Equiv.prodAssoc X A B).symm = P ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ) := by
  ext ⟨l, a, b⟩ ⟨x, a', b'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]

theorem host_reassocDV
    (ε : Matrix E (A × B) ℂ) (R₀ : Matrix (A × L) (L × A) ℂ) (R₁ : Matrix (B × L) (L × B) ℂ) (P : Matrix L X ℂ)
    (Q : Matrix X L ℂ) :
    (ε ⊗ₖ (1 : Matrix X X ℂ)) *
        (((1 : Matrix A A ℂ) ⊗ₖ (((1 : Matrix B B ℂ) ⊗ₖ Q) * R₁)).submatrix (Equiv.prodAssoc A B X) id) *
        (((R₀ * (P ⊗ₖ (1 : Matrix A A ℂ))) ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc A L B).symm
          (Equiv.prodAssoc X A B).symm) =
      ((1 : Matrix E E ℂ) ⊗ₖ Q) *
        ((ε ⊗ₖ (1 : Matrix L L ℂ)).submatrix id (Equiv.prodAssoc A B L).symm *
          ((1 : Matrix A A ℂ) ⊗ₖ R₁).submatrix id (Equiv.prodAssoc A L B) *
          (R₀ ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc L A B).symm) *
        (P ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) := by
  have h1 : ((1 : Matrix A A ℂ) ⊗ₖ (((1 : Matrix B B ℂ) ⊗ₖ Q) * R₁)).submatrix (Equiv.prodAssoc A B X) id =
      ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ Q) *
        ((1 : Matrix A A ℂ) ⊗ₖ R₁).submatrix (Equiv.prodAssoc A B L) id := by
    rw [← one_kron_one_kron_submatrix_assocDV, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h2 : ((R₀ * (P ⊗ₖ (1 : Matrix A A ℂ))) ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc A L B).symm
          (Equiv.prodAssoc X A B).symm =
      (R₀ ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc A L B).symm (Equiv.prodAssoc L A B).symm *
        (P ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) := by
    rw [← kron_one_kron_one_submatrix_assocDV, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  have h3 : (ε ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ Q) =
      ((1 : Matrix E E ℂ) ⊗ₖ Q) * (ε ⊗ₖ (1 : Matrix L L ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  have h4 : (ε ⊗ₖ (1 : Matrix L L ℂ)).submatrix id (Equiv.prodAssoc A B L).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ R₁).submatrix id (Equiv.prodAssoc A L B) =
      (ε ⊗ₖ (1 : Matrix L L ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ R₁).submatrix (Equiv.prodAssoc A B L)
        (Equiv.prodAssoc A L B) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    rw [← Equiv.sum_comp (Equiv.prodAssoc A B L)]
    simp only [Equiv.symm_apply_apply]
  have h5 : ((1 : Matrix A A ℂ) ⊗ₖ R₁).submatrix (Equiv.prodAssoc A B L) (Equiv.prodAssoc A L B) *
        (R₀ ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc L A B).symm =
      ((1 : Matrix A A ℂ) ⊗ₖ R₁).submatrix (Equiv.prodAssoc A B L) id *
        (R₀ ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc A L B).symm (Equiv.prodAssoc L A B).symm := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    rw [← Equiv.sum_comp (Equiv.prodAssoc A L B)]
    simp only [Equiv.symm_apply_apply]
  rw [h1, h2, h4]
  simp only [← Matrix.mul_assoc]
  rw [h3]
  rw [Matrix.mul_assoc _ (((1 : Matrix A A ℂ) ⊗ₖ R₁).submatrix _ _), ← h5]
  simp only [Matrix.mul_assoc]
end Reassoc

section ReassocMorita

variable {A B L : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L]

theorem mul_submatrix_id_rightDV {l m n o : Type} [Fintype m] (M : Matrix l m ℂ) (N : Matrix m n ℂ) (e : o → n) :
    M * N.submatrix id e = (M * N).submatrix id e := by
  ext i j; simp [Matrix.mul_apply]

theorem submatrix_id_mul_leftDV {l m n o : Type} [Fintype m] (M : Matrix l m ℂ) (N : Matrix m n ℂ) (e : o → l) :
    M.submatrix e id * N = (M * N).submatrix e id := by
  ext i j; simp [Matrix.mul_apply]

/-- **The passage of a lift through two letters lands in their product over `𝒩`**, generically: if
`(V_i ⊗ 1) R₀ = R₀ (X_i ⊗ 1)` and `(∑ U_i ⊗ X_i) R₁ = R₁`, then `(∑ U_i ⊗ V_i ⊗ 1)` fixes
`(1 ⊗ R₀)(R₁ ⊗ 1)`. -/
theorem twoLetter_balancedDV {ι : Type} [Fintype ι] (R₀ : Matrix (A × L) (L × A) ℂ) (R₁ : Matrix (B × L) (L × B) ℂ)
    (U : ι → Matrix B B ℂ) (V : ι → Matrix A A ℂ) (X : ι → Matrix L L ℂ)
    (hV : ∀ i, (V i ⊗ₖ (1 : Matrix L L ℂ)) * R₀ = R₀ * (X i ⊗ₖ (1 : Matrix A A ℂ)))
    (hR₁ : (∑ i, U i ⊗ₖ X i) * R₁ = R₁) :
    ((∑ i, U i ⊗ₖ V i) ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc B A L).symm (Equiv.prodAssoc B A L).symm *
        ((1 : Matrix B B ℂ) ⊗ₖ R₀).submatrix id (Equiv.prodAssoc B L A) *
        (R₁ ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc L B A).symm =
      ((1 : Matrix B B ℂ) ⊗ₖ R₀).submatrix id (Equiv.prodAssoc B L A) *
        (R₁ ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc L B A).symm := by
  have step : ∀ i, ((U i ⊗ₖ V i) ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc B A L).symm
        (Equiv.prodAssoc B A L).symm * ((1 : Matrix B B ℂ) ⊗ₖ R₀).submatrix id (Equiv.prodAssoc B L A) =
      ((1 : Matrix B B ℂ) ⊗ₖ R₀).submatrix id (Equiv.prodAssoc B L A) *
        ((U i ⊗ₖ X i) ⊗ₖ (1 : Matrix A A ℂ)) := by
    intro i
    rw [← kron_kron_one_assoc, mul_submatrix_id_rightDV, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV i,
      show U i = (1 : Matrix B B ℂ) * U i from (Matrix.one_mul _).symm, Matrix.mul_kronecker_mul,
      kron_one_kron_assoc, ← Matrix.submatrix_mul_equiv _ _ id (Equiv.prodAssoc B L A) _, Matrix.one_mul]
  have hsum : ((∑ i, U i ⊗ₖ V i) ⊗ₖ (1 : Matrix L L ℂ)) = ∑ i, ((U i ⊗ₖ V i) ⊗ₖ (1 : Matrix L L ℂ)) := by
    ext a b; simp [Matrix.sum_apply, Finset.sum_mul]
  have hsum' : ((∑ i, U i ⊗ₖ X i) ⊗ₖ (1 : Matrix A A ℂ)) = ∑ i, ((U i ⊗ₖ X i) ⊗ₖ (1 : Matrix A A ℂ)) := by
    ext a b; simp [Matrix.sum_apply, Finset.sum_mul]
  have hsub : ∀ (Ms : ι → Matrix ((B × A) × L) ((B × A) × L) ℂ), (∑ i, Ms i).submatrix
      (Equiv.prodAssoc B A L).symm (Equiv.prodAssoc B A L).symm =
      ∑ i, (Ms i).submatrix (Equiv.prodAssoc B A L).symm (Equiv.prodAssoc B A L).symm := by
    intro Ms; ext a b; simp [Matrix.sum_apply]
  rw [hsum, hsub, Matrix.sum_mul]
  simp only [step]
  rw [← Matrix.mul_sum, ← hsum', Matrix.mul_assoc, mul_submatrix_id_rightDV, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hR₁]

theorem mul_submatrix_symm_reindexDV {l n o m' : Type} [Fintype m'] {m : Type} [Fintype m] (e : m ≃ m')
    (M : Matrix l m' ℂ) (N : Matrix m n ℂ) (g : o → n) :
    M * N.submatrix e.symm g = M.submatrix id e * N.submatrix id g := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]

/-- `(1 ⊗ R₀ (P ⊗ 1)) ((1 ⊗ Q) R₁ ⊗ 1) = (1 ⊗ R₀)((1 ⊗ P Q) R₁ ⊗ 1)`, reassociated. -/
theorem twoLetter_cutDV {X : Type} [Fintype X] [DecidableEq X] (R₀ : Matrix (A × L) (L × A) ℂ)
    (R₁ : Matrix (B × L) (L × B) ℂ) (P : Matrix L X ℂ) (Q : Matrix X L ℂ) :
    ((1 : Matrix B B ℂ) ⊗ₖ (R₀ * (P ⊗ₖ (1 : Matrix A A ℂ)))) *
        ((((1 : Matrix B B ℂ) ⊗ₖ Q) * R₁) ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc B X A).symm
          (Equiv.prodAssoc L B A).symm =
      ((1 : Matrix B B ℂ) ⊗ₖ R₀).submatrix id (Equiv.prodAssoc B L A) *
        ((((1 : Matrix B B ℂ) ⊗ₖ (P * Q)) * R₁) ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc L B A).symm := by
  have e1 : ((1 : Matrix B B ℂ) ⊗ₖ (R₀ * (P ⊗ₖ (1 : Matrix A A ℂ)))) =
      ((1 : Matrix B B ℂ) ⊗ₖ R₀) * ((1 : Matrix B B ℂ) ⊗ₖ (P ⊗ₖ (1 : Matrix A A ℂ))) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : ((1 : Matrix B B ℂ) ⊗ₖ (P ⊗ₖ (1 : Matrix A A ℂ))) *
      ((((1 : Matrix B B ℂ) ⊗ₖ Q) * R₁) ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc B X A).symm
          (Equiv.prodAssoc L B A).symm =
      ((((1 : Matrix B B ℂ) ⊗ₖ (P * Q)) * R₁) ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc B L A).symm
          (Equiv.prodAssoc L B A).symm := by
    rw [kron_kron_one_assoc, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, Matrix.mul_assoc, e2, mul_submatrix_symm_reindexDV]

/-- `(R₁ (1 ⊗ Z) ⊗ 1) = (R₁ ⊗ 1)(1 ⊗ (Z ⊗ 1))`, reassociated. -/
theorem kron_one_mul_reassocDV (R₁ : Matrix (B × L) (L × B) ℂ) (Z : Matrix B B ℂ) :
    ((R₁ * ((1 : Matrix L L ℂ) ⊗ₖ Z)) ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc L B A).symm =
      (R₁ ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc L B A).symm *
        ((1 : Matrix L L ℂ) ⊗ₖ (Z ⊗ₖ (1 : Matrix A A ℂ))) := by
  rw [kron_kron_one_assoc, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem one_kron_kron_mul_reassocDV {G : Type} [Fintype G] [DecidableEq G]
    (K : Matrix (B × A) G ℂ) (X : Matrix A A ℂ) (V : Matrix L L ℂ) :
    ((1 : Matrix B B ℂ) ⊗ₖ (X ⊗ₖ V)) * (K ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc B A L).symm id =
      ((((1 : Matrix B B ℂ) ⊗ₖ X) * K) ⊗ₖ V).submatrix (Equiv.prodAssoc B A L).symm id := by
  ext ⟨b, a, l⟩ ⟨g, l'⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, id]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem kron_one_sub_mul_kronDV {G G' L' : Type} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
    [Fintype L'] [DecidableEq L'] (K : Matrix (B × A) G ℂ) (Xg : Matrix G G' ℂ) (V : Matrix L L' ℂ) :
    (K ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc B A L).symm id * (Xg ⊗ₖ V) =
      ((K * Xg) ⊗ₖ V).submatrix (Equiv.prodAssoc B A L).symm id := by
  rw [submatrix_id_mul_leftDV, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- `l ⊗ (K 𝟙)`, read as a map of `l`. -/
theorem vec_left_kronDV {G : Type} [Fintype G] [DecidableEq G] (K : Matrix (B × A) G ℂ) (l : L → ℂ) :
    (fun p : L × (B × A) => l p.1 * (K *ᵥ fun _ => (1 : ℂ)) p.2) =
      (((1 : Matrix L L ℂ) ⊗ₖ K) * Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0) *ᵥ l := by
  have h : ((1 : Matrix L L ℂ) ⊗ₖ K) * (Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0) =
      Matrix.of fun (p : L × (B × A)) (x : L) => if p.1 = x then (K *ᵥ fun _ => (1 : ℂ)) p.2 else 0 := by
    ext ⟨x, r⟩ y
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.mulVec, dotProduct, mul_one]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  rw [h]
  funext ⟨x, r⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  ring

/-- `(K 𝟙) ⊗ l`, read as a map of `l`. -/
theorem vec_right_kronDV {G : Type} [Fintype G] [DecidableEq G] (K : Matrix (B × A) G ℂ) (l : L → ℂ) :
    (fun p : B × (A × L) => (K *ᵥ fun _ => (1 : ℂ)) (p.1, p.2.1) * l p.2.2) =
      ((K ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc B A L).symm id *
        Matrix.of fun (p : G × L) (x : L) => if p.2 = x then (1 : ℂ) else 0) *ᵥ l := by
  funext ⟨b, a, x⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem one_kron_sumDV {ι X Y : Type} [Fintype ι] (f : ι → Matrix X Y ℂ) :
    ((1 : Matrix B B ℂ) ⊗ₖ ∑ i, f i) = ∑ i, ((1 : Matrix B B ℂ) ⊗ₖ f i) := by
  ext a b; simp [Matrix.sum_apply, Finset.mul_sum]

end ReassocMorita

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]

/-- **The lift carried past the leg `Vᵛ` after the insertion at the place** (Lemma 15.68 for `J′`):
`φ′ = R_{X,Vᵛ} (placeCutV ⊗ 1) : X ⊗ (𝒩 ⊗ Vᵛ) → (𝒩 ⊗ Vᵛ) ⊗_𝒩 X^♮`. -/
def phiDualV (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (W : Matrix Y.Λ.L (G × Xo) ℂ) :
    Matrix (Gh × Y.Λ.L) (Xo × Gh) ℂ :=
  Y.R [false] * (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ))

/-- `ψ′` read with the letters of the dual leg: the leg `H′` of `K′` is the string `[false]` of `K′`. -/
def psiDualK (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (W : Matrix Y.Λ.L (G × Xo) ℂ) :
    Matrix ((G × strType q [false]) × Xo) (Y.Λ.L × (G × strType q [false])) ℂ :=
  psiV Y W

/-- `φ′` read with the letters of the dual leg: the leg `M′` of `K′` is the string `[true]` of `K′`. -/
def phiDualK (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (W : Matrix Y.Λ.L (G × Xo) ℂ) :
    Matrix ((G × strType q [true]) × Y.Λ.L) (Xo × (G × strType q [true])) ℂ :=
  phiDualV Y W

/-- The cup of the dual leg read on `H′ ⊗ M′`: `κ = ev′^*`, the adjoint of the cap of the leg of `K′`, in the letters of
the shore (`H′ = 𝒩 ⊗ V`, `M′ = 𝒩 ⊗ Vᵛ`). -/
def capDualS (M : pair.ShoreMatrices C finite S.charts) (pc : G → ℂ) : Matrix (Gm × Gh) G ℂ :=
  (legCap (dualLegCharts M) bundleSort pc)ᴴ

/-- **The lift carried past `V` and then past `Vᵛ`**: `(1 ⊗ R_{X,Vᵛ})(R_{X,V} ⊗ 1)`. -/
def twoPassTF (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    Matrix (Gm × (Gh × Y.Λ.L)) (Y.Λ.L × (Gm × Gh)) ℂ :=
  ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.R [false]).submatrix id (Equiv.prodAssoc Gm Y.Λ.L Gh) *
    (Y.R [true] ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Y.Λ.L Gm Gh).symm

variable {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
  {W : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) bundleSort × Xo) ℂ}

section Cut

variable (hpc : IsPlace M bundleSort pc)
  (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
  (hW2 : W * Wᴴ = Y.Λ.bim.l pc)
  (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W)
  (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc)
include hpc hW1

/-- **The insertion at the place is an isometry**: `placeCutV^* placeCutV = 1`. -/
theorem placeCutV_adj_mul : (placeCutV Y W)ᴴ * placeCutV Y W = 1 := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hre : (placeCutV Y W)ᴴ * placeCutV Y W =
      (Matrix.of fun (p : G × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)ᴴ * (Wᴴ * W) *
        (Matrix.of fun (p : G × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) := by
    unfold placeCutV
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hre, hW1]
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    listLeft_bundle_apply, Matrix.one_apply, Fintype.sum_prod_type, hc₀, Pi.single_apply]
  by_cases hx : x = x'
  · subst hx; simp
  · simp [hx, Ne.symm hx]

include hW2 hW3 in
/-- The insertion lands in the cut of the lift by the place: `l(p_c) placeCutV = placeCutV`. -/
theorem l_placeCutV : Y.Λ.bim.l pc * placeCutV Y W = placeCutV Y W := by
  rw [← placeCutV_mul_adj hpc hW1 hW2 hW3, Matrix.mul_assoc, placeCutV_adj_mul hpc hW1, Matrix.mul_one]

include hW2 hW3 hlr in
/-- The two actions of the place agree on the lift, so `r(p_c) placeCutV = placeCutV`. -/
theorem r_placeCutV : Y.Λ.bim.r pc * placeCutV Y W = placeCutV Y W := by
  rw [← hlr, l_placeCutV hpc hW1 hW2 hW3]

include hW2 hW3 hlr in
/-- `placeCutV^* r(p_c) = placeCutV^*`. -/
theorem placeCutV_adj_r : (placeCutV Y W)ᴴ * Y.Λ.bim.r pc = (placeCutV Y W)ᴴ := by
  rw [← hlr, ← placeCutV_mul_adj hpc hW1 hW2 hW3, ← Matrix.mul_assoc, placeCutV_adj_mul hpc hW1, Matrix.one_mul]

include hW2 hW3 hlr in
/-- **The right action of a point of the lists on the insertion**: `r(e_g) placeCutV = p_c(g) placeCutV`. -/
theorem r_single_placeCutV (g : G) : Y.Λ.bim.r (bpt g) * placeCutV Y W = pc g • placeCutV Y W := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hr := rightAct_single_mul (shoreFamily_mixedLiteral (M := M)) Y.Λ.bim.isRightActionOf g c₀
  have e : Y.Λ.bim.r (bpt g) * placeCutV Y W = Y.Λ.bim.r (bpt g) * Y.Λ.bim.r (bpt c₀) * placeCutV Y W := by
    rw [Matrix.mul_assoc, show bpt c₀ = pc from hc₀.symm, r_placeCutV hpc hW1 hW2 hW3 hlr]
  have hg : pc g = if g = c₀ then 1 else 0 := by rw [congrFun hc₀ g, Pi.single_apply]
  rw [e, hr, hg]
  by_cases h : g = c₀
  · subst h; rw [if_pos rfl, if_pos rfl, one_smul, show bpt g = pc from hc₀.symm, r_placeCutV hpc hW1 hW2 hW3 hlr]
  · rw [if_neg h, if_neg h, zero_smul, Matrix.zero_mul]

include hW2 hW3 hlr in
/-- **The insertion is balanced at the place**: `Σ r(y_i) placeCutV ⊗ l(y'_i) = placeCutV ⊗ l(p_c)` on
`X^♮ ⊗ (𝒩 ⊗ T)`. -/
theorem balance_placeCutV (T : List Bool) :
    balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) *
        (placeCutV Y W ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      placeCutV Y W ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) bundleSort pc := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  rw [balanceWith_bundle (shoreFamily_mixedLiteral (M := M)), Matrix.sum_mul]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, r_single_placeCutV hpc hW1 hW2 hW3 hlr,
    Matrix.smul_kronecker]
  rw [Finset.sum_eq_single c₀ (fun g _ hg => by rw [congrFun hc₀ g, Pi.single_apply, if_neg hg, zero_smul]) (by simp),
    congrFun hc₀ c₀, Pi.single_apply, if_pos rfl, one_smul, show bpt c₀ = pc from hc₀.symm]

include hW2 hW3 hlr in
/-- `φ′^* φ′ = 1 ⊗ l(p_c)`: the source of `φ′` is `X ⊗ M′`, `M′ = l(p_c)(𝒩 ⊗ Vᵛ)`. -/
theorem phiDualV_source :
    (phiDualV Y W)ᴴ * phiDualV Y W = (1 : Matrix Xo Xo ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc := by
  rw [phiDualV, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Y.R [false])ᴴ,
    (Y.isPass [false]).1, balance_placeCutV hpc hW1 hW2 hW3 hlr, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, placeCutV_adj_mul hpc hW1, Matrix.one_mul]

include hW2 hW3 in
/-- `φ′ φ′^* = (l(p_c) ⊗ 1) B`: the range of `φ′` is `M′ ⊗_𝒩 X^♮`. -/
theorem phiDualV_range :
    phiDualV Y W * (phiDualV Y W)ᴴ = (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ
      (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith bundleSort
        (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false])) Y.Λ.bim.l := by
  rw [phiDualV, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_assoc, ← Matrix.mul_assoc (placeCutV Y W ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    placeCutV_mul_adj hpc hW1 hW2 hW3, ← Matrix.mul_assoc, (Y.isPass [false]).2.2.1 pc, Matrix.mul_assoc,
    (Y.isPass [false]).2.1]

omit hpc hW1 in
/-- `φ′` carries the right action of `𝒩` on `M′` to that on `X^♮`. -/
theorem phiDualV_right (η : G → ℂ) :
    phiDualV Y W * ((1 : Matrix Xo Xo ℂ) ⊗ₖ
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ Y.Λ.bim.r η) * phiDualV Y W := by
  rw [phiDualV, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    show placeCutV Y W ⊗ₖ adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η =
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η) *
        (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, (Y.isPass [false]).2.2.2.1 η, Matrix.mul_assoc]

include hW2 hW3 hlr in
/-- `ψ′^* ψ′ = B (1 ⊗ r(p_c))`: the source of `ψ′` is `X^♮ ⊗_𝒩 H′`, `H′ = r(p_c)(𝒩 ⊗ V)`. -/
theorem psiV_source :
    (psiV Y W)ᴴ * psiV Y W = balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc) := by
  rw [psiV_adj_mul hpc hW1 hW3 hW2, hlr, Matrix.mul_assoc, ← (Y.isPass [true]).2.2.2.1 pc, ← Matrix.mul_assoc,
    (Y.isPass [true]).1]

omit hpc hW1 in
/-- `ψ′` carries the left action of `𝒩` on `X^♮` to that on `H′`. -/
theorem psiV_leftAct (η : G → ℂ) :
    psiV Y W * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * psiV Y W := by
  rw [psiV, Matrix.mul_assoc, (Y.isPass [true]).2.2.1 η, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
    Matrix.one_mul]

include hW2 hW3 in
/-- **The cut at the place read on the object**: `(1 ⊗ placeCutV^*) B (1 ⊗ placeCutV) = r(p_c) ⊗ 1` on `𝒩 ⊗ T`. -/
theorem balance_adj_placeCutV (T : List Bool) :
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (placeCutV Y W)ᴴ) *
        balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ placeCutV Y W) =
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) pc ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  rw [balanceWith_bundle (shoreFamily_mixedLiteral (M := M)), Matrix.mul_sum, Matrix.sum_mul]
  have e : ∀ g : G, ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (placeCutV Y W)ᴴ) *
      (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) (bpt g) ⊗ₖ Y.Λ.bim.l (bpt g)) *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ placeCutV Y W) =
      (pc g) • (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) (bpt g) ⊗ₖ
        (1 : Matrix Xo Xo ℂ)) := by
    intro g
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      placeCutV_adj_l hpc hW1 hW3 g, Matrix.kronecker_smul]
  simp only [e]
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  rw [Finset.sum_eq_single c₀ (fun g _ hg => by rw [congrFun hc₀ g, Pi.single_apply, if_neg hg, zero_smul]) (by simp),
    congrFun hc₀ c₀, Pi.single_apply, if_pos rfl, one_smul, show bpt c₀ = pc from hc₀.symm]

include hW2 hW3 hlr in
/-- **The passage of the lift through a string, read on the object at the place, is the cut passage** (rule (L3)):
if `R_T (B (placeCutV ⊗ 1))(1 ⊗ Q_T) = B' (1 ⊗ placeCutV) c_T` with `c_T` in the range of `Q_T`, then
`(1 ⊗ placeCutV^*) R_T (placeCutV ⊗ 1) = c_T` on the whole space. -/
theorem placeCut_pass_eq (T : List Bool)
    (cT : Matrix ((G × strType q T) × Xo) (Xo × (G × strType q T)) ℂ)
    (hL3 : Y.R T * (balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) *
        (placeCutV Y W ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) =
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ placeCutV Y W) * cT)
    (hcut : (returning (shoreKindCharts M) bundleSort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cT = cT) :
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (placeCutV Y W)ᴴ) * Y.R T *
        (placeCutV Y W ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) = cT := by
  obtain ⟨-, -, hlQ, hrQ⟩ := returning_place_facts hpc T
  have hRB : Y.R T * balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) =
      Y.R T := by
    have k := fixed_of_partialIsometry (Y.R T) (by
      rw [(Y.isPass T).1]
      exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort)))
    rw [← (Y.isPass T).1, ← Matrix.mul_assoc, k]
  have hbal := balance_placeCutV hpc hW1 hW2 hW3 hlr T
  -- the left cut
  have e1 : Y.R T * (placeCutV Y W ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      Y.R T * (placeCutV Y W ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) bundleSort pc) := by
    rw [← hbal, ← Matrix.mul_assoc, hRB]
  -- the right cut
  have e2 : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (placeCutV Y W)ᴴ) * Y.R T *
        (placeCutV Y W ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) bundleSort pc) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (placeCutV Y W)ᴴ) * Y.R T *
        (placeCutV Y W ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) := by
    have hr : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (placeCutV Y W)ᴴ) *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) =
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (placeCutV Y W)ᴴ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, placeCutV_adj_r hpc hW1 hW2 hW3 hlr]
    have hsplit : placeCutV Y W ⊗ₖ returning (shoreKindCharts M) bundleSort pc T =
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) pc) *
          (placeCutV Y W ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) bundleSort pc) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← adjLeft_adjRight_comm]
      rfl
    rw [hsplit, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Y.R T) ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ _),
      (Y.isPass T).2.2.2.1 pc, ← Matrix.mul_assoc, hr]
  have e3 : Y.R T * (placeCutV Y W ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) =
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ placeCutV Y W) * cT := by
    rw [← hL3, hbal, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hlQ]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, e2, Matrix.mul_assoc, e3, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    balance_adj_placeCutV hpc hW1 hW2 hW3 T, ← hcut, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hrQ]

include hW2 hW3 hlr in
/-- **The host identity for `J′`** (Lemma 15.43(iv) at the dual leg): through `M′ ⊗_𝒩 X^♮ ⊗_𝒩 H′`, `φ′` followed
by `ψ′`, read in the host `E′ = (Vᵛ V)^c` by the concatenation, is the passage of the object through `E′`, the cut
passage `c_{Vᵛ V}` (by rule (L1) for the letters `Vᵛ`, `V` and rule (L3) at `Vᵛ V`). -/
theorem host_dualV (hL1 : rule_L1 Y)
    (cT : Matrix ((G × strType q [false, true]) × Xo) (Xo × (G × strType q [false, true])) ℂ)
    (hL3 : Y.R [false, true] * (balanceWith bundleSort Y.Λ.bim.r
          (adjLeft (Y := strType q [false, true]) (shoreFamily M) bundleSort) *
        (placeCutV Y W ⊗ₖ (1 : Matrix (G × strType q [false, true]) (G × strType q [false, true]) ℂ))) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [false, true]) =
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false, true]))
          Y.Λ.bim.l *
        ((1 : Matrix (G × strType q [false, true]) (G × strType q [false, true]) ℂ) ⊗ₖ placeCutV Y W) * cT)
    (hcut : (returning (shoreKindCharts M) bundleSort pc [false, true] ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cT = cT) :
    (strConcatTo (shoreKindCharts M) bundleSort [false] [true] [false, true] rfl ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        (((1 : Matrix Gh Gh ℂ) ⊗ₖ psiV Y W).submatrix (Equiv.prodAssoc Gh Gm Xo) id) *
        ((phiDualV Y W ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gh Y.Λ.L Gm).symm
          (Equiv.prodAssoc Xo Gh Gm).symm) =
      cT * ((1 : Matrix Xo Xo ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) bundleSort [false] [true] [false, true] rfl) := by
  have hR := liftR_concat Y hL1 [false] [true]
  rw [psiV, phiDualV, host_reassocDV]
  erw [← hR]
  have e : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) bundleSort [false] [true] [false, true] rfl) *
      (placeCutV Y W ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) =
      (placeCutV Y W ⊗ₖ (1 : Matrix (G × strType q [false, true]) (G × strType q [false, true]) ℂ)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) bundleSort [false] [true] [false, true] rfl) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  erw [e]
  simp only [← Matrix.mul_assoc]
  congr 1
  exact placeCut_pass_eq hpc hW1 hW2 hW3 hlr [false, true] cT hL3 hcut

omit hW1 in
/-- The concatenation `V Vᵛ` balances the place: `(1 ⊗ l(p_c)) ε^* = (r(p_c) ⊗ 1) ε^*`. -/
theorem concatTF_adj_balance :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) *
        (strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl)ᴴ =
      (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        (strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl)ᴴ := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have h := congrArg Matrix.conjTranspose (strConcat_balance (K := shoreKindCharts M) (sort := bundleSort) [true] [false] pc)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    (hl (strType q [false])).2, (hr (strType q [true]) _).2] at h
  exact h

omit hW1 in
/-- **The cup of the dual leg**: `κ = (r(p_c) ⊗ 1) ε_{V Vᵛ}^* cup`, the cup of `V Vᵛ` cut by the place at the
junction. -/
theorem capDualS_eq :
    capDualS M pc = (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        (1 : Matrix Gh Gh ℂ)) * (strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl)ᴴ *
        cupMap' (shoreFamily M) bundleSort := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  show ((cupMap' (shoreFamily M) (q := q) bundleSort)ᴴ *
      strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl *
      (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc))ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, (hl (strType q [false])).2, (hr (strType q [true]) _).2,
    show adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc =
      (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ _), concatTF_adj_balance hpc]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, (hr (strType q [true]) _).1]

omit hpc hW1 in
include hlr in
/-- The cut of the junction by the place moves through the two passages: `D (1 ⊗ (r(p_c) ⊗ 1)) = (1 ⊗ (l(p_c) ⊗ 1)) D`. -/
theorem twoPassTF_cut :
    twoPassTF Y * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
        (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ (1 : Matrix Gh Gh ℂ))) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ
        (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) * twoPassTF Y := by
  unfold twoPassTF
  rw [Matrix.mul_assoc, ← kron_one_mul_reassocDV, (Y.isPass [true]).2.2.2.1 pc, ← hlr,
    show ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.l pc) * Y.R [true] =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.bim.l pc * (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) * Y.R [true] by rw [Matrix.mul_one],
    ← twoLetter_cutDV, (Y.isPass [false]).2.2.1 pc]
  rw [show ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ
      (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R [false])) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ
        (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.R [false]) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc, mul_submatrix_symm_reindexDV]

omit hpc hW1 in
/-- **The two passages read through the concatenation**: `D (1 ⊗ ε^*) = (ε^* ⊗ 1) R_{X, V Vᵛ}` (rule (L1)). -/
theorem twoPassTF_concat (hL1 : rule_L1 Y) :
    twoPassTF Y * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
        (strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl)ᴴ) =
      ((strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl)ᴴ ⊗ₖ
        (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix (Equiv.prodAssoc Gm Gh Y.Λ.L).symm id * Y.R [true, false] := by
  have hR := liftR_concat Y hL1 [true] [false]
  have hbal : ((balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]))
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort)) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix
        (Equiv.prodAssoc Gm Gh Y.Λ.L).symm (Equiv.prodAssoc Gm Gh Y.Λ.L).symm * twoPassTF Y = twoPassTF Y := by
    rw [balanceWith_bundle (shoreFamily_mixedLiteral (M := M))]
    unfold twoPassTF
    rw [← Matrix.mul_assoc]
    refine twoLetter_balancedDV (Y.R [false]) (Y.R [true]) _ _ (fun g => Y.Λ.bim.l (bpt g))
      (fun g => ((Y.isPass [false]).2.2.1 (bpt g)).symm) ?_
    have hRRR : Y.R [true] * (Y.R [true])ᴴ * Y.R [true] = Y.R [true] :=
      fixed_of_partialIsometry (Y.R [true]) (by
        rw [(Y.isPass [true]).1]
        exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort)))
    rw [← balanceWith_bundle (shoreFamily_mixedLiteral (M := M)), ← (Y.isPass [true]).2.1, hRRR]
  have hss := strConcat_adjoint_mul_succ (shoreKindCharts M) bundleSort [true] [false]
  have hco := strConcatTo_coisometry (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl
  have hsplit : ((strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl)ᴴ ⊗ₖ
        (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix (Equiv.prodAssoc Gm Gh Y.Λ.L).symm id *
      (strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl ⊗ₖ
        (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id (Equiv.prodAssoc Gm Gh Y.Λ.L).symm =
      ((balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort)) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix
          (Equiv.prodAssoc Gm Gh Y.Λ.L).symm (Equiv.prodAssoc Gm Gh Y.Λ.L).symm := by
    rw [submatrix_id_mul_leftDV, mul_submatrix_id_rightDV, Matrix.submatrix_submatrix, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    erw [hss]
    rfl
  calc twoPassTF Y * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
        (strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl)ᴴ)
      = ((strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl)ᴴ ⊗ₖ
          (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix (Equiv.prodAssoc Gm Gh Y.Λ.L).symm id *
        ((strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl ⊗ₖ
          (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id (Equiv.prodAssoc Gm Gh Y.Λ.L).symm * twoPassTF Y) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
          (strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl)ᴴ) := by
        rw [← Matrix.mul_assoc _ _ (twoPassTF Y), hsplit, hbal]
    _ = ((strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl)ᴴ ⊗ₖ
          (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix (Equiv.prodAssoc Gm Gh Y.Λ.L).symm id * Y.R [true, false] := by
        unfold twoPassTF
        rw [← Matrix.mul_assoc _ (((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.R [false]).submatrix _ _)]
        erw [← hR]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        erw [hco]
        rw [Matrix.one_kronecker_one, Matrix.mul_one]
        rfl

include hW2 hW3 hlr in
/-- The composite `(1 ⊗ φ′)(ψ′ ⊗ 1)` is the two passages with the junction cut by the place. -/
theorem lhsMat_eq :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ phiDualV Y W) * (psiV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix
        (Equiv.prodAssoc Gm Xo Gh).symm (Equiv.prodAssoc Y.Λ.L Gm Gh).symm =
      twoPassTF Y * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
        (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ (1 : Matrix Gh Gh ℂ))) := by
  unfold phiDualV psiV
  rw [twoLetter_cutDV, placeCutV_mul_adj hpc hW1 hW2 hW3, hlr, ← (Y.isPass [true]).2.2.2.1 pc,
    kron_one_mul_reassocDV]
  unfold twoPassTF
  rw [Matrix.mul_assoc]

omit hW1 in
/-- `(r(p_c) ⊗ 1) κ = κ`. -/
theorem capDualS_Qh :
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      capDualS M pc = capDualS M pc := by
  obtain ⟨-, hr, -⟩ := isPlace_facts hpc
  rw [capDualS_eq hpc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    (hr (strType q [true]) _).1]

omit hW1 in
/-- `(1 ⊗ l(p_c)) κ = κ`. -/
theorem capDualS_Pm :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) *
      capDualS M pc = capDualS M pc := by
  obtain ⟨-, hr, -⟩ := isPlace_facts hpc
  rw [capDualS_eq hpc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) *
        (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one],
    Matrix.mul_assoc _ _ (strConcatTo _ _ _ _ _ _)ᴴ, concatTF_adj_balance hpc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, (hr (strType q [true]) _).1]

omit hW1 in
/-- `κ` is right linear: `(1 ⊗ r(e_g)) κ = κ R_{e_g}`. -/
theorem capDualS_right (legs : LegPlaceLaws (dualLegCharts M) bundleSort pc) (g : G) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) (bpt g)) *
      capDualS M pc = capDualS M pc * listRight (shoreFamily M) bundleSort (bpt g) := by
  have h := congrArg Matrix.conjTranspose (legCap_rightGen M (dualLegCharts M) bundleSort pc legs (bpt g))
  have hr := adjRight_bpt_herm (shoreFamily_mixedLiteral (M := M))
    ((shoreKindCharts M).strCarrier [false]) g
  have hl : (listRight (shoreFamily M) bundleSort (bpt g))ᴴ = listRight (shoreFamily M) bundleSort (bpt g) := by
    rw [listRight_bundle (shoreFamily_mixedLiteral (M := M)), Matrix.diagonal_conjTranspose]
    congr 1
    funext z
    simp only [Pi.star_apply, bpt, Pi.single_apply]
    split_ifs <;> simp
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hl] at h
  exact (congrArg (· * capDualS M pc) (congrArg ((1 : Matrix Gm Gm ℂ) ⊗ₖ ·) hr.symm)).trans h

include hW2 hW3 hlr in
/-- **The Morita clause of the lift at the dual leg**: `(1 ⊗ φ′)(ψ′ ⊗ 1)(l ⊗ κ) = (1 ⊗ φ′ φ′^*)(κ ⊗ l)`, `κ = ev′^*(𝟙)`
the cup of the leg of `K′` (by rule (L1) for `V Vᵛ`, the passage of the cup of `V Vᵛ` (Lemma 15.45) and the
right linearity of the cap). -/
theorem morita_dualV (hL1 : rule_L1 Y) (legs : LegPlaceLaws (dualLegCharts M) bundleSort pc)
    (hcup : LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily M) bundleSort)) (l : Y.Λ.L → ℂ) :
    (((1 : Matrix Gm Gm ℂ) ⊗ₖ phiDualV Y W) * (psiV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix
        (Equiv.prodAssoc Gm Xo Gh).symm (Equiv.prodAssoc Y.Λ.L Gm Gh).symm) *ᵥ
      (fun p : Y.Λ.L × (Gm × Gh) => l p.1 * (capDualS M pc *ᵥ (shoreFamily M).frameUnit bundleSort) p.2) =
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ (phiDualV Y W * (phiDualV Y W)ᴴ)) *ᵥ
      (fun p : Gm × (Gh × Y.Λ.L) => (capDualS M pc *ᵥ (shoreFamily M).frameUnit bundleSort) (p.1, p.2.1) * l p.2.2) := by
  have hu : (shoreFamily M).frameUnit bundleSort = fun _ => (1 : ℂ) := by
    rw [bundleUnit_eq]; funext z; simp [Finset.sum_apply, bpt, Pi.single_apply]
  rw [hu, vec_left_kronDV, vec_right_kronDV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  set sc := strConcatTo (shoreKindCharts M) bundleSort [true] [false] [true, false] rfl with hsc
  set Pm := adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc with hPm
  set Qh := adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc with hQh
  set dL := Matrix.of fun (p : Y.Λ.L × G) (x : Y.Λ.L) => if p.1 = x then (1 : ℂ) else 0 with hdL
  set dR := Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (1 : ℂ) else 0 with hdR
  have hKs : ((1 : Matrix Gm Gm ℂ) ⊗ₖ Pm) * sc.conjTranspose * cupMap' (shoreFamily M) bundleSort = capDualS M pc := by
    rw [concatTF_adj_balance hpc, ← capDualS_eq hpc]
  have hcup' : Y.R [true, false] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ cupMap' (shoreFamily M) bundleSort) * dL =
      (cupMap' (shoreFamily M) bundleSort ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        balanceWith bundleSort (listRight (shoreFamily M) bundleSort) Y.Λ.bim.l * dR := hcup
  -- the left side
  have hL : (((1 : Matrix Gm Gm ℂ) ⊗ₖ phiDualV Y W) * (psiV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix
        (Equiv.prodAssoc Gm Xo Gh).symm (Equiv.prodAssoc Y.Λ.L Gm Gh).symm) *
        (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ capDualS M pc) * dL) =
      (capDualS M pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix (Equiv.prodAssoc Gm Gh Y.Λ.L).symm id *
        balanceWith bundleSort (listRight (shoreFamily M) bundleSort) Y.Λ.bim.l * dR := by
    rw [lhsMat_eq hpc hW1 hW2 hW3 hlr, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ dL, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, capDualS_Qh hpc, capDualS_eq hpc,
      show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Qh ⊗ₖ (1 : Matrix Gh Gh ℂ) * sc.conjTranspose *
          cupMap' (shoreFamily M) bundleSort) =
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Qh ⊗ₖ (1 : Matrix Gh Gh ℂ))) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ sc.conjTranspose) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ cupMap' (shoreFamily M) bundleSort) by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]]
    simp only [← Matrix.mul_assoc]
    rw [twoPassTF_cut hlr, Matrix.mul_assoc _ (twoPassTF Y), twoPassTF_concat hL1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Y.R [true, false]), hcup']
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ _ (cupMap' (shoreFamily M) bundleSort ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)),
      kron_one_sub_mul_kronDV, one_kron_kron_mul_reassocDV, ← Matrix.mul_assoc, hKs, capDualS_eq hpc]
  -- the right side
  have hR : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (phiDualV Y W * (phiDualV Y W)ᴴ)) *
        ((capDualS M pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix (Equiv.prodAssoc Gm Gh Y.Λ.L).symm id * dR) =
      (capDualS M pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix (Equiv.prodAssoc Gm Gh Y.Λ.L).symm id *
        balanceWith bundleSort (listRight (shoreFamily M) bundleSort) Y.Λ.bim.l * dR := by
    rw [phiDualV_range hpc hW1 hW2 hW3, balanceWith_bundle (shoreFamily_mixedLiteral (M := M)),
      balanceWith_bundle (shoreFamily_mixedLiteral (M := M)), Matrix.mul_sum, one_kron_sumDV, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, one_kron_kron_mul_reassocDV,
      show ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Pm * adjRight (shoreFamily M) bundleSort
          ((shoreKindCharts M).strCarrier [false]) (bpt g))) * capDualS M pc =
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ Pm) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ adjRight (shoreFamily M) bundleSort
          ((shoreKindCharts M).strCarrier [false]) (bpt g)) * capDualS M pc) by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul],
      capDualS_right hpc legs g, ← Matrix.mul_assoc, capDualS_Pm hpc, ← kron_one_sub_mul_kronDV, Matrix.mul_assoc]
  rw [hL, hR]

end Cut

section Build

variable (hpc : IsPlace M bundleSort pc)
  (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
  (hW2 : W * Wᴴ = Y.Λ.bim.l pc)
  (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W)
  (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc)

/-- **The lift of the object at the dual leg** (Lemma 15.43(iv) at `K′`, Lemma 15.68 for `J′`): the lift `X^♮` of the
shore with its two actions, `φ′ = R_{X,Vᵛ}(placeCutV ⊗ 1)` and `ψ′ = (1 ⊗ placeCutV^*) R_{X,V}`. -/
def liftAtDualV
    (cXd : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ)
    (hhost : (strConcatTo (dualLegCharts M) bundleSort [true] [false] (padded []) rfl ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ psiDualK Y W).submatrix
        (Equiv.prodAssoc (G × strType q [true]) (G × strType q [false]) Xo) id) *
      ((phiDualK Y W ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
        (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
        (Equiv.prodAssoc Xo (G × strType q [true]) (G × strType q [false])).symm) =
    cXd [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ strConcatTo (dualLegCharts M) bundleSort [true] [false] (padded []) rfl))
    (hmor : ∀ l : Y.Λ.L → ℂ, (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ phiDualK Y W) *
      ((psiDualK Y W ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
        (Equiv.prodAssoc (G × strType q [false]) Xo (G × strType q [true])).symm
        (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
      (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
        l p.1 * ((legCap (dualLegCharts M) bundleSort pc)ᴴ *ᵥ (shoreFamily M).frameUnit bundleSort) p.2) =
    ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (phiDualK Y W * (phiDualK Y W)ᴴ)) *ᵥ
      (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
        ((legCap (dualLegCharts M) bundleSort pc)ᴴ *ᵥ (shoreFamily M).frameUnit bundleSort) (p.1, p.2.1) * l p.2.2)) :
    LiftAt (dualLegCharts M) bundleSort pc Xo cXd where
  L := Y.Λ.L
  bim := Y.Λ.bim
  φ := phiDualK Y W
  φ_source := phiDualV_source hpc hW1 hW2 hW3 hlr
  φ_range := phiDualV_range hpc hW1 hW2 hW3
  φ_right := phiDualV_right
  ψ := psiDualK Y W
  ψ_source := psiV_source hpc hW1 hW2 hW3 hlr
  ψ_range := psiV_mul_adj hpc hW1 hW2 hW3
  ψ_left := psiV_leftAct
  host := hhost
  morita := hmor


end Build

end Lift


/-! ### The lift of the object of a bundle at the dual leg -/

section Bundle

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (B₀ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The object of a bundle read at the dual leg** (Lemma 15.17(a)): the same string, inclusion and part of grade
zero, with the passages of the fine classes through the strings of `K′`. -/
abbrev bundleRangeK' :
    GradeZeroRangeGen M (dualLegCharts M) d bundleSort pc
      (fun T => Corner.bothSidesFPK' M xfer roots conj keep positive d bundleSort hpc (padded T)) :=
  B₀.X.toGen (dualLegCharts M) (fun T => Corner.bothSidesFPK' M xfer roots conj keep positive d bundleSort hpc (padded T))

/-- The passage of the object through the host of `K′` is its cut passage through `Vᵛ V` at the shore. -/
theorem bundleRangeK'_pass_nil :
    (bundleRangeK' M xfer roots conj keep positive d hpc B₀).pass [] =
      bundleCutPass M xfer roots conj keep positive d hpc B₀ [false, true] := rfl

include lxfer in
/-- **The lift of the object of a bundle at the dual leg** (Lemma 15.43(iv) at `K′ = dualLegCharts M`, Lemma 15.68):
the lift of the bundle at the shore, with `φ′ = R_{X,Vᵛ}(placeCutV ⊗ 1)` and `ψ′ = (1 ⊗ placeCutV^*) R_{X,V}` for the
map `W = bundlePlaceW` of rule (L3): a lift at `K′` of the object read at the strings of the dual leg. -/
noncomputable def bundleLiftK' :
    LiftAt (dualLegCharts M) bundleSort pc (bundleRangeK' M xfer roots conj keep positive d hpc B₀).Xo
      (bundleRangeK' M xfer roots conj keep positive d hpc B₀).pass :=
  have hspec := bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc B₀
  have hlr : B₀.base.Λ.bim.l pc = B₀.base.Λ.bim.r pc := (bundle_ruleL3 M xfer roots conj keep positive d lxfer hpc B₀).2.2.1
  have hL1 : rule_L1 B₀.base :=
    (Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc B₀.base B₀.base).1
  have legs : LegPlaceLaws (dualLegCharts M) bundleSort pc :=
    LegPlaceLaws.dualLeg M xfer roots conj keep positive bundleSort hpc
  have hcup : LiftPassesUnchanged B₀.base [true, false] (cupMap' (shoreFamily M) bundleSort) :=
    (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hpc B₀.base).2.2.2.1
  liftAtDualV hpc hspec.1 hspec.2.1 hspec.2.2.1 hlr (bundleRangeK' M xfer roots conj keep positive d hpc B₀).pass
    (by
      have hk := B₀.X.cutKeepsAt xfer conj keep
        ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) [false, true])
      have hU := cutComp_unitary_at B₀.X.iso
        ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) [false, true]) hk
      have hQ := (returning_place_facts hpc [false, true]).1
      have hcut : (returning (shoreKindCharts M) bundleSort pc [false, true] ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ)) *
          bundleCutPass M xfer roots conj keep positive d hpc B₀ [false, true] =
          bundleCutPass M xfer roots conj keep positive d hpc B₀ [false, true] := by
        have k := fixed_of_partialIsometry (bundleCutPass M xfer roots conj keep positive d hpc B₀ [false, true]) (by
          rw [hU.1, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ])
        rw [← hU.2]; exact k
      exact host_dualV hpc hspec.1 hspec.2.1 hspec.2.2.1 hlr hL1
        (bundleCutPass M xfer roots conj keep positive d hpc B₀ [false, true]) (hspec.2.2.2 [false, true]) hcut)
    (fun l => by
      exact morita_dualV hpc hspec.1 hspec.2.1 hspec.2.2.1 hlr hL1 legs hcup l)

include lxfer in
/-- `ψ′` of the lift at the dual leg is the lift carried past `V` and cut at the place. -/
theorem bundleLiftK'_psi :
    (bundleLiftK' M xfer roots conj keep positive d lxfer hpc B₀).ψ =
      psiDualK B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) := rfl

end Bundle

end SymPlGH.Paper.Section15Steps
