module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Evaluation.Odd.Record.CarrierImageMoves
public import SymPlGH.Paper.Section15CutsLongerListCarrier
public import SymPlGH.Paper.Section15CutsLongerListBundles
public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15Lemma1572WholeListBundleSlots
public import SymPlGH.Paper.Section15PiecesJointLabels
public import SymPlGH.Paper.Section15BundlesLabelsActNatural
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse

/-!
# Lemma 15.73 (T0a): the passage of a lift through a piece

For an object `X` of grade zero with its numbered bundle `X^♮ = 𝒩 ⊗ X̲` and a piece `Y`, the range of the projection
`G = Θ_x` on `𝒩 ⊗ Vᵛ V`, the passage of the lift of `X` through the doubled wire restricts to a unitary
`R_{X,Y} : X^♮ ⊗_𝒩 Y → Y ⊗_𝒩 X^♮`.

* `afterCarrier c X`: an operator `X` on `𝒩 ⊗ T` placed after a carrier, carried past it by the passage `c` of `𝒩`;
  `X^♮ ⊗_𝒩 Y` is the range of `afterCarrier c_X G`, and `Y ⊗_𝒩 X^♮` that of `G ⊗ 1`.
* `liftStrandPass ρ`: the passage `1 ⊗ ρ` of the lift through the doubled wire, on `𝒩 ⊗ X̲ ⊗ Vᵛ V`.
* `liftStrandPass_mul_afterCarrier_openedProj`: **the passage commutes with the projection of a piece**
  (`(15.relrule)`), for an action natural for the passage of the strand and the inverse passage of its code.
* At the family of Lemma 15.67(a): `piecePass` (`R_{X,Y}`), `piecePass_unitary`, `piecePass_ranges`,
  `piecePass_natural` (the lifted maps), `piecePass_intertwine_left`, `piecePass_intertwine_right` (the two actions of
  `𝒩`), and the same for `R_{X,Y}^*` (`piecePass_adjoint_intertwine_left`, `piecePass_adjoint_intertwine_right`).

Paper: Lemma 15.73 (T0a); Lemma 15.72(v); (15.relrule).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Fine (frobRight)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Operators placed after a carrier, and the passage of a lift -/

section Generic

variable {k : ℕ} {U V T : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype T]
  [DecidableEq T]

/-- **An operator on `𝒩 ⊗ T` placed after a carrier `U`**: carried past `U` by the passage `c` of `𝒩` through `U`,
`(c^* ⊗ 1)(1 ⊗ X)(c ⊗ 1)` on `(𝒩 ⊗ U) ⊗ T`. -/
def afterCarrier (c : Matrix (U × Fin k) (Fin k × U) ℂ) (X : Matrix (Fin k × T) (Fin k × T) ℂ) :
    Matrix ((Fin k × U) × T) ((Fin k × U) × T) ℂ :=
  (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
    ((1 : Matrix U U ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
    (c ⊗ₖ (1 : Matrix T T ℂ))

/-- **The passage of a lift through a strand**: `1 ⊗ ρ` on `𝒩 ⊗ U ⊗ V`, for the passage `ρ` of `U` through `V`. -/
def liftStrandPass (ρ : Matrix (V × U) (U × V) ℂ) : Matrix ((Fin k × V) × U) ((Fin k × U) × V) ℂ :=
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

/-- The Kronecker product is associative up to the reassociation of the indices. -/
theorem kron_assoc_submatrix {A B C A' B' C' : Type} (X : Matrix A A' ℂ) (Y : Matrix B B' ℂ) (Z : Matrix C C' ℂ) :
    (X ⊗ₖ (Y ⊗ₖ Z)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) = (X ⊗ₖ Y) ⊗ₖ Z := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [Matrix.kroneckerMap_apply, mul_assoc]

/-- `afterCarrier` is additive over finite sums. -/
theorem afterCarrier_sum {ι : Type} (c : Matrix (U × Fin k) (Fin k × U) ℂ) (s : Finset ι)
    (X : ι → Matrix (Fin k × T) (Fin k × T) ℂ) :
    afterCarrier c (∑ i ∈ s, X i) = ∑ i ∈ s, afterCarrier c (X i) := by
  unfold afterCarrier
  rw [kronecker_sum_place, submatrix_finsum, Matrix.mul_sum, Matrix.sum_mul]

/-- **An elementary tensor placed after a carrier**: `afterCarrier c (A ⊗ B) = (c^* (1 ⊗ A) c) ⊗ B`. -/
theorem afterCarrier_kron {T' : Type} [Fintype T'] [DecidableEq T'] (c : Matrix (U × Fin k) (Fin k × U) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix T' T' ℂ) :
    afterCarrier c (A ⊗ₖ B) = (cᴴ * ((1 : Matrix U U ℂ) ⊗ₖ A) * c) ⊗ₖ B := by
  unfold afterCarrier
  rw [kron_assoc_submatrix, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

/-- `afterCarrier` is multiplicative for a unitary passage. -/
theorem afterCarrier_mul (c : Matrix (U × Fin k) (Fin k × U) ℂ) (hc : c * cᴴ = 1)
    (X Y : Matrix (Fin k × T) (Fin k × T) ℂ) :
    afterCarrier c X * afterCarrier c Y = afterCarrier c (X * Y) := by
  unfold afterCarrier
  have h1 : (c ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have h2 : ((1 : Matrix U U ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc U (Fin k) T) (Equiv.prodAssoc U (Fin k) T) *
      ((1 : Matrix U U ℂ) ⊗ₖ Y).submatrix (Equiv.prodAssoc U (Fin k) T) (Equiv.prodAssoc U (Fin k) T) =
      ((1 : Matrix U U ℂ) ⊗ₖ (X * Y)).submatrix (Equiv.prodAssoc U (Fin k) T) (Equiv.prodAssoc U (Fin k) T) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  calc (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix U U ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) * (c ⊗ₖ (1 : Matrix T T ℂ)) *
        ((cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix U U ℂ) ⊗ₖ Y).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) * (c ⊗ₖ (1 : Matrix T T ℂ)))
      = (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (((1 : Matrix U U ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) * ((c ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ))) *
          ((1 : Matrix U U ℂ) ⊗ₖ Y).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
          (c ⊗ₖ (1 : Matrix T T ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one, h2]

/-- `afterCarrier` commutes with the adjoint. -/
theorem afterCarrier_conjTranspose (c : Matrix (U × Fin k) (Fin k × U) ℂ) (X : Matrix (Fin k × T) (Fin k × T) ℂ) :
    (afterCarrier c X)ᴴ = afterCarrier c Xᴴ := by
  unfold afterCarrier
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
    Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]

/-- The passage of a lift is unitary when the passage of the strand is. -/
theorem liftStrandPass_unitary (ρ : Matrix (V × U) (U × V) ℂ) (h1 : ρᴴ * ρ = 1) (h2 : ρ * ρᴴ = 1) :
    (liftStrandPass (k := k) ρ)ᴴ * liftStrandPass ρ = 1 ∧ liftStrandPass (k := k) ρ * (liftStrandPass ρ)ᴴ = 1 := by
  unfold liftStrandPass
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  refine ⟨?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h1, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h2, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]

/-- The passage of a lift after an elementary tensor. -/
theorem liftStrandPass_mul_kron {U' : Type} [Fintype U'] [DecidableEq U'] (ρ : Matrix (V × U') (U' × V) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix U' U ℂ) (C : Matrix V V ℂ) :
    liftStrandPass ρ * ((A ⊗ₖ B) ⊗ₖ C) =
      (A ⊗ₖ (ρ * (B ⊗ₖ C))).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  unfold liftStrandPass
  rw [← kron_assoc_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The passage of a lift before an elementary tensor. -/
theorem kron_mul_liftStrandPass (ρ : Matrix (V × U) (U × V) ℂ) (A : Matrix (Fin k) (Fin k) ℂ) (C : Matrix V V ℂ) :
    ((A ⊗ₖ C) ⊗ₖ (1 : Matrix U U ℂ)) * liftStrandPass ρ =
      (A ⊗ₖ ((C ⊗ₖ (1 : Matrix U U ℂ)) * ρ)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  unfold liftStrandPass
  rw [← kron_assoc_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The passage of a lift before a threefold elementary tensor. -/
theorem kron3_mul_liftStrandPass {U' : Type} [Fintype U'] [DecidableEq U'] (ρ : Matrix (V × U) (U × V) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (C : Matrix V V ℂ) (D : Matrix U' U ℂ) :
    ((A ⊗ₖ C) ⊗ₖ D) * liftStrandPass ρ =
      (A ⊗ₖ ((C ⊗ₖ D) * ρ)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  unfold liftStrandPass
  rw [← kron_assoc_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **`afterCarrier` is natural for a map of carriers**: if `c' (1 ⊗ f) = (f ⊗ 1) c` for unitary passages, then
`afterCarrier c' X ((1 ⊗ f) ⊗ 1) = ((1 ⊗ f) ⊗ 1) afterCarrier c X`. -/
theorem afterCarrier_hom {U' : Type} [Fintype U'] [DecidableEq U'] (c : Matrix (U × Fin k) (Fin k × U) ℂ)
    (c' : Matrix (U' × Fin k) (Fin k × U') ℂ) (hc : c * cᴴ = 1) (hc' : c'ᴴ * c' = 1) (f : Matrix U' U ℂ)
    (hf : c' * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * c)
    (X : Matrix (Fin k × T) (Fin k × T) ℂ) :
    afterCarrier c' X * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix T T ℂ)) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix T T ℂ)) * afterCarrier c X := by
  have hf' : c'ᴴ * (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * cᴴ := by
    calc c'ᴴ * (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = c'ᴴ * ((f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (c * cᴴ)) := by
          rw [hc, Matrix.mul_one]
      _ = c'ᴴ * (c' * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f)) * cᴴ := by
          rw [← Matrix.mul_assoc (f ⊗ₖ _), ← hf]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, hc', Matrix.one_mul]
  have hm : ((1 : Matrix U' U' ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      ((f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) =
      ((f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) *
        ((1 : Matrix U U ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [← kron_assoc_submatrix f, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.one_kronecker_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  unfold afterCarrier
  have e1 : (c' ⊗ₖ (1 : Matrix T T ℂ)) * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix T T ℂ)) =
      ((f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * (c ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, hf, Matrix.mul_kronecker_mul]
  have e2 : (c'ᴴ ⊗ₖ (1 : Matrix T T ℂ)) * ((f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix T T ℂ)) * (cᴴ ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, hf', Matrix.mul_kronecker_mul]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ ((f ⊗ₖ _) ⊗ₖ _), hm, ← Matrix.mul_assoc,
    e2]
  simp only [Matrix.mul_assoc]

/-- Entries of an operator placed after a carrier. -/
theorem afterCarrier_apply (c : Matrix (U × Fin k) (Fin k × U) ℂ) (X : Matrix (Fin k × T) (Fin k × T) ℂ)
    (i : Fin k) (u : U) (t : T) (j : Fin k) (u' : U) (t' : T) :
    afterCarrier c X ((i, u), t) ((j, u'), t') =
      ∑ u₁, ∑ h, ∑ h', star (c (u₁, h) (i, u)) * X (h, t) (h', t') * c (u₁, h') (j, u') := by
  simp only [afterCarrier, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **An operator conjugated by two successive passages**: `c_U` after `c_Vᴴ (1 ⊗ Z) c_V` is the conjugate of `1 ⊗ Z`
by the successive passage through `U ⊗ V`. -/
theorem afterCarrier_conj_successive {V' : Type} [Fintype V'] [DecidableEq V'] (cU : Matrix (U × Fin k) (Fin k × U) ℂ)
    (cV : Matrix (V' × Fin k) (Fin k × V') ℂ) (Z : Matrix (Fin k) (Fin k) ℂ) :
    afterCarrier cU (cVᴴ * ((1 : Matrix V' V' ℂ) ⊗ₖ Z) * cV) =
      ((successiveCarrierPassage cU cV)ᴴ * ((1 : Matrix (U × V') (U × V') ℂ) ⊗ₖ Z) *
        successiveCarrierPassage cU cV).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  ext ⟨⟨i, u⟩, v⟩ ⟨⟨j, u'⟩, v'⟩
  rw [afterCarrier_apply]
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
    star_sum, star_mul']
  simp only [mul_ite, ite_mul, one_mul, mul_zero, zero_mul, Finset.sum_mul, Finset.mul_sum, Prod.mk.injEq,
    ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2.1, p.2.1, p.2.2.2.2, p.1),
    fun q => (q.2.2.2.2, q.2.2.1, q.1, q.2.1, q.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- **A reader natural for a passage, summed against the blocks of the line** (`PassReaderNatural` read with the
inverse line): if `ρ (1 ⊗ act_x) = Σ_{x'} (act_{x'} ⊗ 1) ρ (P_{x x'}^* ⊗ 1)` for the blocks `P` of a unitary passage,
then `Σ_x ρ (P_{x h} ⊗ act_x) = (act_h ⊗ 1) ρ`. -/
theorem sum_pass_block_reader {H : Type} [Fintype H] [DecidableEq H] (ρ : Matrix (V × U) (U × V) ℂ)
    (P : Matrix (U × H) (H × U) ℂ) (hP : Pᴴ * P = 1) (act : H → Matrix V V ℂ)
    (hnat : PassReaderNatural ρ Pᴴ act) (h : H) :
    ∑ x, ρ * (passageBlock P x h ⊗ₖ act x) = (act h ⊗ₖ (1 : Matrix U U ℂ)) * ρ := by
  ext ⟨v, a⟩ ⟨c', v'⟩
  have hN : ∀ u x, (passageBlock ρ a u * act x) v v' =
      ∑ b, ∑ x', star (P (u, x) (x', b)) * (act x' * passageBlock ρ a b) v v' := by
    intro u x
    rw [hnat a u x]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock, Matrix.conjTranspose_apply]
  have hI : ∀ x' b, ∑ x, ∑ u, star (P (u, x) (x', b)) * P (u, x) (h, c') =
      if x' = h ∧ b = c' then 1 else 0 := by
    intro x' b
    have e := congrFun (congrFun hP (x', b)) (h, c')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply,
      Prod.mk.injEq] at e
    rw [Finset.sum_comm, e]
  calc (∑ x, ρ * (passageBlock P x h ⊗ₖ act x)) (v, a) (c', v')
      = ∑ x, ∑ u, P (u, x) (h, c') * (passageBlock ρ a u * act x) v v' := by
        simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          passageBlock]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ b, ∑ x', (∑ x, ∑ u, star (P (u, x) (x', b)) * P (u, x) (h, c')) *
          (act x' * passageBlock ρ a b) v v' := by
        simp only [hN, Finset.mul_sum, Finset.sum_mul]
        rw [sum_comm₄]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun u _ => by ring
    _ = (act h * passageBlock ρ a c') v v' := by
        simp only [hI]
        simp [ite_and]
    _ = ((act h ⊗ₖ (1 : Matrix U U ℂ)) * ρ) (v, a) (c', v') := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
          passageBlock]
        simp

/-- **A half-braid intertwines the passages of a code through two carriers in both orders** (the converse of
`probeHalfBraid_of_blocks`). -/
theorem blocks_of_probeHalfBraid {P Q X : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Fintype X] [DecidableEq X] (Cq : Matrix (Q × P) (P × Q) ℂ) (Rp : Matrix (X × P) (P × X) ℂ)
    (Sq : Matrix (X × Q) (Q × X) ℂ) (hb : ProbeHalfBraid Cq Rp Sq) (a b : P) :
    passageBlock (successiveCarrierPassage Rp Cq) a b * Sq = Sq * passageBlock (successiveCarrierPassage Cq Rp) a b := by
  ext ⟨x, v⟩ ⟨q, x'⟩
  have e := congrFun (congrFun (hb b a q v) x) x'
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fintype.sum_prod_type] at e
  simp only [Matrix.mul_apply, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  refine Eq.trans ?_ (e.trans ?_)
  · symm
    simp only [Finset.mul_sum, Finset.sum_mul, passageBlock]
    rw [Section15Steps.sum_rev3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  · symm
    simp only [Finset.mul_sum, Finset.sum_mul, passageBlock]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring

end Generic

/-! ### The passage of a lift commutes with the projection of a piece -/

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  (Uc : F.Carrier U)

/-- The right multiplication by the image of a point is its slot reader. -/
theorem frobRight_image_eq_z (s : σ) (h : (F.code s).H) (x : Cd.X s) :
    frobRight (Cd.compMul R.ι) (R.image ⟨s, h⟩ ⟨s, x⟩) = R.z s h x := by
  rw [← R.mergeRight_image_mk s h x]
  ext a b
  simp [SymPlGH.Evaluation.Frames.mergeRight, frobRight, insertRightUnit, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **The adjoint slot reader carried through a carrier** (Lemma 13.19): `c^* (1 ⊗ z_hᴴ) c = Σ_{h'} z_{h'}ᴴ ⊗ P_{h h'}`,
`P` the blocks of the passage of the code through the carrier. -/
theorem carrierPass_conj_z (s : σ) (x : Cd.X s) (h : (F.code s).H) :
    (R.carrierPass Uc)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ (R.z s h x)ᴴ) * R.carrierPass Uc =
      ∑ h', (R.z s h' x)ᴴ ⊗ₖ passageBlock (Uc.pass s) h h' := by
  set c := R.carrierPass Uc
  set Mz : (F.code s).H → Matrix (Fin k × U) (Fin k × U) ℂ := fun h => cᴴ * ((1 : Matrix U U ℂ) ⊗ₖ (R.z s h x)ᴴ) * c
  have e : ∀ h, (R.z s h x)ᴴ ⊗ₖ (1 : Matrix U U ℂ) =
      ∑ h', ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (passageBlock (Uc.pass s) h' h)ᴴ) * Mz h' := by
    intro h
    have e0 := R.frobRight_image_kron_one Uc s h ⟨s, x⟩
    simp only [frobRight_image_eq_z] at e0
    have e1 := congrArg Matrix.conjTranspose e0
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_sum] at e1
    rw [e1]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [Mz, FrobCodeFamily.Coords.FrameResolution.passBlockOn, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, c,
      Matrix.mul_assoc]
  have hu := FrobCodeFamily.Coords.FrameResolution.passageBlock_unitary Uc s
  calc Mz h = ∑ h'', ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
        (∑ h', passageBlock (Uc.pass s) h h' * (passageBlock (Uc.pass s) h'' h')ᴴ)) * Mz h'' := by
        simp only [hu]
        rw [Finset.sum_eq_single h]
        · simp only [ite_true, Matrix.one_kronecker_one, Matrix.one_mul]
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
    _ = ∑ h', ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ passageBlock (Uc.pass s) h h') *
          ((R.z s h' x)ᴴ ⊗ₖ (1 : Matrix U U ℂ)) := by
        simp only [e, Matrix.mul_sum, kronecker_sum_place, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h'' _ => Finset.sum_congr rfl fun h' _ => ?_
        conv_rhs => rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **The passage of a lift commutes with the projection of a place** (`(15.relrule)`): for a dagger action `act` of
the code `s` on `V` natural for the passage `ρ` of `U` through `V` and the inverse passage of the code through `U`,
`(1 ⊗ ρ)(c^* ⊗ 1)(1 ⊗ Θ_x)(c ⊗ 1) = (Θ_x ⊗ 1)(1 ⊗ ρ)`, `c` the passage of the frame through `U`. -/
theorem liftStrandPass_mul_afterCarrier_openedProj (s : σ) (act : Matrix V ((F.code s).H × V) ℂ)
    (ρ : Matrix (V × U) (U × V) ℂ) (hnat : PassReaderNatural ρ (Uc.pass s)ᴴ (placeSlice act)) (x : Cd.X s) :
    liftStrandPass ρ * afterCarrier (R.carrierPass Uc) (R.openedProj s act x) =
      (R.openedProj s act x ⊗ₖ (1 : Matrix U U ℂ)) * liftStrandPass ρ := by
  have hB := sum_pass_block_reader ρ (Uc.pass s) (Uc.laws s).iso (placeSlice act) hnat
  unfold FrobCodeFamily.Coords.FrameResolution.openedProj
  rw [afterCarrier_sum, sum_kronecker_place, Matrix.sum_mul, Matrix.mul_sum]
  simp only [afterCarrier_kron, carrierPass_conj_z, sum_kronecker_place, Matrix.mul_sum, liftStrandPass_mul_kron,
    kron_mul_liftStrandPass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [← submatrix_finsum, ← kronecker_sum_place, hB]

/-- **The right action through the passage is conjugation by the passage**:
`numberedRightAct z = c^* (1 ⊗ R_z) c` for the passage `c` of the frame through a carrier. -/
theorem numberedRightAct_eq_carrierConj {Y : Type} [Fintype Y] [DecidableEq Y] (Yc : F.Carrier Y) (z : Fin k → ℂ) :
    SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R Yc) z =
      (R.carrierPass Yc)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ SymPlGH.Evaluation.Odd.Record.rightMulR (frobRegAlg R) z) * R.carrierPass Yc := by
  have hP := frobRefPass_productLaw R Yc
  have hU := frobRefPass_unit R Yc
  have hL := SymPlGH.Evaluation.Odd.Record.passLeft_of_passMul (frobRegAlg R) _ hP
  have e := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU z
  rw [← e]
  rfl

/-- **The passage of a lift carries the right action across** (Lemma 13.19): for a passage `ρ` of `U` through `V`
that is a map of carriers `U ⊗ V → V ⊗ U`, the right action of `Z` on `𝒩 ⊗ V` placed after `U` goes to the right
action on `𝒩 ⊗ U` placed after `V`. -/
theorem liftStrandPass_afterCarrier_conj (Vc : F.Carrier V) (ρ : Matrix (V × U) (U × V) ℂ)
    (hρ : FrobCodeFamily.Carrier.Hom (Uc.tensor Vc) (Vc.tensor Uc) ρ) (Z : Matrix (Fin k) (Fin k) ℂ) :
    liftStrandPass ρ * afterCarrier (R.carrierPass Uc) ((R.carrierPass Vc)ᴴ * ((1 : Matrix V V ℂ) ⊗ₖ Z) *
        R.carrierPass Vc) =
      afterCarrier (R.carrierPass Vc) ((R.carrierPass Uc)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ Z) * R.carrierPass Uc) *
        liftStrandPass ρ := by
  rw [afterCarrier_conj_successive, afterCarrier_conj_successive, ← R.carrierPass_tensor, ← R.carrierPass_tensor]
  have hK := carrierPass_mul_of_hom R hρ
  have hu := R.carrierPass_unitary (Uc.tensor Vc)
  have hu' := R.carrierPass_unitary (Vc.tensor Uc)
  set K := R.carrierPass (Uc.tensor Vc)
  set K' := R.carrierPass (Vc.tensor Uc)
  have h1 : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ) * Kᴴ = K'ᴴ * (ρ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
    calc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ) * Kᴴ = K'ᴴ * (K' * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ)) * Kᴴ := by
          rw [← Matrix.mul_assoc K'ᴴ, hu'.1, Matrix.one_mul]
      _ = K'ᴴ * (ρ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
          rw [hK, Matrix.mul_assoc, Matrix.mul_assoc, hu.2, Matrix.mul_one]
  have h2 : (ρ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix (U × V) (U × V) ℂ) ⊗ₖ Z) =
      ((1 : Matrix (V × U) (V × U) ℂ) ⊗ₖ Z) * (ρ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  unfold liftStrandPass
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc K'ᴴ, h2, ← Matrix.mul_assoc, Matrix.mul_assoc,
    ← hK, ← Matrix.mul_assoc]

end Frame

/-! ### At the family of Lemma 15.67(a) -/

section Printed

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wp" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **The passage of `𝒩` through the numbered bundle** `X^♮ = 𝒩 ⊗ X̲` of an object of grade zero. -/
abbrev bundleNumPass : Matrix (B.L × Fin k) (Fin k × B.L) ℂ :=
  R.carrierPass (bundleJointCarrier lxfer (Wp) B)

/-- **The projection of `X^♮ ⊗_𝒩 Y`**, `Y` the piece of the label `x`: the projection of the piece placed after the
numbered bundle, on `(𝒩 ⊗ X̲) ⊗ Vᵛ V`. -/
def liftPieceProj (x : Cs.X pieceSort) :
    Matrix ((Fin k × B.L) × strType q [false, true]) ((Fin k × B.L) × strType q [false, true]) ℂ :=
  afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x)

/-- **The projection of `Y ⊗_𝒩 X^♮`**, on `(𝒩 ⊗ Vᵛ V) ⊗ X̲`: `G ⊗ 1`. -/
def pieceLiftProj (x : Cs.X pieceSort) :
    Matrix ((Fin k × strType q [false, true]) × B.L) ((Fin k × strType q [false, true]) × B.L) ℂ :=
  pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix B.L B.L ℂ)

/-- **The passage of the lift of `X` through the doubled wire**: `1 ⊗ R̲_{X, Vᵛ V}` on `𝒩 ⊗ X̲ ⊗ Vᵛ V`. -/
def liftDoubledPass :
    Matrix ((Fin k × strType q [false, true]) × B.L) ((Fin k × B.L) × strType q [false, true]) ℂ :=
  liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d B [false, true])

/-- **The passage `R_{X,Y} : X^♮ ⊗_𝒩 Y → Y ⊗_𝒩 X^♮` of a lift through a piece** (Lemma 15.73 (T0a)): the passage of the
lift through the doubled wire, restricted to `X^♮ ⊗_𝒩 Y`. -/
def piecePass (x : Cs.X pieceSort) :
    Matrix ((Fin k × strType q [false, true]) × B.L) ((Fin k × B.L) × strType q [false, true]) ℂ :=
  liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x

/-- **Lemma 15.68 for `J` on the doubled wire**: the action `υ_J` is natural for the passage of every bundle through
`Vᵛ V` and through the bundle of `J`. -/
theorem pieceAction_natural
    (B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    PassReaderNatural (bundlePassB M xfer roots conj keep positive d B' [false, true])
      (bundleCross M xfer roots conj keep positive d B' (pairLoopsBundle M xfer roots conj keep positive d hpc true))
      (placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc)) :=
  bundlePairAct_natural_legs M xfer roots conj keep positive d hpc lxfer B' true

/-- **The passage of the lift commutes with the projection of the piece** (`(15.relrule)`). -/
theorem liftDoubledPass_mul_liftPieceProj (x : Cs.X pieceSort) :
    liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B *
        liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x =
      pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x *
        liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B := by
  have hl : ((bundleJointCarrier lxfer (Wp) B).pass pieceSort)ᴴ =
      bundleCross M xfer roots conj keep positive d B (pairLoopsBundle M xfer roots conj keep positive d hpc true) := by
    show (bundleCross M xfer roots conj keep positive d (pairLoopsBundle M xfer roots conj keep positive d hpc true) B)ᴴ = _
    rw [Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d _ _ lxfer, Matrix.conjTranspose_conjTranspose]
  have hnat := pieceAction_natural M xfer roots conj keep positive d lxfer hpc B
  rw [← hl] at hnat
  exact liftStrandPass_mul_afterCarrier_openedProj R (bundleJointCarrier lxfer (Wp) B) pieceSort _ _ hnat x

/-- The passage of the lift through the doubled wire is unitary. -/
theorem liftDoubledPass_unitary :
    (liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B)ᴴ *
        liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B = 1 ∧
      liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B *
        (liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B)ᴴ = 1 :=
  liftStrandPass_unitary _ (bundlePassB_unitary M xfer roots conj keep positive d B [false, true]).1
    (bundlePassB_unitary M xfer roots conj keep positive d B [false, true]).2

/-- The projection of `X^♮ ⊗_𝒩 Y` is self-adjoint. -/
theorem liftPieceProj_herm (x : Cs.X pieceSort) :
    (liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x)ᴴ =
      liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x := by
  unfold liftPieceProj
  rw [afterCarrier_conjTranspose, pieceProj_herm]

/-- The projection of `X^♮ ⊗_𝒩 Y` is idempotent. -/
theorem liftPieceProj_idem (x : Cs.X pieceSort) :
    liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x *
        liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x =
      liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x := by
  unfold liftPieceProj
  rw [afterCarrier_mul _ (R.carrierPass_unitary _).2, pieceProj_idem]

/-- The projection of `Y ⊗_𝒩 X^♮` is self-adjoint. -/
theorem pieceLiftProj_herm (x : Cs.X pieceSort) :
    (pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x)ᴴ =
      pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x := by
  unfold pieceLiftProj
  rw [Matrix.conjTranspose_kronecker, pieceProj_herm, Matrix.conjTranspose_one]

/-- **The passage of a lift through a piece is unitary** (Lemma 15.73 (T0a)): `R_{X,Y}` is a partial isometry from
`X^♮ ⊗_𝒩 Y` onto `Y ⊗_𝒩 X^♮`, `R^* R` and `R R^*` the two projections. -/
theorem piecePass_unitary (x : Cs.X pieceSort) :
    (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ * piecePass M xfer roots conj keep positive d lxfer hpc R B x =
        liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x ∧
      piecePass M xfer roots conj keep positive d lxfer hpc R B x * (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ =
        pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x := by
  set Q := liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B
  set P₁ := liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x
  set P₂ := pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x
  have hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := liftDoubledPass_unitary M xfer roots conj keep positive d hpc (k := k) B
  have hc : Q * P₁ = P₂ * Q := liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x
  have hh : P₁ᴴ = P₁ := liftPieceProj_herm M xfer roots conj keep positive d lxfer hpc R B x
  have hi : P₁ * P₁ = P₁ := liftPieceProj_idem M xfer roots conj keep positive d lxfer hpc R B x
  show (Q * P₁)ᴴ * (Q * P₁) = P₁ ∧ (Q * P₁) * (Q * P₁)ᴴ = P₂
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, hh, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ.1, Matrix.one_mul, hi]
  · rw [Matrix.conjTranspose_mul, hh, Matrix.mul_assoc, ← Matrix.mul_assoc P₁, hi, ← Matrix.mul_assoc, hc,
      Matrix.mul_assoc, hQ.2, Matrix.mul_one]

/-- **The passage of a lift through a piece lands in `Y ⊗_𝒩 X^♮`** and vanishes off `X^♮ ⊗_𝒩 Y`. -/
theorem piecePass_ranges (x : Cs.X pieceSort) :
    pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x * piecePass M xfer roots conj keep positive d lxfer hpc R B x =
        piecePass M xfer roots conj keep positive d lxfer hpc R B x ∧
      piecePass M xfer roots conj keep positive d lxfer hpc R B x * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x =
        piecePass M xfer roots conj keep positive d lxfer hpc R B x := by
  have hc := liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x
  have hi := liftPieceProj_idem M xfer roots conj keep positive d lxfer hpc R B x
  unfold piecePass
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, hi]
  · rw [Matrix.mul_assoc, hi]

/-- **The left action of `z ∈ 𝒩` on `X^♮ ⊗_𝒩 Y`**, on the numbered bundle: `(L_z ⊗ 1) ⊗ 1`. -/
def liftLeftAct (z : Fin k → ℂ) :
    Matrix ((Fin k × B.L) × strType q [false, true]) ((Fin k × B.L) × strType q [false, true]) ℂ :=
  (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)

/-- The passage of the lift through the doubled wire carries the left action of `𝒩` across. -/
theorem liftDoubledPass_leftAct (z : Fin k → ℂ) :
    liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B * liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z =
      (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B := by
  unfold liftDoubledPass liftLeftAct numLeft
  rw [liftStrandPass_mul_kron, kron_mul_liftStrandPass, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.mul_one, Matrix.one_mul]

/-- **The passage of a lift through a piece commutes with the left action of `𝒩`** (Lemma 15.73 (T0a)). -/
theorem piecePass_intertwine_left (x : Cs.X pieceSort) (z : Fin k → ℂ) :
    piecePass M xfer roots conj keep positive d lxfer hpc R B x * liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z =
      (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        piecePass M xfer roots conj keep positive d lxfer hpc R B x := by
  set Q := liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B
  set P₁ := liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x
  set P₂ := pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x
  set L₁ := liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z
  set L₂ := numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)
  have hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := liftDoubledPass_unitary M xfer roots conj keep positive d hpc (k := k) B
  have hc : Q * P₁ = P₂ * Q := liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x
  have hL : Q * L₁ = L₂ * Q := liftDoubledPass_leftAct M xfer roots conj keep positive d lxfer hpc R B z
  have hL' : Qᴴ * L₂ = L₁ * Qᴴ := by
    calc Qᴴ * L₂ = Qᴴ * L₂ * (Q * Qᴴ) := by rw [hQ.2, Matrix.mul_one]
      _ = Qᴴ * (Q * L₁) * Qᴴ := by rw [hL]; simp only [Matrix.mul_assoc]
      _ = L₁ * Qᴴ := by rw [← Matrix.mul_assoc, hQ.1, Matrix.one_mul]
  have h2 : P₂ * L₂ = L₂ * P₂ := by
    simp only [P₂, L₂, pieceLiftProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      numLeft_pieceProj_comm]
  have h1 : P₁ = Qᴴ * P₂ * Q := by rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hQ.1, Matrix.one_mul]
  have hP : P₁ * L₁ = L₁ * P₁ := by
    rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, hL, ← Matrix.mul_assoc P₂, h2, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ,
      hL']
    simp only [Matrix.mul_assoc]
  show Q * P₁ * L₁ = L₂ * (Q * P₁)
  rw [Matrix.mul_assoc, hP, ← Matrix.mul_assoc, hL, Matrix.mul_assoc]

/-- **The passage of the lift through the doubled wire is natural for the lifted maps** (`(L2)`): for a map `f`
of `𝔉₀` from `X` to `X'` with its lift `f^♮`, `(1 ⊗ R̲_{X',Vᵛ V})(1 ⊗ f^♮ ⊗ 1) = (1 ⊗ 1 ⊗ f^♮)(1 ⊗ R̲_{X,Vᵛ V})`. -/
theorem liftDoubledPass_natural
    {B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f) (fl : Matrix B'.L B.L ℂ)
    (hfl : IsLiftOf B.base B'.base f fl) :
    liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B' *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ fl) *
        liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B := by
  have hR := Corner.pair_hR M xfer roots conj keep positive
  have hC := Corner.pair_hC M xfer roots conj keep positive
  have hL2 := Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc B.base B'.base
  have hn := bundlePass_natural (shoreFamily_mixedLiteral (M := M)) B.base B'.base fl hfl.1 [false, true]
    (hL2.2.2 f fl hf hfl [false, true])
  unfold liftDoubledPass
  rw [liftStrandPass_mul_kron, kron3_mul_liftStrandPass]
  exact congrArg (fun Z => (((1 : Matrix (Fin k) (Fin k) ℂ)) ⊗ₖ Z).submatrix (Equiv.prodAssoc _ _ _)
    (Equiv.prodAssoc _ _ _)) hn

/-- **The projection of `X^♮ ⊗_𝒩 Y` is natural for the lifted maps.** -/
theorem liftPieceProj_natural
    {B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f) (fl : Matrix B'.L B.L ℂ)
    (hfl : IsLiftOf B.base B'.base f fl) (x : Cs.X pieceSort) :
    liftPieceProj M xfer roots conj keep positive d lxfer hpc R B' x *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
        liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x :=
  afterCarrier_hom _ _ (R.carrierPass_unitary _).2 (R.carrierPass_unitary _).1 fl
    (carrierPass_mul_of_hom R (bundleJointCarrier_hom lxfer (Wp) hf fl hfl)) _

/-- **The passage of a lift through a piece is natural for the lifted maps** (Lemma 15.73 (T0a), by `(L2)`):
`R_{X',Y}(f^♮ ⊗ 1) = (1 ⊗ f^♮) R_{X,Y}` for every map `f` of `𝔉₀` from `X` to `X'` with its lift `f^♮`. -/
theorem piecePass_natural
    {B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f) (fl : Matrix B'.L B.L ℂ)
    (hfl : IsLiftOf B.base B'.base f fl) (x : Cs.X pieceSort) :
    piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ fl) *
        piecePass M xfer roots conj keep positive d lxfer hpc R B x := by
  unfold piecePass
  rw [Matrix.mul_assoc, liftPieceProj_natural M xfer roots conj keep positive d lxfer hpc R B hf fl hfl x,
    ← Matrix.mul_assoc, liftDoubledPass_natural M xfer roots conj keep positive d hpc B hf fl hfl, Matrix.mul_assoc]

/-- **The passage of the lift through the doubled wire is a map of carriers** `X̲ ⊗ Vᵛ V → Vᵛ V ⊗ X̲` of the joint
family (Lemma 15.57): for the coarse codes by `bundlePass_hom`, for the bundles by the Yang–Baxter relation. -/
theorem bundlePassB_jointHom :
    FrobCodeFamily.Carrier.Hom ((bundleJointCarrier lxfer (Wp) B).tensor
        (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
      ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).tensor (bundleJointCarrier lxfer (Wp) B))
      (bundlePassB M xfer roots conj keep positive d B [false, true]) := by
  intro s a c
  rcases s with b | t
  · exact bundlePass_hom M xfer roots conj keep positive d B [false, true] b a c
  · exact blocks_of_probeHalfBraid _ _ _ ((probeHalfBraid_iff_matrices _ _ _).2
      (bundle_yb M xfer roots conj keep positive d ((Wp) t).B B lxfer [false, true]).symm) a c

/-- **The labels of `J` act on the doubled wire by projections commuting with the two actions of `𝒩`**
(Lemma 15.17(a)), from Lemma 15.68 for the coarse codes and for the bundles of the family. -/
theorem pieceLabelProjections :
    SymPlGH.Paper.Section15.LabelProjections R pieceSort (pieceAction M xfer roots conj keep positive d lxfer hpc)
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc) := by
  refine partC_labelProjections M xfer roots conj keep positive d hpc lxfer Cs R (Sum.inr (Sum.inr true))
    (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc) fun t => ?_
  rcases t with s | j
  · exact bundlePairAct_natural_coarse M xfer roots conj keep positive d hpc lxfer s
  · exact pieceAction_natural M xfer roots conj keep positive d lxfer hpc ((Wp) j).B

/-- **A piece commutes with the right action of `𝒩`** (Lemma 15.17(a)). -/
theorem pieceProj_numRight_comm (x : Cs.X pieceSort) (v : Fin k → ℂ) :
    pieceProj M xfer roots conj keep positive d lxfer hpc R x * numRight M xfer roots conj keep positive d lxfer hpc R v =
      numRight M xfer roots conj keep positive d lxfer hpc R v * pieceProj M xfer roots conj keep positive d lxfer hpc R x := by
  have hLP := pieceLabelProjections M xfer roots conj keep positive d lxfer hpc R
  set Θ := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set c := R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have h5 : Θ * rightActThrough R.toSlotFrame.mul cᴴ =
      rightActThrough R.toSlotFrame.mul cᴴ * (Θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := hLP.2.2.2.2 x
  let J : Matrix ((Fin k × strType q [false, true]) × Fin k) (Fin k × strType q [false, true]) ℂ :=
    Matrix.of fun p r => if p.1 = r then v p.2 else 0
  have hJ' : (Θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J = J * Θ := by
    ext ⟨p, w⟩ r
    simp [J, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]
  have hN : numRight M xfer roots conj keep positive d lxfer hpc R v = rightActThrough R.toSlotFrame.mul cᴴ * J := by
    ext ⟨b', y'⟩ ⟨b, y⟩
    simp only [numRight, SymPlGH.Paper.numberedRightAct, rightActThrough, J, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
      Prod.mk.injEq]
    simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]; rfl
  rw [hN, ← Matrix.mul_assoc, h5, Matrix.mul_assoc, hJ', ← Matrix.mul_assoc]

/-- **The right action of `z ∈ 𝒩` on the numbered bundle** `X^♮`, through the passage of `𝒩`. -/
abbrev bundleRightAct (z : Fin k → ℂ) : Matrix (Fin k × B.L) (Fin k × B.L) ℂ :=
  SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (bundleJointCarrier lxfer (Wp) B)) z

/-- The passage of the lift through the doubled wire carries the right action of `𝒩` across. -/
theorem liftDoubledPass_rightAct (z : Fin k → ℂ) :
    liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B *
        afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)
          (numRight M xfer roots conj keep positive d lxfer hpc R z) =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R
          (bundleRightAct M xfer roots conj keep positive d lxfer hpc R B z) *
        liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B := by
  have e1 : numRight M xfer roots conj keep positive d lxfer hpc R z =
      (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ *
        ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ
          SymPlGH.Evaluation.Odd.Record.rightMulR (frobRegAlg R) z) *
        R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) :=
    numberedRightAct_eq_carrierConj R _ z
  have e2 := numberedRightAct_eq_carrierConj R (bundleJointCarrier lxfer (Wp) B) z
  rw [e1, bundleRightAct, e2]
  exact liftStrandPass_afterCarrier_conj R (bundleJointCarrier lxfer (Wp) B) _ _
    (bundlePassB_jointHom M xfer roots conj keep positive d lxfer hpc B) _

/-- **Adjoint intertwining from a partial isometry**: if `R^* R = P₁`, `R R^* = P₂`, `R P₁ = R`, `R L₁ = L₂ R` and the
`Pᵢ` commute with the `Lᵢ`, then `R^* L₂ = L₁ R^*`. -/
theorem adjoint_intertwine_of_partialIso {A B' : Type} [Fintype A] [DecidableEq A] [Fintype B'] [DecidableEq B']
    (Rm : Matrix B' A ℂ) (P₁ L₁ : Matrix A A ℂ) (P₂ L₂ : Matrix B' B' ℂ) (h1 : Rmᴴ * Rm = P₁)
    (h2 : Rm * Rmᴴ = P₂) (hR : Rm * P₁ = Rm) (hL : Rm * L₁ = L₂ * Rm) (hc1 : P₁ * L₁ = L₁ * P₁)
    (hc2 : P₂ * L₂ = L₂ * P₂) : Rmᴴ * L₂ = L₁ * Rmᴴ := by
  have hP1h : P₁ᴴ = P₁ := by rw [← h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hP1R : P₁ * Rmᴴ = Rmᴴ := by
    have := congrArg Matrix.conjTranspose hR
    rwa [Matrix.conjTranspose_mul, hP1h] at this
  have hR' : Rmᴴ * P₂ = Rmᴴ := by rw [← h2, ← Matrix.mul_assoc, h1, hP1R]
  calc Rmᴴ * L₂ = Rmᴴ * P₂ * L₂ := by rw [hR']
    _ = Rmᴴ * L₂ * P₂ := by rw [Matrix.mul_assoc, hc2, ← Matrix.mul_assoc]
    _ = Rmᴴ * (L₂ * Rm) * Rmᴴ := by rw [← h2]; simp only [Matrix.mul_assoc]
    _ = P₁ * L₁ * Rmᴴ := by rw [← hL, ← Matrix.mul_assoc, h1]
    _ = L₁ * Rmᴴ := by rw [hc1, Matrix.mul_assoc, hP1R]

/-- **The passage of a lift through a piece commutes with the right action of `𝒩`** (Lemma 15.73 (T0a)): the right
action on the piece, placed after `X^♮`, goes to the right action on `X^♮`, placed after the doubled wire. -/
theorem piecePass_intertwine_right (x : Cs.X pieceSort) (z : Fin k → ℂ) :
    piecePass M xfer roots conj keep positive d lxfer hpc R B x *
        afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)
          (numRight M xfer roots conj keep positive d lxfer hpc R z) =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R
          (bundleRightAct M xfer roots conj keep positive d lxfer hpc R B z) *
        piecePass M xfer roots conj keep positive d lxfer hpc R B x := by
  have hc := (R.carrierPass_unitary (bundleJointCarrier lxfer (Wp) B)).2
  have hP : liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x *
      afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)
        (numRight M xfer roots conj keep positive d lxfer hpc R z) =
      afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)
        (numRight M xfer roots conj keep positive d lxfer hpc R z) *
        liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x := by
    unfold liftPieceProj
    rw [afterCarrier_mul _ hc, afterCarrier_mul _ hc, pieceProj_numRight_comm M xfer roots conj keep positive d lxfer
      hpc R]
  unfold piecePass
  rw [Matrix.mul_assoc, hP, ← Matrix.mul_assoc, liftDoubledPass_rightAct, Matrix.mul_assoc]

/-- **Commutation carried by a unitary**: if `Q` is unitary, `Q P₁ = P₂ Q`, `Q A = A' Q` and `P₁ A = A P₁`, then
`P₂ A' = A' P₂`. -/
theorem comm_of_unitary_conj {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]
    (Q : Matrix B₀ A₀ ℂ) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) (P₁ A : Matrix A₀ A₀ ℂ) (P₂ A' : Matrix B₀ B₀ ℂ)
    (hP : Q * P₁ = P₂ * Q) (hA : Q * A = A' * Q) (hc : P₁ * A = A * P₁) : P₂ * A' = A' * P₂ := by
  have eP : P₂ = Q * P₁ * Qᴴ := by rw [hP, Matrix.mul_assoc, hQ.2, Matrix.mul_one]
  have eA : A' = Q * A * Qᴴ := by rw [hA, Matrix.mul_assoc, hQ.2, Matrix.mul_one]
  rw [eP, eA]
  calc Q * P₁ * Qᴴ * (Q * A * Qᴴ) = Q * (P₁ * A) * Qᴴ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Qᴴ Q, hQ.1, Matrix.one_mul]
    _ = Q * A * Qᴴ * (Q * P₁ * Qᴴ) := by
        rw [hc]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Qᴴ Q, hQ.1, Matrix.one_mul]

/-- **The adjoint of a unitary intertwiner intertwines back**: `Q X = Y Q` gives `Q^* Y = X Q^*`. -/
theorem conjTranspose_intertwine_of_unitary {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₀]
    [DecidableEq B₀] (Q : Matrix B₀ A₀ ℂ) (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) (X : Matrix A₀ A₀ ℂ) (Y : Matrix B₀ B₀ ℂ)
    (h : Q * X = Y * Q) : Qᴴ * Y = X * Qᴴ := by
  calc Qᴴ * Y = Qᴴ * Y * (Q * Qᴴ) := by rw [hQ.2, Matrix.mul_one]
    _ = Qᴴ * (Q * X) * Qᴴ := by rw [h]; simp only [Matrix.mul_assoc]
    _ = X * Qᴴ := by rw [← Matrix.mul_assoc, hQ.1, Matrix.one_mul]

/-- The projection of `Y ⊗_𝒩 X^♮` commutes with the left action of `𝒩`. -/
theorem pieceLiftProj_leftAct_comm (x : Cs.X pieceSort) (z : Fin k → ℂ) :
    pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x *
        (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x := by
  simp only [pieceLiftProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one, numLeft_pieceProj_comm]

/-- The projection of `X^♮ ⊗_𝒩 Y` commutes with the left action of `𝒩`. -/
theorem liftPieceProj_leftAct_comm (x : Cs.X pieceSort) (z : Fin k → ℂ) :
    liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x *
        liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z *
        liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x := by
  have hQ := liftDoubledPass_unitary M xfer roots conj keep positive d hpc (k := k) B
  have hQ' : (liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B)ᴴᴴ *
      (liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B)ᴴ = 1 ∧
      (liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B)ᴴ *
      (liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B)ᴴᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hQ.2, hQ.1⟩
  exact comm_of_unitary_conj _ hQ' _ _ _ _
    (conjTranspose_intertwine_of_unitary _ hQ _ _
      (liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x))
    (conjTranspose_intertwine_of_unitary _ hQ _ _
      (liftDoubledPass_leftAct M xfer roots conj keep positive d lxfer hpc R B z))
    (pieceLiftProj_leftAct_comm M xfer roots conj keep positive d lxfer hpc R B x z)

/-- The projection of `X^♮ ⊗_𝒩 Y` commutes with the right action of `𝒩`. -/
theorem liftPieceProj_rightAct_comm (x : Cs.X pieceSort) (z : Fin k → ℂ) :
    liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x *
        afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)
          (numRight M xfer roots conj keep positive d lxfer hpc R z) =
      afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)
          (numRight M xfer roots conj keep positive d lxfer hpc R z) *
        liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x := by
  have hc := (R.carrierPass_unitary (bundleJointCarrier lxfer (Wp) B)).2
  unfold liftPieceProj
  rw [afterCarrier_mul _ hc, afterCarrier_mul _ hc, pieceProj_numRight_comm M xfer roots conj keep positive d lxfer
    hpc R]

/-- The projection of `Y ⊗_𝒩 X^♮` commutes with the right action of `𝒩`. -/
theorem pieceLiftProj_rightAct_comm (x : Cs.X pieceSort) (z : Fin k → ℂ) :
    pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x *
        afterDoubled M xfer roots conj keep positive d lxfer hpc R
          (bundleRightAct M xfer roots conj keep positive d lxfer hpc R B z) =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R
          (bundleRightAct M xfer roots conj keep positive d lxfer hpc R B z) *
        pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x :=
  comm_of_unitary_conj _ (liftDoubledPass_unitary M xfer roots conj keep positive d hpc (k := k) B) _ _ _ _
    (liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x)
    (liftDoubledPass_rightAct M xfer roots conj keep positive d lxfer hpc R B z)
    (liftPieceProj_rightAct_comm M xfer roots conj keep positive d lxfer hpc R B x z)

/-- **The inverse passage `R_{X,Y}^*` commutes with the left action of `𝒩`.** -/
theorem piecePass_adjoint_intertwine_left (x : Cs.X pieceSort) (z : Fin k → ℂ) :
    (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ *
        (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z *
        (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ :=
  adjoint_intertwine_of_partialIso _ _ _ _ _
    (piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B x).1
    (piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B x).2
    (piecePass_ranges M xfer roots conj keep positive d lxfer hpc R B x).2
    (piecePass_intertwine_left M xfer roots conj keep positive d lxfer hpc R B x z)
    (liftPieceProj_leftAct_comm M xfer roots conj keep positive d lxfer hpc R B x z)
    (pieceLiftProj_leftAct_comm M xfer roots conj keep positive d lxfer hpc R B x z)

/-- **The inverse passage `R_{X,Y}^*` commutes with the right action of `𝒩`.** -/
theorem piecePass_adjoint_intertwine_right (x : Cs.X pieceSort) (z : Fin k → ℂ) :
    (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ *
        afterDoubled M xfer roots conj keep positive d lxfer hpc R
          (bundleRightAct M xfer roots conj keep positive d lxfer hpc R B z) =
      afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)
          (numRight M xfer roots conj keep positive d lxfer hpc R z) *
        (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ :=
  adjoint_intertwine_of_partialIso _ _ _ _ _
    (piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B x).1
    (piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B x).2
    (piecePass_ranges M xfer roots conj keep positive d lxfer hpc R B x).2
    (piecePass_intertwine_right M xfer roots conj keep positive d lxfer hpc R B x z)
    (liftPieceProj_rightAct_comm M xfer roots conj keep positive d lxfer hpc R B x z)
    (pieceLiftProj_rightAct_comm M xfer roots conj keep positive d lxfer hpc R B x z)

end Printed

end SymPlGH.Paper.Section15Steps
