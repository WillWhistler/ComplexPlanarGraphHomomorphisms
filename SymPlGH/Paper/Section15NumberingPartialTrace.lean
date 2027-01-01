module

public import SymPlGH.Paper.Section15PrintedFamilyPartialTrace
public import SymPlGH.Paper.Section15PiecesT3_1572

/-!
# The partial traces of the realisable maps of `𝒩 ⊗ Vᵛ V`, with the numbering adjoined

A realisable map of `𝒩 ⊗ Vᵛ V` is the restriction `(p ⊗ 1) F` of a realisable map `F` of the full lists beside the
doubled wire that commutes with `p ⊗ 1` and with the two actions of the list algebra (Lemma 13.restriction). Its
partial trace over the doubled wire is the restriction `p tr F` of the partial trace of `F`. That partial trace is
realisable, commutes with `p`, and commutes with the two actions. For the left action this is the partial trace of a
commutation. For the right action, the right action through the passage of the frame word through a carrier is of
right-multiplication type, `c^* (1 ⊗ R_z) c = ∑_t R_{e_t} ⊗ G_t`, so the right action through two carriers side by
side is `∑_t (c^* (1 ⊗ R_{e_t}) c) ⊗ G_t`. The cup of the doubled wire is natural for the passages, so it carries
the right action through the doubled word to the right multiplication.

* `rightThrough_decomp`: the right action through a passage is of right-multiplication type;
* `partialTraceNum_realisable`: **the partial trace of a realisable map of `𝒩 ⊗ Vᵛ V` is a realisable map of `𝒩`**.

Paper: Lemma 15.p.6 (the partial traces); Lemma 13.restriction; Section 15, the head of Part D; Lemma 13.19.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The right action through a passage is of right-multiplication type -/

section Decomp

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- The coefficient of `R_{e_t}` in the right action of `z` through a passage `c`: `G_t(y', y) = ∑_s z_s c̄((y, s),
(t, y'))`. -/
def rightGrade (c : Matrix (Y × H) (H × Y) ℂ) (z : H → ℂ) (t : H) : Matrix Y Y ℂ :=
  Matrix.of fun y' y => ∑ s, z s * star (c (y, s) (t, y'))

theorem successiveCablePassage_apply' (c : Matrix (Y × H) (H × Y) ℂ) (y : Y) (h₁ h₂ k₁ k₂ : H) (y' : Y) :
    successiveCablePassage c c (y, (h₁, h₂)) ((k₁, k₂), y') = ∑ y'', c (y, h₁) (k₁, y'') * c (y'', h₂) (k₂, y') := by
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]

theorem rightMulM_single_apply (m : Matrix H (H × H) ℂ) (t k k₁ : H) :
    rightMulM m (Pi.single t 1) k k₁ = m k (k₁, t) := by
  simp [rightMulM, Pi.single_apply]

theorem sum_four_reorder {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The right multiplication passes a passage multiplicative for the product as an operator of right-multiplication
type**: `(1 ⊗ R_z) c = c ∑_t R_{e_t} ⊗ G_t`. -/
theorem rightThrough_intertwine (m : Matrix H (H × H) ℂ) (c : Matrix (Y × H) (H × Y) ℂ)
    (hu₂ : c * cᴴ = 1) (hn : c * (m ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ m) * successiveCablePassage c c)
    (z : H → ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m z) * c = c * ∑ t, rightMulM m (Pi.single t 1) ⊗ₖ rightGrade c z t := by
  set N : Matrix ((H × H) × Y) (H × Y) ℂ :=
    Matrix.of fun p q => if p.1.1 = q.1 then ∑ s, z s * star (c (q.2, s) (p.1.2, p.2)) else 0 with hN
  set X : Matrix (Y × (H × H)) (H × Y) ℂ := Matrix.of fun p q => c (p.1, p.2.1) (q.1, q.2) * z p.2.2 with hX
  have hU : ∀ y'' h₂ y s, ∑ k₂, ∑ y', c (y'', h₂) (k₂, y') * star (c (y, s) (k₂, y')) =
      if y'' = y ∧ h₂ = s then 1 else 0 := by
    intro y'' h₂ y s
    have e := congrFun (congrFun hu₂ (y'', h₂)) (y, s)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at e
    simp only [Matrix.conjTranspose_apply, Prod.mk.injEq] at e
    exact e
  have e2 : successiveCablePassage c c * N = X := by
    ext ⟨y, h₁, h₂⟩ ⟨k, y₃⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_eq_single k (fun k₁ hk => Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun y' _ => by
        simp [hN, hk])]
    simp only [hN, hX, Matrix.of_apply, ite_true, successiveCablePassage_apply']
    have r : c (y, h₁) (k, y₃) * z h₂ =
        ∑ y'', ∑ s, ∑ k₂, ∑ y', c (y, h₁) (k, y'') * z s * (c (y'', h₂) (k₂, y') * star (c (y₃, s) (k₂, y'))) := by
      simp only [← Finset.mul_sum, hU, mul_ite, mul_one, mul_zero, ite_and]
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    rw [r, ← sum_four_reorder]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m z) * c = ((1 : Matrix Y Y ℂ) ⊗ₖ m) * X := by
    ext ⟨y, h'⟩ ⟨k, y₃⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_eq_single y (fun y₀ hy => Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hy]),
      Fintype.sum_eq_single y (fun y₀ hy => Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hy])]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, hX, Matrix.of_apply,
      Fintype.sum_prod_type]
    simp only [rightMulM, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e1 : ∑ t, rightMulM m (Pi.single t 1) ⊗ₖ rightGrade c z t = (m ⊗ₖ (1 : Matrix Y Y ℂ)) * N := by
    ext ⟨k, y'⟩ ⟨k₁, y₃⟩
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, rightMulM_single_apply, rightGrade, Matrix.of_apply, Matrix.one_apply,
      hN, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_eq_single k₁ (fun a ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y₀ _ => by
      simp [ha])]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_eq_single y' (fun y₀ hy => by simp [Ne.symm hy])]
    simp
  rw [e3, ← e2, e1, ← Matrix.mul_assoc, ← hn, Matrix.mul_assoc]

/-- **The right action through a passage multiplicative for the product is of right-multiplication type**:
`c^* (1 ⊗ R_z) c = ∑_t R_{e_t} ⊗ G_t`. -/
theorem rightThrough_decomp (m : Matrix H (H × H) ℂ) (c : Matrix (Y × H) (H × Y) ℂ) (hu₁ : cᴴ * c = 1)
    (hu₂ : c * cᴴ = 1) (hn : c * (m ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ m) * successiveCablePassage c c)
    (z : H → ℂ) :
    cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m z) * c =
      ∑ t, rightMulM m (Pi.single t 1) ⊗ₖ rightGrade c z t := by
  rw [Matrix.mul_assoc, rightThrough_intertwine m c hu₂ hn z, ← Matrix.mul_assoc, hu₁, Matrix.one_mul]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The passage through two carriers side by side: first through `X`, then through `Y`. -/
def tensorPass (cV : Matrix (X × H) (H × X) ℂ) (cW : Matrix (Y × H) (H × Y) ℂ) :
    Matrix ((X × Y) × H) (H × (X × Y)) ℂ :=
  ((1 : Matrix X X ℂ) ⊗ₖ cW).submatrix (Equiv.prodAssoc X Y H) id *
    (cV ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X H Y).symm (Equiv.prodAssoc H X Y).symm

theorem tensorPass_apply (cV : Matrix (X × H) (H × X) ℂ) (cW : Matrix (Y × H) (H × Y) ℂ) (x : X) (y : Y) (h k : H)
    (x₁ : X) (y₁ : Y) :
    tensorPass cV cW ((x, y), h) (k, (x₁, y₁)) = ∑ h', cW (y, h) (h', y₁) * cV (x, h') (k, x₁) := by
  unfold tensorPass
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single x (fun x' hx => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hx])]
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id_eq,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Fintype.sum_eq_single y₁ (fun y' hy => by simp [hy])]
  simp

theorem oneKron_mul_apply' {P N H' : Type} [Fintype P] [DecidableEq P] [Fintype H'] (M : Matrix H H' ℂ)
    (A : Matrix (P × H') N ℂ) (p : P) (h : H) (n : N) :
    (((1 : Matrix P P ℂ) ⊗ₖ M) * A) (p, h) n = ∑ h', M h h' * A (p, h') n := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single p (fun p' hp => Finset.sum_eq_zero fun _ _ => by
    simp [Matrix.kroneckerMap_apply, Ne.symm hp])]
  simp [Matrix.kroneckerMap_apply]

theorem sum_five_rotate {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ d, ∑ e, ∑ b, ∑ c, ∑ a, f a b c d e := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ a, ∑ b, ∑ d, ∑ c, ∑ e, f a b c d e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, ∑ e, f a b c d e := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, ∑ e, f a b c d e := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ e, ∑ c, f a b c d e :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ e, ∑ b, ∑ c, f a b c d e :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, f a b c d e := Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ d, ∑ e, ∑ b, ∑ a, ∑ c, f a b c d e :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ d, ∑ e, ∑ b, ∑ c, ∑ a, f a b c d e :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_comm

/-- **The right multiplication passes two passages side by side**: when it passes the second as
`∑_t R_{e_t} ⊗ G_t` and `R_{e_t}` passes the first as `K_t`, it passes the two as `∑_t K_t ⊗ G_t`. -/
theorem tensorPass_intertwine (m : Matrix H (H × H) ℂ) (cV : Matrix (X × H) (H × X) ℂ) (cW : Matrix (Y × H) (H × Y) ℂ)
    (z : H → ℂ) (K : H → Matrix (H × X) (H × X) ℂ) (G : H → Matrix Y Y ℂ)
    (hV : ∀ t, ((1 : Matrix X X ℂ) ⊗ₖ rightMulM m (Pi.single t 1)) * cV = cV * K t)
    (hW : ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m z) * cW = cW * ∑ t, rightMulM m (Pi.single t 1) ⊗ₖ G t) :
    ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ rightMulM m z) * tensorPass cV cW =
      tensorPass cV cW * ∑ t, (K t ⊗ₖ G t).submatrix (Equiv.prodAssoc H X Y).symm (Equiv.prodAssoc H X Y).symm := by
  have hW' : ∀ y h₀ a' y₁, ∑ h, rightMulM m z h₀ h * cW (y, h) (a', y₁) =
      ∑ a, ∑ y₂, cW (y, h₀) (a, y₂) * ∑ t, m a (a', t) * G t y₂ y₁ := by
    intro y h₀ a' y₁
    have e := congrFun (congrFun hW (y, h₀)) (a', y₁)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_eq_single y (fun y' hy => Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.kroneckerMap_apply, Ne.symm hy])] at e
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, Matrix.sum_apply,
      rightMulM_single_apply] at e
    exact e
  have hV' : ∀ t x a k x₁, ∑ h', m a (h', t) * cV (x, h') (k, x₁) =
      ∑ b, ∑ x₂, cV (x, a) (b, x₂) * K t (b, x₂) (k, x₁) := by
    intro t x a k x₁
    have e := congrFun (congrFun (hV t) (x, a)) (k, x₁)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_eq_single x (fun x' hx => Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.kroneckerMap_apply, Ne.symm hx])] at e
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, rightMulM_single_apply] at e
    exact e
  ext ⟨⟨x, y⟩, h₀⟩ ⟨k, x₁, y₁⟩
  rw [oneKron_mul_apply', Matrix.mul_apply]
  simp only [tensorPass_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply]
  calc ∑ h, rightMulM m z h₀ h * ∑ h', cW (y, h) (h', y₁) * cV (x, h') (k, x₁)
      = ∑ h', (∑ h, rightMulM m z h₀ h * cW (y, h) (h', y₁)) * cV (x, h') (k, x₁) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, ∑ y₂, ∑ t, cW (y, h₀) (a, y₂) * G t y₂ y₁ * ∑ h', m a (h', t) * cV (x, h') (k, x₁) := by
        simp only [hW', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [hV', Finset.mul_sum, Finset.sum_mul]
        rw [sum_five_rotate]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A map commuting with the right actions through the first passage, beside the second wire, commutes with the
right action through the two side by side**. -/
theorem kronOne_comm_tensorRight (K : H → Matrix (H × X) (H × X) ℂ) (G : H → Matrix Y Y ℂ)
    {F' : Matrix (H × X) (H × X) ℂ} (hF : ∀ t, K t * F' = F' * K t) :
    (∑ t, (K t ⊗ₖ G t).submatrix (Equiv.prodAssoc H X Y).symm (Equiv.prodAssoc H X Y).symm) *
        (F' ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc H X Y).symm (Equiv.prodAssoc H X Y).symm =
      (F' ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc H X Y).symm (Equiv.prodAssoc H X Y).symm *
        ∑ t, (K t ⊗ₖ G t).submatrix (Equiv.prodAssoc H X Y).symm (Equiv.prodAssoc H X Y).symm := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hF, Matrix.mul_one, Matrix.one_mul]

/-! ### The left action through a passage is of left-multiplication type -/

/-- The coefficient of `L_{e_t}` in the left action of `x` through a passage `c`: `G_t(y, y'') = ∑_k c((y, t),
(k, y'')) x_k`. -/
def leftGrade (c : Matrix (Y × H) (H × Y) ℂ) (x : H → ℂ) (t : H) : Matrix Y Y ℂ :=
  Matrix.of fun y y'' => ∑ k, c (y, t) (k, y'') * x k

theorem leftMulM_single_apply (m : Matrix H (H × H) ℂ) (t k k₁ : H) :
    leftMulM m (Pi.single t 1) k k₁ = m k (t, k₁) := by
  simp [leftMulM, Pi.single_apply]

theorem sum_four_rotate {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem sum_four_reverse {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The left multiplication passes a passage multiplicative for the product as an operator of left-multiplication
type**: `c (L_x ⊗ 1) = (∑_t G_t ⊗ L_{e_t}) c`. -/
theorem leftThrough_intertwine (m : Matrix H (H × H) ℂ) (c : Matrix (Y × H) (H × Y) ℂ)
    (hn : c * (m ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ m) * successiveCablePassage c c)
    (x : H → ℂ) :
    c * (leftMulM m x ⊗ₖ (1 : Matrix Y Y ℂ)) = (∑ t, leftGrade c x t ⊗ₖ leftMulM m (Pi.single t 1)) * c := by
  have hn' : ∀ y h₀ a k₂ y', ∑ k, c (y, h₀) (k, y') * m k (a, k₂) =
      ∑ h₁, ∑ h₂, m h₀ (h₁, h₂) * ∑ y'', c (y, h₁) (a, y'') * c (y'', h₂) (k₂, y') := by
    intro y h₀ a k₂ y'
    have e := congrFun (congrFun hn (y, h₀)) ((a, k₂), y')
    rw [Matrix.mul_apply, oneKron_mul_apply'] at e
    rw [Fintype.sum_prod_type] at e
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Fintype.sum_prod_type, successiveCablePassage_apply'] at e
    exact e
  ext ⟨y, h₀⟩ ⟨k₂, y'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.sum_apply, leftMulM_single_apply, leftGrade, Matrix.of_apply]
  calc ∑ k, c (y, h₀) (k, y') * leftMulM m x k k₂
      = ∑ a, x a * ∑ k, c (y, h₀) (k, y') * m k (a, k₂) := by
        simp only [leftMulM, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, ∑ h₁, ∑ h₂, ∑ y'', x a * (m h₀ (h₁, h₂) * (c (y, h₁) (a, y'') * c (y'', h₂) (k₂, y'))) := by
        simp only [hn', Finset.mul_sum]
    _ = _ := by
        rw [sum_four_reverse]
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

/-- **The left multiplication passes two passages side by side.** -/
theorem tensorPass_left_intertwine (m : Matrix H (H × H) ℂ) (cV : Matrix (X × H) (H × X) ℂ)
    (cW : Matrix (Y × H) (H × Y) ℂ) (x : H → ℂ) (G : H → Matrix X X ℂ) (Λ : H → Matrix (Y × H) (Y × H) ℂ)
    (hV : cV * (leftMulM m x ⊗ₖ (1 : Matrix X X ℂ)) = (∑ t, G t ⊗ₖ leftMulM m (Pi.single t 1)) * cV)
    (hW : ∀ t, cW * (leftMulM m (Pi.single t 1) ⊗ₖ (1 : Matrix Y Y ℂ)) = Λ t * cW) :
    tensorPass cV cW * (leftMulM m x ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      (∑ t, (G t ⊗ₖ Λ t).submatrix (Equiv.prodAssoc X Y H) (Equiv.prodAssoc X Y H)) * tensorPass cV cW := by
  have hV' : ∀ x₀ h' k x₁, ∑ h'', cV (x₀, h') (h'', x₁) * leftMulM m x h'' k =
      ∑ x₂, ∑ a, ∑ t, G t x₀ x₂ * m h' (t, a) * cV (x₂, a) (k, x₁) := by
    intro x₀ h' k x₁
    have e := congrFun (congrFun hV (x₀, h')) (k, x₁)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.sum_apply, leftMulM_single_apply, Finset.sum_mul] at e
    exact e
  have hW' : ∀ t y₀ h₀ a y₁, ∑ h', cW (y₀, h₀) (h', y₁) * m h' (t, a) =
      ∑ y₂, ∑ b, Λ t (y₀, h₀) (y₂, b) * cW (y₂, b) (a, y₁) := by
    intro t y₀ h₀ a y₁
    have e := congrFun (congrFun (hW t) (y₀, h₀)) (a, y₁)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, leftMulM_single_apply] at e
    exact e
  ext ⟨⟨x₀, y₀⟩, h₀⟩ ⟨k, x₁, y₁⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [tensorPass_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc ∑ h'', (∑ h', cW (y₀, h₀) (h', y₁) * cV (x₀, h') (h'', x₁)) * leftMulM m x h'' k
      = ∑ h', cW (y₀, h₀) (h', y₁) * ∑ h'', cV (x₀, h') (h'', x₁) * leftMulM m x h'' k := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ h', ∑ x₂, ∑ a, ∑ t, G t x₀ x₂ * (cW (y₀, h₀) (h', y₁) * m h' (t, a)) * cV (x₂, a) (k, x₁) := by
        simp only [hV', Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x₂, ∑ a, ∑ t, G t x₀ x₂ * (∑ h', cW (y₀, h₀) (h', y₁) * m h' (t, a)) * cV (x₂, a) (k, x₁) := by
        rw [sum_four_rotate]
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ x₂, ∑ a, ∑ t, ∑ y₂, ∑ b, G t x₀ x₂ * Λ t (y₀, h₀) (y₂, b) * (cW (y₂, b) (a, y₁) * cV (x₂, a) (k, x₁)) := by
        simp only [hW', Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [sum_four_reorder]
        simp only [Finset.mul_sum, Finset.sum_mul]

end Decomp

/-! ### At the frame word -/

section Frame

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} (Cd : F.Coords)
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The right action of the list algebra through the passage of the frame word through a carrier. -/
abbrev frameRight {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z) (z : Cd.frameCode.H → ℂ) :
    Matrix (Cd.frameCode.H × Z) (Cd.frameCode.H × Z) ℂ :=
  (Cd.framePass V)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM Cd.fullMul z) * Cd.framePass V

theorem framePass_tensor (V : F.Carrier X) (W : F.Carrier Y) :
    Cd.framePass (V.tensor W) = tensorPass (Cd.framePass V) (Cd.framePass W) :=
  FrobCodeFamily.cable_tensor_placements V W Cd.frameWord

theorem frameRight_intertwine {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z) (z : Cd.frameCode.H → ℂ) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ rightMulM Cd.fullMul z) * Cd.framePass V =
      Cd.framePass V * frameRight Cd V z := by
  have hu : Cd.framePass V * (Cd.framePass V)ᴴ = 1 := (V.cable_unitary Cd.frameWord).2
  unfold frameRight
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- **The right action through two carriers side by side** is `∑_t K_t ⊗ G_t`, with `K_t` the right action of the
basis point `e_t` through the first. -/
theorem frameRight_tensor (V : F.Carrier X) (W : F.Carrier Y) (z : Cd.frameCode.H → ℂ) :
    frameRight Cd (V.tensor W) z = ∑ t, (frameRight Cd V (Pi.single t 1) ⊗ₖ
      rightGrade (Cd.framePass W) z t).submatrix (Equiv.prodAssoc _ X Y).symm (Equiv.prodAssoc _ X Y).symm := by
  have huW : Cd.framePass W * (Cd.framePass W)ᴴ = 1 := (W.cable_unitary Cd.frameWord).2
  have huT : (Cd.framePass (V.tensor W))ᴴ * Cd.framePass (V.tensor W) = 1 :=
    ((V.tensor W).cable_unitary Cd.frameWord).1
  have hW := rightThrough_intertwine (H := Cd.frameCode.H) Cd.fullMul (Cd.framePass W) huW
    (Cd.framePass_fullMul W) z
  have h := tensorPass_intertwine (H := Cd.frameCode.H) Cd.fullMul (Cd.framePass V) (Cd.framePass W) z
    (fun t => frameRight Cd V (Pi.single t 1)) _ (fun t => frameRight_intertwine Cd V (Pi.single t 1)) hW
  rw [← framePass_tensor] at h
  unfold frameRight
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, huT, Matrix.one_mul]

/-- **A map commuting with the right actions through a carrier, beside a second carrier, commutes with the right
actions through the two side by side.** -/
theorem kronOne_comm_frameRight_tensor (V : F.Carrier X) (W : F.Carrier Y)
    {F' : Matrix (Cd.frameCode.H × X) (Cd.frameCode.H × X) ℂ}
    (hF : ∀ z, frameRight Cd V z * F' = F' * frameRight Cd V z) (z : Cd.frameCode.H → ℂ) :
    frameRight Cd (V.tensor W) z *
        (F' ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc _ X Y).symm (Equiv.prodAssoc _ X Y).symm =
      (F' ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc _ X Y).symm (Equiv.prodAssoc _ X Y).symm *
        frameRight Cd (V.tensor W) z := by
  rw [frameRight_tensor]
  exact kronOne_comm_tensorRight _ _ fun t => hF _

/-- **A carrier on the empty wire with literal blocks has the coordinate exchange as its cable.** -/
theorem literal_cable (V : F.Carrier Unit)
    (hV : ∀ s a b, passageBlock (V.pass s) a b = if a = b then 1 else 0) :
    ∀ w : List τ, V.cable w = coordinateCodeExchange (D := F.word w) (X := Unit)
  | [] => by
    refine passage_ext_blocks fun a b => ?_
    rw [FrobCodeFamily.Carrier.cable_nil, passageBlock_unitCarrierPassage, coordinateCodeExchange_block]
  | s :: w => by
    have hs : V.pass s = coordinateCodeExchange (D := (F.code s).H) (X := Unit) :=
      passage_ext_blocks fun a b => by rw [hV, coordinateCodeExchange_block]
    rw [FrobCodeFamily.Carrier.cable_cons, literal_cable V hV w, hs]
    refine passage_ext_blocks fun a b => ?_
    rw [passageBlock_successiveCablePassage_literal, coordinateCodeExchange_block]

/-- **The right action through a literal carrier on the empty wire** is the right multiplication. -/
theorem frameRight_literal (V : F.Carrier Unit)
    (hV : ∀ s a b, passageBlock (V.pass s) a b = if a = b then 1 else 0) (z : Cd.frameCode.H → ℂ) :
    frameRight Cd V z = rightMulM Cd.fullMul z ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  have e : Cd.framePass V = coordinateCodeExchange (D := Cd.frameCode.H) (X := Unit) := literal_cable V hV Cd.frameWord
  unfold frameRight
  rw [e]
  ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  simp [coordinateCodeExchange, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- **A map of carriers carries the right actions through them.** -/
theorem frameRight_hom {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    {V : F.Carrier Z} {V' : F.Carrier Z'} {Mx : Matrix Z' Z ℂ} (h : FrobCodeFamily.Carrier.Hom V V' Mx)
    (z : Cd.frameCode.H → ℂ) :
    frameRight Cd V' z * ((1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ) ⊗ₖ Mx) =
      ((1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ) ⊗ₖ Mx) * frameRight Cd V z :=
  FrobCodeFamily.cableAct_comm_of_cable Cd.frameWord (h.cable Cd.frameWord) z

theorem frameRight_conjTranspose {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z) (z : Cd.frameCode.H → ℂ) :
    (frameRight Cd V (frameRightStar Cd z))ᴴ = frameRight Cd V z := by
  unfold frameRight
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← rightMulM_conjTranspose_frame,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The partial trace commutes with the maps commuting with the two sides of a cup**: if `Q` commutes with
`F ⊗ 1` and carries the cup of the doubled wire to `R ⊗ 1` on both sides, then `R` commutes with `tr F`. -/
theorem ptrR_comm_of_cup {q : ℕ} {Hh : Type} [Fintype Hh] [DecidableEq Hh]
    (F' : Matrix (Hh × strType q [false, true]) (Hh × strType q [false, true]) ℂ) (Rz : Matrix Hh Hh ℂ)
    (Q : Matrix (Hh × (strType q [false, true] × strType q [false, true]))
      (Hh × (strType q [false, true] × strType q [false, true])) ℂ)
    (hQF : Q * (F' ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      (F' ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm * Q)
    (hQr : Q * ((1 : Matrix Hh Hh ℂ) ⊗ₖ cupDW (q := q)) = ((1 : Matrix Hh Hh ℂ) ⊗ₖ cupDW (q := q)) *
      (Rz ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)))
    (hQl : ((1 : Matrix Hh Hh ℂ) ⊗ₖ cupDW (q := q))ᴴ * Q =
      (Rz ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) * ((1 : Matrix Hh Hh ℂ) ⊗ₖ cupDW (q := q))ᴴ) :
    Rz * Codes.ptrR F' = Codes.ptrR F' * Rz := by
  set J := ((1 : Matrix Hh Hh ℂ) ⊗ₖ cupDW (q := q)) with hJ
  set Fb := (F' ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)).submatrix
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hFb
  have htr : Jᴴ * Fb * J = Codes.ptrR F' ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ) := by
    ext ⟨h, ⟨⟩⟩ ⟨h', ⟨⟩⟩
    simp only [hJ, hFb, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply, Fintype.sum_prod_type, cupDW,
      Matrix.of_apply, Codes.ptrR]
    simp only [apply_ite star, star_one, star_zero, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, ite_and]
    rw [Fintype.sum_eq_single h' (fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [hx])]
    simp only [ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Equiv.sum_comp dwSwap (fun y => F' (h, y) (h', y))
  have key : (Rz ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) * (Jᴴ * Fb * J) =
      (Jᴴ * Fb * J) * (Rz ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hQl, Matrix.mul_assoc Jᴴ Q Fb, hQF, Matrix.mul_assoc,
      Matrix.mul_assoc, hQr]
    simp only [Matrix.mul_assoc]
  rw [htr, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at key
  ext a b
  have e := congrFun (congrFun key (a, ())) (b, ())
  simpa [Matrix.kroneckerMap_apply] using e

/-- The left action of the list algebra on the lists beside a carrier, through the passage of the frame word. -/
abbrev frameLeft {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z) (x : Cd.frameCode.H → ℂ) :
    Matrix (Z × Cd.frameCode.H) (Z × Cd.frameCode.H) ℂ :=
  Cd.framePass V * (leftMulM Cd.fullMul x ⊗ₖ (1 : Matrix Z Z ℂ)) * (Cd.framePass V)ᴴ

theorem frameLeft_intertwine {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z) (x : Cd.frameCode.H → ℂ) :
    Cd.framePass V * (leftMulM Cd.fullMul x ⊗ₖ (1 : Matrix Z Z ℂ)) = frameLeft Cd V x * Cd.framePass V := by
  have hu : (Cd.framePass V)ᴴ * Cd.framePass V = 1 := (V.cable_unitary Cd.frameWord).1
  unfold frameLeft
  rw [Matrix.mul_assoc _ (Cd.framePass V)ᴴ, hu, Matrix.mul_one]

/-- **The left action through two carriers side by side** is `∑_t G_t ⊗ Λ_t`, with `Λ_t` the left action of the
basis point `e_t` through the second. -/
theorem frameLeft_tensor (V : F.Carrier X) (W : F.Carrier Y) (x : Cd.frameCode.H → ℂ) :
    frameLeft Cd (V.tensor W) x = ∑ t, (leftGrade (Cd.framePass V) x t ⊗ₖ
      frameLeft Cd W (Pi.single t 1)).submatrix (Equiv.prodAssoc X Y _) (Equiv.prodAssoc X Y _) := by
  have huT : Cd.framePass (V.tensor W) * (Cd.framePass (V.tensor W))ᴴ = 1 :=
    ((V.tensor W).cable_unitary Cd.frameWord).2
  have hV := leftThrough_intertwine (H := Cd.frameCode.H) Cd.fullMul (Cd.framePass V) (Cd.framePass_fullMul V) x
  have h := tensorPass_left_intertwine (H := Cd.frameCode.H) Cd.fullMul (Cd.framePass V) (Cd.framePass W) x _
    (fun t => frameLeft Cd W (Pi.single t 1)) hV (fun t => frameLeft_intertwine Cd W (Pi.single t 1))
  rw [← framePass_tensor] at h
  unfold frameLeft
  rw [h, Matrix.mul_assoc, huT, Matrix.mul_one]

/-- **A map commuting with the left actions through a carrier, beside a first carrier, commutes with the left
actions through the two side by side.** -/
theorem oneKron_comm_frameLeft_tensor (V : F.Carrier X) (W : F.Carrier Y)
    {F' : Matrix (Y × Cd.frameCode.H) (Y × Cd.frameCode.H) ℂ}
    (hF : ∀ x, frameLeft Cd W x * F' = F' * frameLeft Cd W x) (x : Cd.frameCode.H → ℂ) :
    frameLeft Cd (V.tensor W) x *
        ((1 : Matrix X X ℂ) ⊗ₖ F').submatrix (Equiv.prodAssoc X Y _) (Equiv.prodAssoc X Y _) =
      ((1 : Matrix X X ℂ) ⊗ₖ F').submatrix (Equiv.prodAssoc X Y _) (Equiv.prodAssoc X Y _) *
        frameLeft Cd (V.tensor W) x := by
  rw [frameLeft_tensor, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hF, Matrix.mul_one, Matrix.one_mul]

/-- **The left action through a literal carrier on the empty wire** is the left multiplication. -/
theorem frameLeft_literal (V : F.Carrier Unit)
    (hV : ∀ s a b, passageBlock (V.pass s) a b = if a = b then 1 else 0) (x : Cd.frameCode.H → ℂ) :
    frameLeft Cd V x = (1 : Matrix Unit Unit ℂ) ⊗ₖ leftMulM Cd.fullMul x := by
  have e : Cd.framePass V = coordinateCodeExchange (D := Cd.frameCode.H) (X := Unit) := literal_cable V hV Cd.frameWord
  unfold frameLeft
  rw [e]
  ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
  simp [coordinateCodeExchange, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- **A map of carriers carries the left actions through them.** -/
theorem frameLeft_hom {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    {V : F.Carrier Z} {V' : F.Carrier Z'} {Mx : Matrix Z' Z ℂ} (h : FrobCodeFamily.Carrier.Hom V V' Mx)
    (x : Cd.frameCode.H → ℂ) :
    frameLeft Cd V' x * (Mx ⊗ₖ (1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ)) =
      (Mx ⊗ₖ (1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ)) * frameLeft Cd V x := by
  have hc : Cd.framePass V' * ((1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ) ⊗ₖ Mx) =
      (Mx ⊗ₖ (1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ)) * Cd.framePass V := h.cable Cd.frameWord
  have hu : Cd.framePass V * (Cd.framePass V)ᴴ = 1 := (V.cable_unitary Cd.frameWord).2
  have hu' : (Cd.framePass V')ᴴ * Cd.framePass V' = 1 := (V'.cable_unitary Cd.frameWord).1
  have hadj : (Cd.framePass V')ᴴ * (Mx ⊗ₖ (1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ)) =
      ((1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ) ⊗ₖ Mx) * (Cd.framePass V)ᴴ := by
    calc (Cd.framePass V')ᴴ * (Mx ⊗ₖ (1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ))
        = (Cd.framePass V')ᴴ * ((Mx ⊗ₖ (1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ)) * Cd.framePass V) *
            (Cd.framePass V)ᴴ := by simp only [Matrix.mul_assoc, hu, Matrix.mul_one]
      _ = _ := by rw [← hc, ← Matrix.mul_assoc, hu', Matrix.one_mul]
  have hk : (leftMulM Cd.fullMul x ⊗ₖ (1 : Matrix Z' Z' ℂ)) * ((1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ) ⊗ₖ Mx) =
      ((1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ) ⊗ₖ Mx) * (leftMulM Cd.fullMul x ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  unfold frameLeft
  rw [Matrix.mul_assoc, hadj, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ ((1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ) ⊗ₖ Mx),
    hk, ← Matrix.mul_assoc, hc]
  simp only [Matrix.mul_assoc]

theorem frameLeft_conjTranspose {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z) (x : Cd.frameCode.H → ℂ) :
    (frameLeft Cd V (frameStar Cd x))ᴴ = frameLeft Cd V x := by
  unfold frameLeft
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← leftMulM_conjTranspose_frame,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The partial trace on the left commutes with the maps commuting with the two sides of a cup.** -/
theorem ptrL_comm_of_cup {q : ℕ} {Hh : Type} [Fintype Hh] [DecidableEq Hh]
    (F' : Matrix (strType q [false, true] × Hh) (strType q [false, true] × Hh) ℂ) (Lx : Matrix Hh Hh ℂ)
    (Q : Matrix ((strType q [false, true] × strType q [false, true]) × Hh)
      ((strType q [false, true] × strType q [false, true]) × Hh) ℂ)
    (hQF : Q * ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ F').submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ F').submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) * Q)
    (hQr : Q * (cupDW (q := q) ⊗ₖ (1 : Matrix Hh Hh ℂ)) = (cupDW (q := q) ⊗ₖ (1 : Matrix Hh Hh ℂ)) *
      ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ Lx))
    (hQl : (cupDW (q := q) ⊗ₖ (1 : Matrix Hh Hh ℂ))ᴴ * Q =
      ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ Lx) * (cupDW (q := q) ⊗ₖ (1 : Matrix Hh Hh ℂ))ᴴ) :
    Lx * Codes.ptrL F' = Codes.ptrL F' * Lx := by
  set J := (cupDW (q := q) ⊗ₖ (1 : Matrix Hh Hh ℂ)) with hJ
  set Fb := ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ F').submatrix
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) with hFb
  have htr : Jᴴ * Fb * J = (1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ Codes.ptrL F' := by
    ext ⟨⟨⟩, h⟩ ⟨⟨⟩, h'⟩
    simp only [hJ, hFb, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, Fintype.sum_prod_type, cupDW,
      Matrix.of_apply, Codes.ptrL]
    simp only [apply_ite star, star_one, star_zero, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, ite_and]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Equiv.apply_eq_iff_eq]
  have key : ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ Lx) * (Jᴴ * Fb * J) =
      (Jᴴ * Fb * J) * ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ Lx) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hQl, Matrix.mul_assoc Jᴴ Q Fb, hQF, Matrix.mul_assoc,
      Matrix.mul_assoc, hQr]
    simp only [Matrix.mul_assoc]
  rw [htr, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at key
  ext a b
  have e := congrFun (congrFun key ((), a)) ((), b)
  simpa [Matrix.kroneckerMap_apply] using e

end Frame

/-! ### The partial traces at the family of Lemma 15.67(a) -/

section Traces

variable {X : Type} [Fintype X] [DecidableEq X] {q : ℕ}

theorem ptrR_kronOne_mul (A : Matrix X X ℂ)
    (E : Matrix (X × strType q [false, true]) (X × strType q [false, true]) ℂ) :
    Codes.ptrR ((A ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * E) =
      A * Codes.ptrR E := by
  ext a b
  simp only [Codes.ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem ptrR_mul_kronOne (A : Matrix X X ℂ)
    (E : Matrix (X × strType q [false, true]) (X × strType q [false, true]) ℂ) :
    Codes.ptrR (E * (A ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ))) =
      Codes.ptrR E * A := by
  ext a b
  simp only [Codes.ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- A map commuting with `A ⊗ 1` has a partial trace commuting with `A`. -/
theorem ptrR_comm_of_kronOne {A : Matrix X X ℂ}
    {E : Matrix (X × strType q [false, true]) (X × strType q [false, true]) ℂ}
    (h : (A ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * E =
      E * (A ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ))) :
    A * Codes.ptrR E = Codes.ptrR E * A := by
  rw [← ptrR_kronOne_mul, h, ptrR_mul_kronOne]

theorem ptrL_oneKron_mul (A : Matrix X X ℂ)
    (E : Matrix (strType q [false, true] × X) (strType q [false, true] × X) ℂ) :
    Codes.ptrL (((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ A) * E) =
      A * Codes.ptrL E := by
  ext a b
  simp only [Codes.ptrL, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  calc _ = ∑ y, ∑ x₁, A a x₁ * E (y, x₁) (y, b) := Finset.sum_congr rfl fun y _ => by
        rw [Finset.sum_comm]; simp
    _ = _ := Finset.sum_comm

theorem ptrL_mul_oneKron (A : Matrix X X ℂ)
    (E : Matrix (strType q [false, true] × X) (strType q [false, true] × X) ℂ) :
    Codes.ptrL (E * ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ A)) =
      Codes.ptrL E * A := by
  ext a b
  simp only [Codes.ptrL, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  calc _ = ∑ y, ∑ x₁, E (y, a) (y, x₁) * A x₁ b := Finset.sum_congr rfl fun y _ => by
        rw [Finset.sum_comm]; simp
    _ = _ := Finset.sum_comm

/-- A map commuting with `1 ⊗ A` has a partial trace on the left commuting with `A`. -/
theorem ptrL_comm_of_oneKron {A : Matrix X X ℂ}
    {E : Matrix (strType q [false, true] × X) (strType q [false, true] × X) ℂ}
    (h : ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ A) * E =
      E * ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ A)) :
    A * Codes.ptrL E = Codes.ptrL E * A := by
  rw [← ptrL_oneKron_mul, h, ptrL_mul_oneKron]

end Traces

section Family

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cr" => (bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges
  xfer roots C conj keep

/-- The relabelling of the doubled word `Vᵛ V Vᵛ V` as the pair of its two doubled wires. -/
def legsSplit : Matrix (strType q [false, true] × strType q [false, true]) (strType q (doubledWord 2)) ℂ :=
  Matrix.of fun p y => if strAppendEquiv [false, true] [false, true] y = p then 1 else 0

/-- **The relabelling of the doubled word as its two doubled wires is a map of carriers** of the joint family. -/
theorem legsSplit_hom :
    FrobCodeFamily.Carrier.Hom (jointLegCarrier lxfer Wc (doubledWord 2))
      ((jointLegCarrier lxfer Wc [false, true]).tensor (jointLegCarrier lxfer Wc [false, true])) (legsSplit (q := q)) := by
  intro s a b
  rw [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
  ext p y'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [legsSplit, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Equiv.apply_eq_iff_eq_symm_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.sum_apply, Matrix.kroneckerMap_apply]
  simp only [Equiv.eq_symm_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hb := jointLeg_append_block M xfer roots conj keep positive d lxfer hpc Wc [false, true] [false, true] s a b
    ((strAppendEquiv [false, true] [false, true]).symm p) y'
  rw [Equiv.apply_symm_apply] at hb
  exact hb.symm

/-- The cup of the doubled wire is the nested cup of the doubled word, relabelled. -/
theorem legsSplit_doubledCup : legsSplit (q := q) * doubledCup (q := q) = cupDW (q := q) := by
  ext p u
  simp only [Matrix.mul_apply, legsSplit, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Equiv.apply_eq_iff_eq_symm_apply, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  obtain ⟨⟨a, b, u₁⟩, ⟨c, e, u₂⟩⟩ := p
  obtain rfl : u₁ = (() : strType q []) := rfl
  obtain rfl : u₂ = (() : strType q []) := rfl
  rw [show (strAppendEquiv [false, true] [false, true]).symm ((a, (b, ())), (c, (e, ()))) =
    ((a, (b, (c, (e, ())))) : strType q (doubledWord 2)) from rfl]
  simp only [doubledCup, cupDW, dwSwap, Matrix.of_apply, Equiv.coe_fn_mk]
  by_cases h₁ : a = e <;> by_cases h₂ : b = c <;> simp only [h₁, h₂, and_self, and_true, and_false, true_and,
    false_and, ite_true, ite_false, if_pos, if_neg] <;>
    first
    | rfl
    | (rw [if_neg]; intro h
       have k₁ := congrArg (fun t : strType q [false, true] => t.1) h
       have k₂ := congrArg (fun t : strType q [false, true] => t.2.1) h
       simp only at k₁ k₂
       first | exact h₁ k₁ | exact h₁ k₁.symm | exact h₂ k₂ | exact h₂ k₂.symm)
    | (rw [if_pos]; first | rw [h₁, h₂] | (subst h₁; subst h₂; rfl))

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

local notation "V2" => doubledWireCarrier M xfer roots conj keep positive d lxfer hpc

/-- **The right action through two doubled wires side by side carries the cup to the right multiplication.** -/
theorem frameRight_doubled_cup (z : Cs.frameCode.H → ℂ) :
    frameRight Cs ((V2).tensor (V2)) z * ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ cupDW (q := q)) =
      ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ cupDW (q := q)) *
        (rightMulM Cs.fullMul z ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) := by
  have h1 := frameRight_hom Cs (legsSplit_hom M xfer roots conj keep positive d lxfer hpc) z
  have h2 := frameRight_hom Cs (doubledCup_hom M xfer roots conj keep positive d lxfer hpc Wc) z
  have h0 := frameRight_literal Cs (jointLegCarrier lxfer Wc [])
    (jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc Wc) z
  have hc : ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ cupDW (q := q)) =
      ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ legsSplit (q := q)) *
      ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ doubledCup (q := q)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, legsSplit_doubledCup]
  rw [hc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, h0, Matrix.mul_assoc]

/-- **The partial trace of a realisable map of `𝒩 ⊗ Vᵛ V` is a realisable map of `𝒩`** (Lemma 15.p.6, the partial
traces; Lemma 13.restriction): the partial trace of the list map is realisable, commutes with the range projection
and with the two actions of the list algebra, and restricts to `ι tr(T) ι^*`. -/
theorem partialTraceNum_realisable
    {T : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
    (hT : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R T) :
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (Codes.ptrR T) := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := hT
  refine ⟨Codes.ptrR F, ?_, ?_, ⟨c, hc, ?_⟩, fun x => ptrR_comm_of_kronOne (hFl x), fun z => ?_⟩
  · exact (ptrR_comm_of_kronOne hFc.symm).symm
  · rw [← ptrR_kronOne_mul, hF, ptrR_conj]
  · have h' := ptrR_realisable M conj keep positive (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs)
      hFr
    rw [ptrR_smul'] at h'
    exact h'
  · have hQF := kronOne_comm_frameRight_tensor Cs V2 V2 (F' := F) hFrt z
    have hQr := frameRight_doubled_cup M xfer roots conj keep positive d lxfer hpc z
    have hQl : ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ cupDW (q := q))ᴴ * frameRight Cs ((V2).tensor (V2)) z =
        (rightMulM Cs.fullMul z ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) *
          ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ cupDW (q := q))ᴴ := by
      have e := congrArg Matrix.conjTranspose
        (frameRight_doubled_cup M xfer roots conj keep positive d lxfer hpc (frameRightStar Cs z))
      rw [Matrix.conjTranspose_mul (frameRight Cs ((V2).tensor (V2)) (frameRightStar Cs z)), frameRight_conjTranspose,
        Matrix.conjTranspose_mul] at e
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← rightMulM_conjTranspose_frame,
        Matrix.conjTranspose_conjTranspose] at e ⊢
      exact e
    exact ptrR_comm_of_cup F (rightMulM Cs.fullMul z) _ hQF hQr hQl

/-- **The left action through two doubled wires side by side carries the cup to the left multiplication.** -/
theorem frameLeft_doubled_cup (x : Cs.frameCode.H → ℂ) :
    frameLeft Cs ((V2).tensor (V2)) x * (cupDW (q := q) ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ)) =
      (cupDW (q := q) ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ)) *
        ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ leftMulM Cs.fullMul x) := by
  have h1 := frameLeft_hom Cs (legsSplit_hom M xfer roots conj keep positive d lxfer hpc) x
  have h2 := frameLeft_hom Cs (doubledCup_hom M xfer roots conj keep positive d lxfer hpc Wc) x
  have h0 := frameLeft_literal Cs (jointLegCarrier lxfer Wc [])
    (jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc Wc) x
  have hc : (cupDW (q := q) ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ)) =
      (legsSplit (q := q) ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ)) *
      (doubledCup (q := q) ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, legsSplit_doubledCup]
  rw [hc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, h0, Matrix.mul_assoc]

/-- **The partial trace on the left of a realisable map of `Vᵛ V ⊗ 𝒩` is a realisable map of `𝒩`** (Lemma 15.p.6,
the other partial trace; Lemma 13.restriction). -/
theorem partialTraceLNum_realisable
    {T : Matrix (strType q [false, true] × Fin k) (strType q [false, true] × Fin k) ℂ}
    (hT : DoubledNumberingRealisableL M xfer roots conj keep positive d lxfer hpc hper R T) :
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (Codes.ptrL T) := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := hT
  refine ⟨Codes.ptrL F, ?_, ?_, ⟨c, hc, ?_⟩, fun x => ?_, fun z => ptrL_comm_of_oneKron (hFrt z)⟩
  · exact (ptrL_comm_of_oneKron hFc.symm).symm
  · rw [← ptrL_oneKron_mul, hF, ptrL_conj]
  · have h' := ptrL_realisable M conj keep positive (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs)
      hFr
    rw [ptrL_smul'] at h'
    exact h'
  · have hQF := oneKron_comm_frameLeft_tensor Cs V2 V2 (F' := F) hFl x
    have hQr := frameLeft_doubled_cup M xfer roots conj keep positive d lxfer hpc x
    have hQl : (cupDW (q := q) ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ))ᴴ * frameLeft Cs ((V2).tensor (V2)) x =
        ((1 : Matrix (strType q []) (strType q []) ℂ) ⊗ₖ leftMulM Cs.fullMul x) *
          (cupDW (q := q) ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ))ᴴ := by
      have e := congrArg Matrix.conjTranspose
        (frameLeft_doubled_cup M xfer roots conj keep positive d lxfer hpc (frameStar Cs x))
      rw [Matrix.conjTranspose_mul (frameLeft Cs ((V2).tensor (V2)) (frameStar Cs x)), frameLeft_conjTranspose,
        Matrix.conjTranspose_mul] at e
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← leftMulM_conjTranspose_frame,
        Matrix.conjTranspose_conjTranspose] at e ⊢
      exact e
    exact ptrL_comm_of_cup F (leftMulM Cs.fullMul x) _ hQF hQr hQl

end Family

end SymPlGH.Paper.Section15Steps
