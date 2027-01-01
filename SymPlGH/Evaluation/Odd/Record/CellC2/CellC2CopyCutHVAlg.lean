module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# The realized projection at `t :: ts` on the codes, with the code `t` crossed out (Lemmas 15.17 and 13.19)

Lemma 15.17 (the merges one pair at a time; the later pairs cross the first code),
Lemma 13.19 (the passage through a word is the successive passage through its letters).

Matrix algebra for the second conjunct of the cons decomposition of the mirror cut. Write `s_x` for the step merges,
`B_t` for the passage of the frame with the later pairs through the word of `t`, `κ_x = (stepOne_xᴴ ⊗ 1)(1 ⊗ λ_t)`
(`kapM`), `Π_H` for the passage of the old frame through the code `t`, `V₁`, `V_r` for the realized projections at
`t :: ts` and at `ts` on the coordinates of the codes, `R_s` for the regrouping step:

* `hv_entries_of_range`: from the range condition `B_t (s_xᴴ ⊗ 1) V₁ = (1 ⊗ V_r) (B_t-free form of κ_x)` for every
  `x` and the completeness of the step merges, the entries of `V₁` as a sum over the position pairs;
* `hv_core`: **when `c_W κ_x Π_Hᴴ` passes `V_r` (the interchange), the entries of `V₁` are those of the code `t`
  crossed out of the old frame**: the merges cancel by their completeness and the passage of the word by its
  unitarity;
* `hv_final`, `hv_of_range`: **`(R_sᴴ ⊗ 1) V₁ = (λ_t ⊗ 1) Π_Hᴴ (1 ⊗ V_r) Π_H`** at every index of the old frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {T P H Wt Zn Xp : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P] [Fintype H]
  [DecidableEq H] [Fintype Wt] [DecidableEq Wt] [Fintype Zn] [Fintype Xp]

/-- Four finite sums, the last two moved to the front. -/
theorem sum_four_front {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]

/-- The merge of the pair of a code at `x` beside its isometry, entrywise. -/
def kapM (st : Xp → Matrix (T × P) T ℂ) (lam : Matrix (P × Wt) H ℂ) (x : Xp) : Matrix (T × Wt) (T × H) ℂ :=
  Matrix.of fun r c => ∑ p, star (st x (c.1, p) r.1) * lam (p, r.2) c.2

/-- The merge beside the isometry as a product: `κ_x = (stepOne_xᴴ ⊗ 1)(1 ⊗ λ)`. -/
theorem kapM_eq (st : Xp → Matrix (T × P) T ℂ) (lam : Matrix (P × Wt) H ℂ) (x : Xp) :
    kapM st lam x = ((st x)ᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)).submatrix id (Equiv.prodAssoc T P Wt).symm *
      ((1 : Matrix T T ℂ) ⊗ₖ lam) := by
  ext ⟨a, i⟩ ⟨b, h⟩
  simp only [kapM, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id,
    Equiv.prodAssoc_symm_apply, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The core matrix identity of the realized projection with one code crossed out. -/
theorem hv_core (st : Xp → Matrix (T × P) T ℂ) (lam : Matrix (P × Wt) H ℂ) (Pw : Matrix (Wt × T) (T × Wt) ℂ)
    (PiH : Matrix (H × T) (T × H) ℂ) (sp : Wt → Zn → ℂ) (vr : T → Zn → T → ℂ)
    (hPi : PiHᴴ * PiH = 1) (hPw : Pwᴴ * Pw = 1) (hst : ∑ x, st x * (st x)ᴴ = 1)
    (hnat : ∀ x wt₂ a₂ z₂ h x₀, ∑ b₂, vr a₂ z₂ b₂ * (Pw * kapM st lam x * PiHᴴ) (wt₂, b₂) (h, x₀) =
      ∑ x', (Pw * kapM st lam x * PiHᴴ) (wt₂, a₂) (h, x') * vr x' z₂ x₀)
    (a : T) (q : P) (b : T) (ht : H) :
    ∑ x, ∑ a₁, st x (a, q) a₁ * ∑ wt₂, ∑ a₂, ∑ z₂, star (∑ w₃, Pw (wt₂, a₂) (a₁, w₃) * sp w₃ z₂) *
        ∑ b₂, vr a₂ z₂ b₂ * (Pw * kapM st lam x) (wt₂, b₂) (b, ht) =
      ∑ z₂, ∑ w₃, ∑ h₃, star (sp w₃ z₂) * lam (q, w₃) h₃ *
        ∑ h, ∑ x', star (PiH (h, x') (a, h₃)) * ∑ x₀, vr x' z₂ x₀ * PiH (h, x₀) (b, ht) := by
  set Ω : Zn → H × T → ℂ := fun z₂ hx => ∑ x₀, vr hx.2 z₂ x₀ * PiH (hx.1, x₀) (b, ht) with hΩ
  -- (i) the passage of the merge, after the projection at `ts`, is the conjugated merge on `Ω`
  have hG : ∀ x, Pw * kapM st lam x = Pw * kapM st lam x * PiHᴴ * PiH := by
    intro x; rw [Matrix.mul_assoc _ PiHᴴ PiH, hPi, Matrix.mul_one]
  have hΦ : ∀ x z₂ (r : Wt × T), ∑ b₂, vr r.2 z₂ b₂ * (Pw * kapM st lam x) (r.1, b₂) (b, ht) =
      ((Pw * kapM st lam x * PiHᴴ) *ᵥ Ω z₂) r := by
    intro x z₂ r
    have e : ∀ b₂, (Pw * kapM st lam x) (r.1, b₂) (b, ht) =
        ∑ hx : H × T, (Pw * kapM st lam x * PiHᴴ) (r.1, b₂) hx * PiH hx (b, ht) := by
      intro b₂; conv_lhs => rw [hG x]
      rw [Matrix.mul_apply]
    simp only [e, Matrix.mulVec, dotProduct, hΩ, Fintype.sum_prod_type]
    calc ∑ b₂, vr r.2 z₂ b₂ * ∑ h, ∑ x₀, (Pw * kapM st lam x * PiHᴴ) (r.1, b₂) (h, x₀) * PiH (h, x₀) (b, ht)
        = ∑ h, ∑ x₀, (∑ b₂, vr r.2 z₂ b₂ * (Pw * kapM st lam x * PiHᴴ) (r.1, b₂) (h, x₀)) *
            PiH (h, x₀) (b, ht) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ h, ∑ x₀, (∑ x', (Pw * kapM st lam x * PiHᴴ) (r.1, r.2) (h, x') * vr x' z₂ x₀) *
            PiH (h, x₀) (b, ht) := by simp only [hnat]
      _ = _ := by
          refine Finset.sum_congr rfl fun h _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- (iii) the passage of the word cancels against its adjoint
  have hPP : ∀ x, Pwᴴ * (Pw * kapM st lam x * PiHᴴ) = kapM st lam x * PiHᴴ := by
    intro x; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pwᴴ, hPw, Matrix.one_mul]
  -- (iv) the merges are complete
  have hstE : ∀ (a₁b₁ : T × P) (b₃p : T × P), ∑ x, ∑ a₁, st x a₁b₁ a₁ * star (st x b₃p a₁) =
      if a₁b₁ = b₃p then 1 else 0 := by
    intro u v
    have e := congrFun (congrFun hst u) v
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at e
    exact e
  have hiv : ∀ w₃ (Θ : H × T → ℂ), ∑ x, ∑ a₁, st x (a, q) a₁ * ((kapM st lam x * PiHᴴ) *ᵥ Θ) (a₁, w₃) =
      ∑ h₃, lam (q, w₃) h₃ * (PiHᴴ *ᵥ Θ) (a, h₃) := by
    intro w₃ Θ
    set φ := PiHᴴ *ᵥ Θ with hφ
    set S : P → T → ℂ := fun p b₃ => ∑ h₃, lam (p, w₃) h₃ * φ (b₃, h₃) with hS
    have hK : ∀ x a₁, ((kapM st lam x * PiHᴴ) *ᵥ Θ) (a₁, w₃) =
        ∑ b₃, ∑ p, star (st x (b₃, p) a₁) * S p b₃ := by
      intro x a₁
      rw [← Matrix.mulVec_mulVec, ← hφ]
      simp only [Matrix.mulVec, dotProduct, kapM, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul,
        Finset.mul_sum, hS]
      refine Finset.sum_congr rfl fun b₃ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [hK]
    calc ∑ x, ∑ a₁, st x (a, q) a₁ * ∑ b₃, ∑ p, star (st x (b₃, p) a₁) * S p b₃
        = ∑ x, ∑ a₁, ∑ b₃, ∑ p, st x (a, q) a₁ * star (st x (b₃, p) a₁) * S p b₃ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ b₃, ∑ p, (∑ x, ∑ a₁, st x (a, q) a₁ * star (st x (b₃, p) a₁)) * S p b₃ := by
          rw [sum_four_front]
          simp only [Finset.sum_mul]
      _ = _ := by
          simp only [hstE, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun p _ => by simp [Ne.symm hb])
            (by simp)]
          rw [Finset.sum_eq_single q (fun p _ hp => by simp [Ne.symm hp]) (by simp)]
          simp [hS, hφ]
  have hB : ∀ x a₁, ∑ wt₂, ∑ a₂, ∑ z₂, star (∑ w₃, Pw (wt₂, a₂) (a₁, w₃) * sp w₃ z₂) *
      ∑ b₂, vr a₂ z₂ b₂ * (Pw * kapM st lam x) (wt₂, b₂) (b, ht) =
      ∑ z₂, ∑ w₃, star (sp w₃ z₂) * ((kapM st lam x * PiHᴴ) *ᵥ Ω z₂) (a₁, w₃) := by
    intro x a₁
    have hC : ∀ z₂ w₃, ((kapM st lam x * PiHᴴ) *ᵥ Ω z₂) (a₁, w₃) =
        ∑ wt₂, ∑ a₂, star (Pw (wt₂, a₂) (a₁, w₃)) * ((Pw * kapM st lam x * PiHᴴ) *ᵥ Ω z₂) (wt₂, a₂) := by
      intro z₂ w₃
      rw [← hPP, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, Fintype.sum_prod_type]
    simp only [hC, ← hΦ]
    set Φ : Wt → T → Zn → ℂ := fun wt₂ a₂ z₂ => ∑ b₂, vr a₂ z₂ b₂ * (Pw * kapM st lam x) (wt₂, b₂) (b, ht)
      with hΦdef
    calc ∑ wt₂, ∑ a₂, ∑ z₂, star (∑ w₃, Pw (wt₂, a₂) (a₁, w₃) * sp w₃ z₂) * Φ wt₂ a₂ z₂
        = ∑ wt₂, ∑ a₂, ∑ z₂, ∑ w₃, star (sp w₃ z₂) * (star (Pw (wt₂, a₂) (a₁, w₃)) * Φ wt₂ a₂ z₂) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by rw [star_mul']; ring
      _ = ∑ z₂, ∑ w₃, ∑ wt₂, ∑ a₂, star (sp w₃ z₂) * (star (Pw (wt₂, a₂) (a₁, w₃)) * Φ wt₂ a₂ z₂) :=
          sum_four_front _
      _ = _ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
  simp only [hB]
  calc ∑ x, ∑ a₁, st x (a, q) a₁ * ∑ z₂, ∑ w₃, star (sp w₃ z₂) * ((kapM st lam x * PiHᴴ) *ᵥ Ω z₂) (a₁, w₃)
      = ∑ x, ∑ a₁, ∑ z₂, ∑ w₃, star (sp w₃ z₂) * (st x (a, q) a₁ * ((kapM st lam x * PiHᴴ) *ᵥ Ω z₂) (a₁, w₃)) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ z₂, ∑ w₃, star (sp w₃ z₂) *
          ∑ x, ∑ a₁, st x (a, q) a₁ * ((kapM st lam x * PiHᴴ) *ᵥ Ω z₂) (a₁, w₃) := by
        rw [sum_four_front]
        simp only [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun w₃ _ => ?_
        rw [hiv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₃ _ => ?_
        simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, Fintype.sum_prod_type, hΩ]
        ring

/-- A finite sum of Kronecker products with a fixed right factor. -/
theorem finsetSum_kron' {κ A B C D : Type} [Fintype κ] (f : κ → Matrix A B ℂ) (g : Matrix C D ℂ) :
    ∑ j, f j ⊗ₖ g = (∑ j, f j) ⊗ₖ g := by
  ext a b
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

section Final

variable {Wr X Hr : Type} [Fintype Wr] [DecidableEq Wr] [Fintype X] [DecidableEq X] [Fintype Hr] [DecidableEq Hr]
  {n : ℕ}

/-- The final matrix identity of the realized projection with one code crossed out. -/
theorem hv_final (V1 : Matrix (((T × (Fin (n + 1) → P)) × (Wt × Wr)) × X) ((T × (H × Hr)) × X) ℂ)
    (Rs : Matrix ((Fin (n + 1) → P) × (Wt × Wr)) ((P × Wt) × ((Fin n → P) × Wr)) ℂ)
    (Sp : Matrix (Wt × (Fin n → P)) ((Fin n → P) × Wt) ℂ)
    (hRs : ∀ g w p w₀ z v, Rs (g, w) ((p, w₀), (z, v)) =
      if g 0 = p ∧ w.2 = v then star (Sp (w₀, z) (Fin.tail g, w.1)) else 0)
    (hRsu : Rsᴴ * Rs = 1) (lam : Matrix (P × Wt) H ℂ)
    (Mt : T → H → ((Fin n → P) × Wr) × X → (T × (H × Hr)) × X → ℂ)
    (hV1 : ∀ a g wt wr xc c, V1 (((a, g), (wt, wr)), xc) c =
      ∑ z₂, ∑ w₃, ∑ h₃, star (Sp (w₃, z₂) (Fin.tail g, wt)) * lam (g 0, w₃) h₃ * Mt a h₃ ((z₂, wr), xc) c)
    (a' : T) :
    (Rs ⊗ₖ (1 : Matrix X X ℂ))ᴴ *
        (Matrix.of fun (q : ((Fin (n + 1) → P) × (Wt × Wr)) × X) (c : (T × (H × Hr)) × X) =>
          V1 (((a', q.1.1), q.1.2), q.2) c) =
      ((lam ⊗ₖ (1 : Matrix (((Fin n → P) × Wr) × X) (((Fin n → P) × Wr) × X) ℂ)) *
        (Matrix.of fun (p : H × (((Fin n → P) × Wr) × X)) (c : (T × (H × Hr)) × X) => Mt a' p.1 p.2 c)).submatrix
        (Equiv.prodAssoc (P × Wt) ((Fin n → P) × Wr) X) id := by
  set Y := ((lam ⊗ₖ (1 : Matrix (((Fin n → P) × Wr) × X) (((Fin n → P) × Wr) × X) ℂ)) *
    (Matrix.of fun (p : H × (((Fin n → P) × Wr) × X)) (c : (T × (H × Hr)) × X) => Mt a' p.1 p.2 c)).submatrix
    (Equiv.prodAssoc (P × Wt) ((Fin n → P) × Wr) X) id with hY
  have hVY : (Matrix.of fun (q : ((Fin (n + 1) → P) × (Wt × Wr)) × X) (c : (T × (H × Hr)) × X) =>
      V1 (((a', q.1.1), q.1.2), q.2) c) = (Rs ⊗ₖ (1 : Matrix X X ℂ)) * Y := by
    ext ⟨⟨g, wt, wr⟩, xc⟩ c
    simp only [Matrix.of_apply, hV1, hY, Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply,
      kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, hRs, ite_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hVY, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hRsu, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.one_mul]

/-- The entries of the realized projection with one code crossed out, from the range condition. -/
theorem hv_entries_of_range {Xp' : Type} [Fintype Xp'] (st : Xp' → Matrix (T × P) T ℂ)
    (S : Xp' → Matrix (T × (Fin (n + 1) → P)) (T × (Fin n → P)) ℂ)
    (hS : ∀ x c g a z, S x (c, g) (a, z) = st x (c, g 0) a * if Fin.tail g = z then 1 else 0)
    (hsum : ∑ x, S x * (S x)ᴴ = 1) (Pw : Matrix (Wt × T) (T × Wt) ℂ)
    (Sp : Matrix (Wt × (Fin n → P)) ((Fin n → P) × Wt) ℂ)
    (hBt : (successiveCablePassage Pw Sp)ᴴ * successiveCablePassage Pw Sp = 1) (lam : Matrix (P × Wt) H ℂ)
    (V1 : Matrix (((T × (Fin (n + 1) → P)) × (Wt × Wr)) × X) ((T × (H × Hr)) × X) ℂ)
    (Vr : Matrix (((T × (Fin n → P)) × Wr) × X) ((T × Hr) × X) ℂ)
    (hR : ∀ x, passInMat (successiveCablePassage Pw Sp) (Wr × X) *
        ((((S x ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V1).submatrix
          (((Equiv.refl (T × (Fin n → P))).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
            ((Equiv.refl (Wt × Wr)).symm.prodCongr (Equiv.refl X)))).trans
              (Equiv.prodAssoc (T × (Fin n → P)) (Wt × Wr) X).symm) id) =
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ Vr.submatrix (Equiv.prodAssoc (T × (Fin n → P)) Wr X).symm id) *
        Matrix.of (fun (r : Wt × ((T × Hr) × X)) (q : (T × (H × Hr)) × X) =>
          (∑ a' : T, ∑ p : P, ∑ i : Wt, Pw (r.1, r.2.1.1) (a', i) * star (st x (q.1.1, p) a') * lam (p, i) q.1.2.1) *
            ((if r.2.1.2 = q.1.2.2 then 1 else 0) * (if r.2.2 = q.2 then 1 else 0))))
    (a : T) (g : Fin (n + 1) → P) (wt : Wt) (wr : Wr) (xc : X) (b : T) (ht : H) (hr : Hr) (xc' : X) :
    V1 (((a, g), (wt, wr)), xc) ((b, (ht, hr)), xc') =
      ∑ x, ∑ a₁, st x (a, g 0) a₁ * ∑ wt₂, ∑ a₂, ∑ z₂,
        star (∑ w₃, Pw (wt₂, a₂) (a₁, w₃) * Sp (w₃, z₂) (Fin.tail g, wt)) *
        ∑ b₂, Vr (((a₂, z₂), wr), xc) ((b₂, hr), xc') * (Pw * kapM st lam x) (wt₂, b₂) (b, ht) := by
  set Bt := successiveCablePassage Pw Sp with hBtdef
  set ρ := ((Equiv.refl (T × (Fin n → P))).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
    ((Equiv.refl (Wt × Wr)).symm.prodCongr (Equiv.refl X)))).trans
      (Equiv.prodAssoc (T × (Fin n → P)) (Wt × Wr) X).symm with hρ
  have hpk : passInMat Bt (Wr × X) = (Bt ⊗ₖ (1 : Matrix (Wr × X) (Wr × X) ℂ)).submatrix
      (Equiv.prodAssoc Wt (T × (Fin n → P)) (Wr × X)).symm
      (Equiv.prodAssoc (T × (Fin n → P)) Wt (Wr × X)).symm := by
    ext ⟨z, a, y⟩ ⟨a', z', y'⟩
    simp [passInMat, Matrix.kroneckerMap_apply]
  have hu : (passInMat Bt (Wr × X))ᴴ * passInMat Bt (Wr × X) = 1 := by
    rw [hpk, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, hBt, Matrix.one_mul, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  have hD : ∀ x, ((S x ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V1 =
      ((passInMat Bt (Wr × X))ᴴ * (((1 : Matrix Wt Wt ℂ) ⊗ₖ
        Vr.submatrix (Equiv.prodAssoc (T × (Fin n → P)) Wr X).symm id) *
        Matrix.of (fun (r : Wt × ((T × Hr) × X)) (q : (T × (H × Hr)) × X) =>
          (∑ a' : T, ∑ p : P, ∑ i : Wt, Pw (r.1, r.2.1.1) (a', i) * star (st x (q.1.1, p) a') * lam (p, i) q.1.2.1) *
            ((if r.2.1.2 = q.1.2.2 then 1 else 0) * (if r.2.2 = q.2 then 1 else 0))))).submatrix ρ.symm id := by
    intro x
    rw [← hR x, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.submatrix_submatrix]
    simp only [Equiv.self_comp_symm, Function.comp_id, Matrix.submatrix_id_id]
  have hV : V1 = ∑ x, ((S x ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) *
      (((S x ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V1) := by
    have e : ∀ x, ((S x ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) *
        (((S x ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V1) =
        (((S x * (S x)ᴴ) ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) * V1 := by
      intro x
      rw [← Matrix.mul_assoc, ← mul_kronecker_mul, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
    simp only [e]
    rw [← Matrix.sum_mul, finsetSum_kron', finsetSum_kron', hsum, Matrix.one_kronecker_one,
      Matrix.one_kronecker_one, Matrix.one_mul]
  rw [hV, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hD x]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, hS, Matrix.submatrix_apply,
    conjTranspose_apply, passInMat, Matrix.of_apply, hρ, Equiv.trans_apply, Equiv.prodCongr_symm,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.symm_trans_apply, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.refl_apply, Prod.map, Equiv.symm_symm, id, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_sum, star_mul',
    apply_ite star, star_one, star_zero, hBtdef, successiveCablePassage, passageBlock, kapM]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => congrArg _ ?_))
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The realized projection with one code crossed out, from the range condition. -/
theorem hv_of_range {Xp' : Type} [Fintype Xp'] (st : Xp' → Matrix (T × P) T ℂ)
    (S : Xp' → Matrix (T × (Fin (n + 1) → P)) (T × (Fin n → P)) ℂ)
    (hS : ∀ x c g a z, S x (c, g) (a, z) = st x (c, g 0) a * if Fin.tail g = z then 1 else 0)
    (hsum : ∑ x, S x * (S x)ᴴ = 1) (hst : ∑ x, st x * (st x)ᴴ = 1) (Pw : Matrix (Wt × T) (T × Wt) ℂ)
    (Sp : Matrix (Wt × (Fin n → P)) ((Fin n → P) × Wt) ℂ)
    (hBt : (successiveCablePassage Pw Sp)ᴴ * successiveCablePassage Pw Sp = 1) (hPw : Pwᴴ * Pw = 1)
    (lam : Matrix (P × Wt) H ℂ) (PiH : Matrix (H × T) (T × H) ℂ) (hPi : PiHᴴ * PiH = 1)
    (V1 : Matrix (((T × (Fin (n + 1) → P)) × (Wt × Wr)) × X) ((T × (H × Hr)) × X) ℂ)
    (Vr : Matrix (((T × (Fin n → P)) × Wr) × X) ((T × Hr) × X) ℂ)
    (hR : ∀ x, passInMat (successiveCablePassage Pw Sp) (Wr × X) *
        ((((S x ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V1).submatrix
          (((Equiv.refl (T × (Fin n → P))).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
            ((Equiv.refl (Wt × Wr)).symm.prodCongr (Equiv.refl X)))).trans
              (Equiv.prodAssoc (T × (Fin n → P)) (Wt × Wr) X).symm) id) =
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ Vr.submatrix (Equiv.prodAssoc (T × (Fin n → P)) Wr X).symm id) *
        Matrix.of (fun (r : Wt × ((T × Hr) × X)) (q : (T × (H × Hr)) × X) =>
          (∑ a' : T, ∑ p : P, ∑ i : Wt, Pw (r.1, r.2.1.1) (a', i) * star (st x (q.1.1, p) a') * lam (p, i) q.1.2.1) *
            ((if r.2.1.2 = q.1.2.2 then 1 else 0) * (if r.2.2 = q.2 then 1 else 0))))
    (hnat : ∀ x wr xc hr xc' wt₂ a₂ z₂ h x₀, ∑ b₂, Vr (((a₂, z₂), wr), xc) ((b₂, hr), xc') *
        (Pw * kapM st lam x * PiHᴴ) (wt₂, b₂) (h, x₀) =
      ∑ x', (Pw * kapM st lam x * PiHᴴ) (wt₂, a₂) (h, x') * Vr (((x', z₂), wr), xc) ((x₀, hr), xc'))
    (Rs : Matrix ((Fin (n + 1) → P) × (Wt × Wr)) ((P × Wt) × ((Fin n → P) × Wr)) ℂ)
    (hRs : ∀ g w p w₀ z v, Rs (g, w) ((p, w₀), (z, v)) =
      if g 0 = p ∧ w.2 = v then star (Sp (w₀, z) (Fin.tail g, w.1)) else 0)
    (hRsu : Rsᴴ * Rs = 1) (a' : T) :
    (Rs ⊗ₖ (1 : Matrix X X ℂ))ᴴ *
        (Matrix.of fun (q : ((Fin (n + 1) → P) × (Wt × Wr)) × X) (c : (T × (H × Hr)) × X) =>
          V1 (((a', q.1.1), q.1.2), q.2) c) =
      ((lam ⊗ₖ (1 : Matrix (((Fin n → P) × Wr) × X) (((Fin n → P) × Wr) × X) ℂ)) *
        (Matrix.of fun (p : H × (((Fin n → P) × Wr) × X)) (c : (T × (H × Hr)) × X) =>
          ∑ h₃, ∑ b₅, star (PiH (h₃, b₅) (a', p.1)) *
            ∑ b'', Vr (((b₅, p.2.1.1), p.2.1.2), p.2.2) ((b'', c.1.2.2), c.2) *
              PiH (h₃, b'') (c.1.1, c.1.2.1))).submatrix
        (Equiv.prodAssoc (P × Wt) ((Fin n → P) × Wr) X) id := by
  refine hv_final V1 Rs Sp hRs hRsu lam (fun a h₃ r c => ∑ h, ∑ x', star (PiH (h, x') (a, h₃)) *
    ∑ x₀, Vr (((x', r.1.1), r.1.2), r.2) ((x₀, c.1.2.2), c.2) * PiH (h, x₀) (c.1.1, c.1.2.1)) ?_ a'
  rintro a g wt wr xc ⟨⟨b, ht, hr⟩, xc'⟩
  rw [hv_entries_of_range st S hS hsum Pw Sp hBt lam V1 Vr hR a g wt wr xc b ht hr xc']
  exact hv_core st lam Pw PiH (fun w₃ z₂ => Sp (w₃, z₂) (Fin.tail g, wt))
    (fun a₂ z₂ b₂ => Vr (((a₂, z₂), wr), xc) ((b₂, hr), xc')) hPi hPw hst
    (fun x wt₂ a₂ z₂ h x₀ => hnat x wr xc hr xc' wt₂ a₂ z₂ h x₀) a (g 0) b ht

end Final

end SymPlGH.Evaluation.Odd.Record
