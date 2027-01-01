module

public import SymPlGH.Paper.Section15StepsBundlesLongStringAbstract
public import SymPlGH.Paper.Section15StepsBundlesTauRealReadout

/-!
# Section 15.11, Lemma 15.56 (vi): maps over the longer lists, the further lists joined on the outputs

For the list algebra `𝒩' = 𝒩 ⊗ ℛ` (product `m` of `ℛ`) every wire `A'` over `𝒩'` is read through a map
`g_A : A' → A ⊗ ℛ` that carries the further lists to the right: `Γ` on a string of legs, the insertion of the unit of
`ℛ` on a wire that the lists do not touch, and on a product `g_{AC} = m_{A,C} (g_A ⊗ g_C)`, the factor `ℛ` of `A`
passing `C` and multiplied with that of `C` (`longMul`). A map `f'` over `𝒩'` is the map `f` over `𝒩` beside `ℛ` when
`g_B f' = (f ⊗ 1) g_A` (`JoinRule`). This relation composes, and tensors when the right factor commutes with the
passages of `ℛ`; the products are associative through the product law of the passages (proof of Lemma 15.56, (iii)).

* `joinProd`: `g_{AC} = m_{A,C} (g_A ⊗ g_C)`; `JoinRule`: `g_B f' = (f ⊗ 1) g_A`;
* `JoinRule.comp`, `JoinRule.smul`, `JoinRule.one`, `JoinRule.kron`, `JoinRule.symm_of_unitary`;
* `longMul_kron_natural`: `m_{B,D} ((f ⊗ 1) ⊗ (k ⊗ 1)) = ((f ⊗ k) ⊗ 1) m_{A,C}` for `k` commuting with the passages;
* `longMul_assoc_join`, `JoinRule.assoc`: the associator of three products.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Join

variable {R : Type} [Fintype R] [DecidableEq R] (m : Matrix R (R × R) ℂ)
  {A A' B B' C C' D D' E E' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D'] [Fintype E] [DecidableEq E] [Fintype E']
  [DecidableEq E']

/-- **The further lists of a product, joined**: `g_{AC} = m_{A,C} (g_A ⊗ g_C)`. -/
def joinProd (gA : Matrix (A × R) A' ℂ) (gC : Matrix (C × R) C' ℂ) (ΦC : Matrix (C × R) (R × C) ℂ) :
    Matrix ((A × C) × R) (A' × C') ℂ :=
  longMul A ΦC m * (gA ⊗ₖ gC)

/-- **A map over the longer lists is a map beside `ℛ`**: `g_B f' = (f ⊗ 1) g_A`. -/
def JoinRule (gA : Matrix (A × R) A' ℂ) (gB : Matrix (B × R) B' ℂ) (f : Matrix B A ℂ) (f' : Matrix B' A' ℂ) :
    Prop :=
  gB * f' = (f ⊗ₖ (1 : Matrix R R ℂ)) * gA

variable {m}

theorem JoinRule.comp {gA : Matrix (A × R) A' ℂ} {gB : Matrix (B × R) B' ℂ} {gC : Matrix (C × R) C' ℂ}
    {f : Matrix B A ℂ} {f' : Matrix B' A' ℂ} {k : Matrix C B ℂ} {k' : Matrix C' B' ℂ}
    (hf : JoinRule gA gB f f') (hk : JoinRule gB gC k k') : JoinRule gA gC (k * f) (k' * f') := by
  unfold JoinRule at *
  rw [← Matrix.mul_assoc, hk, Matrix.mul_assoc, hf, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

theorem JoinRule.one (gA : Matrix (A × R) A' ℂ) : JoinRule gA gA (1 : Matrix A A ℂ) (1 : Matrix A' A' ℂ) := by
  unfold JoinRule
  rw [Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

theorem JoinRule.smul {gA : Matrix (A × R) A' ℂ} {gB : Matrix (B × R) B' ℂ} {f : Matrix B A ℂ}
    {f' : Matrix B' A' ℂ} (c : ℂ) (hf : JoinRule gA gB f f') : JoinRule gA gB (c • f) (c • f') := by
  unfold JoinRule at *
  rw [Matrix.mul_smul, hf, smul_kronecker, Matrix.smul_mul]

theorem JoinRule.of_eq {gA : Matrix (A × R) A' ℂ} {gB : Matrix (B × R) B' ℂ} {f₁ f₂ : Matrix B A ℂ}
    {f₁' f₂' : Matrix B' A' ℂ} (hf : JoinRule gA gB f₁ f₁') (e : f₁ = f₂) (e' : f₁' = f₂') :
    JoinRule gA gB f₂ f₂' := by
  subst e e'; exact hf

theorem JoinRule.congr_g {gA gA₂ : Matrix (A × R) A' ℂ} {gB gB₂ : Matrix (B × R) B' ℂ} {f : Matrix B A ℂ}
    {f' : Matrix B' A' ℂ} (hf : JoinRule gA gB f f') (eA : gA = gA₂) (eB : gB = gB₂) : JoinRule gA₂ gB₂ f f' := by
  subst eA eB; exact hf

/-- **A relation between unitary relabellings can be reversed.** -/
theorem JoinRule.symm_of_unitary {gA : Matrix (A × R) A' ℂ} {gB : Matrix (B × R) B' ℂ} {f : Matrix B A ℂ}
    {f' : Matrix B' A' ℂ} (hf : JoinRule gA gB f f') (hu : fᴴ * f = 1) (hu' : f' * f'ᴴ = 1) :
    JoinRule gB gA fᴴ f'ᴴ := by
  unfold JoinRule at *
  have e : gB = (f ⊗ₖ (1 : Matrix R R ℂ)) * gA * f'ᴴ := by
    rw [← hf, Matrix.mul_assoc, hu', Matrix.mul_one]
  rw [e]
  simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, hu, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

/-- **The multiplication beside `ℛ` is natural** for a map of the first factor and a map of the second factor that
commutes with the passages of `ℛ`: `m_{B,D} ((f ⊗ 1) ⊗ (k ⊗ 1)) = ((f ⊗ k) ⊗ 1) m_{A,C}`. -/
theorem longMul_kron_natural (m : Matrix R (R × R) ℂ) {ΦC : Matrix (C × R) (R × C) ℂ} {ΦD : Matrix (D × R) (R × D) ℂ}
    (f : Matrix B A ℂ) {k : Matrix D C ℂ} (hc : CommutesPass ΦC ΦD k) :
    longMul B ΦD m * ((f ⊗ₖ (1 : Matrix R R ℂ)) ⊗ₖ (k ⊗ₖ (1 : Matrix R R ℂ))) =
      ((f ⊗ₖ k) ⊗ₖ (1 : Matrix R R ℂ)) * longMul A ΦC m := by
  have hc' : ∀ (d : D) (x : R) (ra : R) (c : C),
      ∑ d', ΦD (d, x) (ra, d') * k d' c = ∑ c', k d c' * ΦC (c', x) (ra, c) := by
    intro d x ra c
    have e := congrFun (congrFun hc (d, x)) (ra, c)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e
  ext ⟨⟨b, d⟩, r⟩ ⟨⟨a, ra⟩, ⟨c, rc⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, longMul_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e2 := hc' d x ra c
  calc ∑ d', ΦD (d, x) (ra, d') * m r (x, rc) * (f b a * k d' c)
      = f b a * m r (x, rc) * ∑ d', ΦD (d, x) (ra, d') * k d' c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = f b a * m r (x, rc) * ∑ c', k d c' * ΦC (c', x) (ra, c) := by rw [e2]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Tensor product of two maps beside `ℛ`**, the second commuting with the passages of `ℛ`. -/
theorem JoinRule.kron {gA : Matrix (A × R) A' ℂ} {gB : Matrix (B × R) B' ℂ} {gC : Matrix (C × R) C' ℂ}
    {gD : Matrix (D × R) D' ℂ} {ΦC : Matrix (C × R) (R × C) ℂ} {ΦD : Matrix (D × R) (R × D) ℂ}
    {f : Matrix B A ℂ} {f' : Matrix B' A' ℂ} {k : Matrix D C ℂ} {k' : Matrix D' C' ℂ}
    (hf : JoinRule gA gB f f') (hk : JoinRule gC gD k k') (hc : CommutesPass ΦC ΦD k) :
    JoinRule (joinProd m gA gC ΦC) (joinProd m gB gD ΦD) (f ⊗ₖ k) (f' ⊗ₖ k') := by
  unfold JoinRule joinProd at *
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, hf, hk, mul_kronecker_mul, ← Matrix.mul_assoc,
    longMul_kron_natural m f hc, Matrix.mul_assoc]

/-- The associativity of `m` in the coordinates of `longMul_absPiS`. -/
def MulAssoc (m : Matrix R (R × R) ℂ) : Prop :=
  ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t)

/-- Three sums, the first moved to the back. -/
theorem join_sum3_first {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- Four sums, the first moved to the back. -/
theorem join_sum4_first {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => join_sum3_first _

/-- Four sums in the reverse order. -/
theorem join_sum4_rev {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  rw [join_sum4_first]
  rw [join_sum3_first]
  exact Finset.sum_comm

/-- Five sums, the last moved to the front. -/
theorem join_sum5_last {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (f : α → β → γ → δ → ε → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
  have h2 : ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have h3 : ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e :=
    Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h1, h2, h3]
  exact Finset.sum_comm

/-- **The two multiplications of three factors beside `ℛ` agree**: `m_{AB,C} (m_{A,B} ⊗ 1) α = (α ⊗ 1) m_{A,BC}
(1 ⊗ m_{B,C})`, through the product law of the passage of `ℛ` through `C` and the associativity of `m`. -/
theorem longMul_assoc_join (m : Matrix R (R × R) ℂ) (hAs : MulAssoc m) (ΦB : Matrix (B × R) (R × B) ℂ)
    (ΦC : Matrix (C × R) (R × C) ℂ) (hRC : RightProductLaw ΦC m) :
    longMul (A × B) ΦC m * (longMul A ΦB m ⊗ₖ (1 : Matrix (C × R) (C × R) ℂ)) *
        Carrier.assocMat (A × R) (B × R) (C × R) =
      (Carrier.assocMat A B C ⊗ₖ (1 : Matrix R R ℂ)) * longMul A (successiveCarrierPassage ΦB ΦC) m *
        ((1 : Matrix (A × R) (A × R) ℂ) ⊗ₖ longMul B ΦC m) := by
  ext ⟨⟨⟨a, b⟩, c⟩, r⟩ ⟨⟨a', ra⟩, ⟨⟨b', rb⟩, ⟨c', rc⟩⟩⟩
  rw [Carrier.mul_assocMat_apply]
  have hL : (longMul (A × B) ΦC m * (longMul A ΦB m ⊗ₖ (1 : Matrix (C × R) (C × R) ℂ)))
      (((a, b), c), r) (((a', ra), (b', rb)), (c', rc)) =
      if a = a' then ∑ r₁, ∑ y, ∑ x, ΦC (c, x) (r₁, c') * m r (x, rc) * (ΦB (b, y) (ra, b') * m r₁ (y, rb))
      else 0 := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, longMul_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul,
      zero_mul, mul_ite, mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]
    split_ifs <;> simp [Finset.sum_mul, Finset.mul_sum]
  have hR : ((Carrier.assocMat A B C ⊗ₖ (1 : Matrix R R ℂ)) * longMul A (successiveCarrierPassage ΦB ΦC) m *
        ((1 : Matrix (A × R) (A × R) ℂ) ⊗ₖ longMul B ΦC m)) (((a, b), c), r) ((a', ra), ((b', rb), (c', rc))) =
      if a = a' then ∑ c₁, ∑ r₁, ∑ y, ∑ x, ∑ h,
        ΦB (b, h) (ra, b') * ΦC (c, x) (h, c₁) * m r (x, r₁) * (ΦC (c₁, y) (rb, c') * m r₁ (y, rc)) else 0 := by
    have e1 : ((Carrier.assocMat A B C ⊗ₖ (1 : Matrix R R ℂ)) * longMul A (successiveCarrierPassage ΦB ΦC) m)
        (((a, b), c), r) = longMul A (successiveCarrierPassage ΦB ΦC) m ((a, (b, c)), r) := by
      funext w
      rw [Matrix.mul_apply, Finset.sum_eq_single ((a, (b, c)), r)]
      · simp [kroneckerMap_apply, Carrier.assocMat, Matrix.one_apply]
      · rintro ⟨⟨a₁, ⟨b₁, c₁⟩⟩, r₁⟩ _ hne
        simp only [kroneckerMap_apply, Carrier.assocMat, of_apply, Matrix.one_apply]
        split_ifs with h1 h2 <;> simp_all
      · simp
    rw [Matrix.mul_apply]
    simp only [e1]
    simp only [Fintype.sum_prod_type, longMul_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul, zero_mul, mul_ite,
      mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and, successiveCarrierPassage_apply]
    split_ifs with ha
    · simp [Finset.sum_mul, Finset.mul_sum]
    · rfl
  rw [hL, hR]
  split_ifs with ha
  · -- the product law of `Φ_C`, then the associativity of `m`
    have key : ∀ h : R, ∑ r₁, ∑ x, ΦC (c, x) (r₁, c') * m r (x, rc) * m r₁ (h, rb) =
        ∑ c₁, ∑ r₁, ∑ y, ∑ x, ΦC (c, x) (h, c₁) * m r (x, r₁) * (ΦC (c₁, y) (rb, c') * m r₁ (y, rc)) := by
      intro h
      have e1 : ∀ x, ∑ r₁, ΦC (c, x) (r₁, c') * m r₁ (h, rb) =
          ∑ a₀, ∑ b₀, ∑ h₅, m x (a₀, b₀) * ΦC (c, a₀) (h, h₅) * ΦC (h₅, b₀) (rb, c') := fun x => hRC c c' x h rb
      calc ∑ r₁, ∑ x, ΦC (c, x) (r₁, c') * m r (x, rc) * m r₁ (h, rb)
          = ∑ x, m r (x, rc) * ∑ r₁, ΦC (c, x) (r₁, c') * m r₁ (h, rb) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ x, m r (x, rc) * ∑ a₀, ∑ b₀, ∑ h₅, m x (a₀, b₀) * ΦC (c, a₀) (h, h₅) * ΦC (h₅, b₀) (rb, c') := by
            simp only [e1]
        _ = ∑ x, ∑ a₀, ∑ b₀, ∑ h₅, m r (x, rc) * m x (a₀, b₀) * ΦC (c, a₀) (h, h₅) * ΦC (h₅, b₀) (rb, c') := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ a₀, ∑ b₀, ∑ h₅, ∑ x, m r (x, rc) * m x (a₀, b₀) * ΦC (c, a₀) (h, h₅) * ΦC (h₅, b₀) (rb, c') := by
            exact join_sum4_first _
        _ = ∑ a₀, ∑ b₀, ∑ h₅, (∑ j, m r (a₀, j) * m j (b₀, rc)) * ΦC (c, a₀) (h, h₅) * ΦC (h₅, b₀) (rb, c') := by
            refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun b₀ _ =>
              Finset.sum_congr rfl fun h₅ _ => ?_
            rw [← hAs, Finset.sum_mul, Finset.sum_mul]
        _ = ∑ a₀, ∑ b₀, ∑ h₅, ∑ j, ΦC (c, a₀) (h, h₅) * m r (a₀, j) * (ΦC (h₅, b₀) (rb, c') * m j (b₀, rc)) := by
            refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun b₀ _ =>
              Finset.sum_congr rfl fun h₅ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [join_sum4_rev]
            exact Finset.sum_comm
    calc ∑ r₁, ∑ y, ∑ x, ΦC (c, x) (r₁, c') * m r (x, rc) * (ΦB (b, y) (ra, b') * m r₁ (y, rb))
        = ∑ y, ΦB (b, y) (ra, b') * ∑ r₁, ∑ x, ΦC (c, x) (r₁, c') * m r (x, rc) * m r₁ (y, rb) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ y, ΦB (b, y) (ra, b') * ∑ c₁, ∑ r₁, ∑ y', ∑ x,
            ΦC (c, x) (y, c₁) * m r (x, r₁) * (ΦC (c₁, y') (rb, c') * m r₁ (y', rc)) := by
          simp only [key]
      _ = ∑ y, ∑ c₁, ∑ r₁, ∑ y', ∑ x,
            ΦB (b, y) (ra, b') * ΦC (c, x) (y, c₁) * m r (x, r₁) * (ΦC (c₁, y') (rb, c') * m r₁ (y', rc)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          exact (join_sum5_last (fun c₁ r₁ y' x h => ΦB (b, h) (ra, b') * ΦC (c, x) (h, c₁) * m r (x, r₁) *
            (ΦC (c₁, y') (rb, c') * m r₁ (y', rc)))).symm
  · rfl

/-- **The associator of three products beside `ℛ`**: `g_{(AB)C} α' = (α ⊗ 1) g_{A(BC)}`. -/
theorem JoinRule.assoc (hAs : MulAssoc m) (gA : Matrix (A × R) A' ℂ) (gB : Matrix (B × R) B' ℂ)
    (gC : Matrix (C × R) C' ℂ) (ΦB : Matrix (B × R) (R × B) ℂ) (ΦC : Matrix (C × R) (R × C) ℂ)
    (hRC : RightProductLaw ΦC m) :
    JoinRule (joinProd m gA (joinProd m gB gC ΦC) (successiveCarrierPassage ΦB ΦC))
      (joinProd m (joinProd m gA gB ΦB) gC ΦC) (Carrier.assocMat A B C) (Carrier.assocMat A' B' C') := by
  unfold JoinRule joinProd
  have e2 : (gA ⊗ₖ (longMul B ΦC m * (gB ⊗ₖ gC))) =
      ((1 : Matrix (A × R) (A × R) ℂ) ⊗ₖ longMul B ΦC m) * (gA ⊗ₖ (gB ⊗ₖ gC)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have e3 : ((longMul A ΦB m * (gA ⊗ₖ gB)) ⊗ₖ gC) =
      (longMul A ΦB m ⊗ₖ (1 : Matrix (C × R) (C × R) ℂ)) * ((gA ⊗ₖ gB) ⊗ₖ gC) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have e4 : ((gA ⊗ₖ gB) ⊗ₖ gC) * Carrier.assocMat A' B' C' =
      Carrier.assocMat (A × R) (B × R) (C × R) * (gA ⊗ₖ (gB ⊗ₖ gC)) := by
    ext ⟨⟨a, b⟩, c⟩ ⟨a', ⟨b', c'⟩⟩
    rw [Carrier.mul_assocMat_apply, Carrier.assocMat_mul_apply]
    simp only [kroneckerMap_apply, mul_assoc]
  calc longMul (A × B) ΦC m * ((longMul A ΦB m * (gA ⊗ₖ gB)) ⊗ₖ gC) * Carrier.assocMat A' B' C'
      = longMul (A × B) ΦC m * (longMul A ΦB m ⊗ₖ (1 : Matrix (C × R) (C × R) ℂ)) *
          (((gA ⊗ₖ gB) ⊗ₖ gC) * Carrier.assocMat A' B' C') := by
        rw [e3]; simp only [Matrix.mul_assoc]
    _ = longMul (A × B) ΦC m * (longMul A ΦB m ⊗ₖ (1 : Matrix (C × R) (C × R) ℂ)) *
          Carrier.assocMat (A × R) (B × R) (C × R) * (gA ⊗ₖ (gB ⊗ₖ gC)) := by
        rw [e4]; simp only [Matrix.mul_assoc]
    _ = (Carrier.assocMat A B C ⊗ₖ (1 : Matrix R R ℂ)) * longMul A (successiveCarrierPassage ΦB ΦC) m *
          ((1 : Matrix (A × R) (A × R) ℂ) ⊗ₖ longMul B ΦC m) * (gA ⊗ₖ (gB ⊗ₖ gC)) := by
        rw [longMul_assoc_join m hAs ΦB ΦC hRC]
    _ = _ := by rw [e2]; simp only [Matrix.mul_assoc]

end Join

end SymPlGH.Paper.Section15Steps
