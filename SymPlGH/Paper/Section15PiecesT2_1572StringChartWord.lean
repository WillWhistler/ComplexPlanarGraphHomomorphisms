module

public import SymPlGH.Paper.Section15PiecesChartProduct
public import SymPlGH.Core.Matrix.MatrixPassageNaturality

/-!
# The action of a word of bundles on a string, letter by letter

For slices `B : H → End(Y)` of the first letter, the passage `Pw` of a word `W` through `Y` and an action
`ρ : W → End(T)` of the word on the rest of the string, the coordinate `(l, w)` of the word `H W` acts on `Y ⊗ T` by
`wordSlice (l, w) = ∑_{w′} B_l (Pw)_{w′ w} ⊗ ρ(w′)`: the rest `w` of the word passes `Y`, then acts on `T`.

* `wordMul X μ μw`: the product of the word `H W` formed with the passage `X` of `W` through `H`:
  `(l, w)(m, u) = ∑ X_{(m′, b), (w, m)} μ(l m′) ⊗ μw(b u)`;
* `wordSlice_mul`: **the action respects this product**, when the slices respect `μ`, `ρ` respects `μw`, the
  slices are natural for the passage of the word through `Y` with the line `X`, and the product `μw` passes `Y`;
* `wordSlice_unit`: **the unit acts as the identity**, when the unit of the word passes `Y`.

Paper: Lemma 15.75 (T2e); the proof, *the algebra of a string*.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {Y H W T : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] [Fintype W] [DecidableEq W]
  [Fintype T] [DecidableEq T]

/-- **The action of a coordinate `(l, w)` of the word `H W` on `Y ⊗ T`**: `∑_{w′} B_l (Pw)_{w′ w} ⊗ ρ(w′)`. -/
def wordSlice (B : H → Matrix Y Y ℂ) (Pw : Matrix (Y × W) (W × Y) ℂ) (ρ : W → Matrix T T ℂ) (h : H × W) :
    Matrix (Y × T) (Y × T) ℂ :=
  ∑ w', (B h.1 * passageBlock Pw w' h.2) ⊗ₖ ρ w'

/-- **The product of the word `H W` formed with the passage `X` of `W` through `H`**. -/
def wordMul (X : Matrix (H × W) (W × H) ℂ) (μ : Matrix H (H × H) ℂ) (μw : Matrix W (W × W) ℂ) :
    Matrix (H × W) ((H × W) × (H × W)) ℂ :=
  fun j p => ∑ b, ∑ m', X (m', b) (p.1.2, p.2.1) * μ j.1 (p.1.1, m') * μw j.2 (b, p.2.2)

/-- Exchange two pairs of summations. -/
theorem word_sum_swap22 {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Move the innermost of four summations outside. -/
theorem sum_rot {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d :=
  calc _ = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [DecidableEq W] [DecidableEq T] in
theorem wordSlice_mul (B : H → Matrix Y Y ℂ) (Pw : Matrix (Y × W) (W × Y) ℂ) (ρ : W → Matrix T T ℂ)
    (X : Matrix (H × W) (W × H) ℂ) (μ : Matrix H (H × H) ℂ) (μw : Matrix W (W × W) ℂ)
    (hB : ∀ t l, B t * B l = ∑ j, μ j (t, l) • B j) (hρ : ∀ t l, ρ t * ρ l = ∑ j, μw j (t, l) • ρ j)
    (hnat : PassReaderNatural Pw X B)
    (hP : ∀ t b u, ∑ w₁, ∑ u₁, μw t (w₁, u₁) • (passageBlock Pw w₁ b * passageBlock Pw u₁ u) =
      ∑ s, μw s (b, u) • passageBlock Pw t s)
    (t l : H × W) :
    wordSlice B Pw ρ t * wordSlice B Pw ρ l = ∑ j, wordMul X μ μw j (t, l) • wordSlice B Pw ρ j := by
  obtain ⟨l₁, w⟩ := t
  obtain ⟨m, u⟩ := l
  have e : ∀ w₁ u₁, B l₁ * passageBlock Pw w₁ w * (B m * passageBlock Pw u₁ u) =
      ∑ b, ∑ m', passageBlock X b w m' m • (B l₁ * B m' * (passageBlock Pw w₁ b * passageBlock Pw u₁ u)) := by
    intro w₁ u₁
    rw [show B l₁ * passageBlock Pw w₁ w * (B m * passageBlock Pw u₁ u) =
      B l₁ * (passageBlock Pw w₁ w * B m) * passageBlock Pw u₁ u by simp only [Matrix.mul_assoc], hnat w₁ w m]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have A : wordSlice B Pw ρ (l₁, w) * wordSlice B Pw ρ (m, u) =
      ∑ w₁, ∑ u₁, ∑ b, ∑ m', passageBlock X b w m' m •
        ((B l₁ * B m' * (passageBlock Pw w₁ b * passageBlock Pw u₁ u)) ⊗ₖ (ρ w₁ * ρ u₁)) := by
    simp only [wordSlice, Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul, e, sum_kronecker',
      Matrix.smul_kronecker]
    exact Finset.sum_comm
  have C : ∀ b m' w₁ u₁, passageBlock X b w m' m •
        ((B l₁ * B m' * (passageBlock Pw w₁ b * passageBlock Pw u₁ u)) ⊗ₖ (ρ w₁ * ρ u₁)) =
      ∑ j, ∑ t, (passageBlock X b w m' m * μ j (l₁, m') * μw t (w₁, u₁)) •
        ((B j * (passageBlock Pw w₁ b * passageBlock Pw u₁ u)) ⊗ₖ ρ t) := by
    intro b m' w₁ u₁
    simp only [hB, hρ, Matrix.sum_mul, Matrix.smul_mul, kronecker_sum', sum_kronecker', Matrix.smul_kronecker,
      Matrix.kronecker_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by congr 1; ring
  have D : ∀ b m' j t, ∑ w₁, ∑ u₁, (passageBlock X b w m' m * μ j (l₁, m') * μw t (w₁, u₁)) •
        ((B j * (passageBlock Pw w₁ b * passageBlock Pw u₁ u)) ⊗ₖ ρ t) =
      ∑ s, (passageBlock X b w m' m * μ j (l₁, m') * μw s (b, u)) •
        ((B j * passageBlock Pw t s) ⊗ₖ ρ t) := by
    intro b m' j t
    have h := congrArg (fun Z => (passageBlock X b w m' m * μ j (l₁, m')) • ((B j * Z) ⊗ₖ ρ t)) (hP t b u)
    simp only [Matrix.mul_sum, Matrix.mul_smul, sum_kronecker', Matrix.smul_kronecker, Finset.smul_sum,
      smul_smul] at h
    exact h
  rw [A, word_sum_swap22]
  simp only [C]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m' _ => word_sum_swap22 _]
  simp only [D]
  simp only [wordMul, wordSlice, Fintype.sum_prod_type, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [word_sum_swap22]
  exact Finset.sum_congr rfl fun j _ => sum_rot _

/-- **The unit of the word acts as the identity**, when the unit `uw` of the rest of the word passes `Y`. -/
theorem wordSlice_unit (B : H → Matrix Y Y ℂ) (Pw : Matrix (Y × W) (W × Y) ℂ) (ρ : W → Matrix T T ℂ)
    (u : H → ℂ) (uw : W → ℂ) (hu : ∑ l, u l • B l = 1) (huw : ∑ w, uw w • ρ w = 1)
    (hPu : ∀ w', ∑ w, uw w • passageBlock Pw w' w = uw w' • 1) :
    ∑ h, (u h.1 * uw h.2) • wordSlice B Pw ρ h = 1 := by
  calc _ = ∑ w', ∑ l, ∑ w, (u l * uw w) • ((B l * passageBlock Pw w' w) ⊗ₖ ρ w') := by
        simp only [wordSlice, Fintype.sum_prod_type, Finset.smul_sum]
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ w', ((∑ l, u l • B l) * (∑ w, uw w • passageBlock Pw w' w)) ⊗ₖ ρ w' := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, sum_kronecker',
          Matrix.smul_kronecker, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    _ = ∑ w', (uw w' • (1 : Matrix Y Y ℂ)) ⊗ₖ ρ w' := by simp only [hu, hPu, Matrix.one_mul]
    _ = 1 := by
        simp only [Matrix.smul_kronecker, ← Matrix.kronecker_smul, ← kronecker_sum', huw,
          Matrix.one_kronecker_one]

end SymPlGH.Paper.Section15Steps
