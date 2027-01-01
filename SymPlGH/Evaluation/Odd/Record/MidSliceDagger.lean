module

public import SymPlGH.Evaluation.Odd.Record.MidActSliceEntries

/-!
# The slice of a middle action on a cup-weighted moved state (Section 15)

Lemmas 13.19 and 13.28 and Section 15.

Let `θ_c = Σ_y (Σ_x emb(x, y) c₀ Σ_s mid_(s, x₂) (blk_(x₁ s)† ⊗ 1)) (B_(y c) ⊗ 1)` be the slices of an action, the
action in the middle at the pin `s` cut to the pin `t` by `SL t`, the adjoint blocks `B(z', z)†` bent by the cup
being the blocks (`Σ_z' cup(z', k) B(z', z)† = Σ_c cup(z, c) B(k, c)`) and the adjoint slices the cup-weighted slices
(`θ_z† = Σ_c cup(z, c) θ_c`). Then the action in the middle at `t` read on the state with the weights
`r cup(z', h') emb((t', w), h')`, moved by the adjoint pin blocks and the adjoint blocks, is `(r / c₀) SL_t θ_z†`
(`midSlice_cup_dagger`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

/-- **The slice of a middle action on a cup-weighted moved state is the adjoint slice of the
action** (Lemmas 13.19 and 13.28 and Section 15). -/
theorem midSlice_cup_dagger {Pt Wc Hc Y₁ Y₂ : Type} [Fintype Pt] [DecidableEq Pt] [Fintype Wc] [Fintype Hc]
    [DecidableEq Hc] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (mid : Pt → Wc → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (blk : Pt → Pt → Matrix Y₁ Y₁ ℂ) (emb : Matrix (Pt × Wc) Hc ℂ)
    (SL : Pt → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (t : Pt)
    (hSL : ∀ s w, SL t * mid s w = if s = t then mid t w else 0) (cup : Hc → Hc → ℂ)
    (B : Hc → Hc → Matrix Y₁ Y₁ ℂ)
    (hB : ∀ z k, ∑ z', cup z' k • (B z' z)ᴴ = ∑ c, cup z c • B k c)
    (θ : Hc → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hθ : ∀ c, θ c = ∑ y, (∑ x, emb x y • (c₀ • ∑ s, mid s x.2 * ((blk x.1 s)ᴴ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))) *
      (B y c ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))
    (z : Hc) (hdag : (θ z)ᴴ = ∑ c, cup z c • θ c) (r : ℂ) :
    ∑ t', ∑ w, ∑ p : Hc × Hc, (r * cup p.1 p.2 * emb (t', w) p.2) •
        (mid t w * (((blk t' t)ᴴ * (B p.1 z)ᴴ) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      (r / c₀) • (SL t * (θ z)ᴴ) := by
  have hBY : ∀ x, ∑ p : Hc × Hc, (r * cup p.1 p.2 * emb x p.2) • (B p.1 z)ᴴ =
      ∑ y, emb x y • ∑ c, (r * cup z c) • B y c := by
    intro x
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e2 : ∑ z', (r * cup z' y * emb x y) • (B z' z)ᴴ = (r * emb x y) • ∑ z', cup z' y • (B z' z)ᴴ := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun z' _ => by rw [smul_smul]; congr 1; ring
    rw [e2, hB z y, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [smul_smul, smul_smul]; congr 1; ring
  have hm := midSlice_match (K := Hc × Hc) mid blk emb (fun y => ∑ c, (r * cup z c) • B y c) SL t hSL
    (fun x (p : Hc × Hc) => r * cup p.1 p.2 * emb x p.2) (fun t' => (blk t' t)ᴴ) (fun p : Hc × Hc => (B p.1 z)ᴴ)
    (fun _ => rfl) hBY
  refine hm.trans ?_
  rw [← Matrix.mul_smul]
  congr 1
  rw [hdag]
  simp only [hθ, Finset.smul_sum, smul_smul]
  have hk : ∀ (y : Hc) (M : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ),
      M * ((∑ c, (r * cup z c) • B y c) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) =
        ∑ c, (r * cup z c) • (M * (B y c ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) := by
    intro y M
    have e : (∑ c, (r * cup z c) • B y c) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) =
        ∑ c, (r * cup z c) • (B y c ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
      ext a b
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
        mul_assoc]
    rw [e, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Matrix.mul_smul _ _ _
  simp only [hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
  have e3 : ∑ x, ∑ s, (emb x y * c₀) • (mid s x.2 * ((blk x.1 s)ᴴ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      c₀ • ∑ x, ∑ s, emb x y • (mid s x.2 * ((blk x.1 s)ᴴ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_smul, mul_comm]
  rw [e3, Matrix.smul_mul, smul_smul]
  congr 1
  field_simp

/-- **Slices read along a unitary**: if the slices are `Σ_y (Σ_x emb(x, y) c₀ u† B_x u) S_(y c)` and `u` carries `S` to
`T`, then `u ρ_c u† = Σ_y (Σ_x emb(x, y) c₀ B_x) T_(y c)`. -/
theorem conj_slices {n ι Hc : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype Hc] (u : Matrix n n ℂ)
    (hu1 : u * uᴴ = 1) (hu2 : uᴴ * u = 1) (ρ : Hc → Matrix n n ℂ) (B : ι → Matrix n n ℂ) (emb : ι → Hc → ℂ)
    (S T : Hc → Hc → Matrix n n ℂ) (hS : ∀ y c, u * S y c * uᴴ = T y c) (c₀ : ℂ)
    (hρ : ∀ c, ρ c = ∑ y, (∑ x, emb x y • (c₀ • (uᴴ * B x * u))) * S y c) (c : Hc) :
    u * ρ c * uᴴ = ∑ y, (∑ x, emb x y • (c₀ • B x)) * T y c := by
  rw [hρ c, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hS y c]
  have hB : u * (∑ x, emb x y • (c₀ • (uᴴ * B x * u))) * uᴴ = ∑ x, emb x y • (c₀ • B x) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu1, Matrix.one_mul, Matrix.mul_assoc, hu1, Matrix.mul_one]
  rw [← hB]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc uᴴ u, hu2, Matrix.one_mul]

/-- **The adjoint slices read along a unitary are the cup-weighted slices read along it.** -/
theorem conj_dagger {n Hc : Type} [Fintype n] [DecidableEq n] [Fintype Hc] (u : Matrix n n ℂ)
    (ρ : Hc → Matrix n n ℂ) (cup : Hc → Hc → ℂ) (z : Hc) (hdag : (ρ z)ᴴ = ∑ c, cup z c • ρ c) :
    (u * ρ z * uᴴ)ᴴ = ∑ c, cup z c • (u * ρ c * uᴴ) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdag,
    ← Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **A cut read along a unitary times an adjoint slice, conjugated back.** -/
theorem conj_cut_adj {n : Type} [Fintype n] [DecidableEq n] (u A B C : Matrix n n ℂ) (hu : u * uᴴ = 1)
    (hB : B = uᴴ * A * u) : u * (B * Cᴴ) * uᴴ = A * (u * C * uᴴ)ᴴ := by
  rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc u uᴴ, hu, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Record
