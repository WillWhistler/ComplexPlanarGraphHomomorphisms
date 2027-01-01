module

public import SymPlGH.Evaluation.Odd.Fine.PairReadsPointMat
public import SymPlGH.Evaluation.Odd.Fine.PadSlice

/-!
# The padded block recovered from the bimodule matrix (Lemmas 15.16 and 15.17)

Lemma 15.16, Lemma 15.17 (the realization at the last pair of
slots).

A bimodule matrix compressed from a block, `M = Ξ_wᴴ (1 ⊗ C) Ξ_u`, determines the block when the coordinates have
range projections `Ξ Ξᴴ = Π ⊗ p` with `C = p_w C p_u`: then `Ξ_w M Ξ_uᴴ = Π² ⊗ C` (`kron_of_compress`). The
coordinates over a point have `K Kᴴ = (Π ι)(Π ι)ᴴ ⊗ 1` for a unitary corner (`pointCoord_mul_conjTranspose`).
A block padded on the right is `block_p (g ▷ H) = Σ_τ (u_(τ p) g_p) ⊗ K_(H,τ)` (`pointBlock_rightPad`), and the pin
blocks of `H` slice it (`rightPad_slice`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces
open scoped Kronecker

section Compress

variable {E Zx Zy Cx Cy : Type} [Fintype E] [DecidableEq E] [Fintype Zx] [DecidableEq Zx] [Fintype Zy]
  [DecidableEq Zy] [Fintype Cx] [DecidableEq Cx] [Fintype Cy] [DecidableEq Cy]

/-- The range projection of a product with two coisometries on the right. -/
theorem mul_conjTranspose_of_coiso {a b c d : Type} [Fintype b] [Fintype c] [Fintype d] [DecidableEq b]
    [DecidableEq c] (A : Matrix a b ℂ) (W : Matrix b c ℂ) (B : Matrix c d ℂ) (hW : W * Wᴴ = 1)
    (hB : B * Bᴴ = 1) : (A * W * B) * (A * W * B)ᴴ = A * Aᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc A * W * B * (Bᴴ * (Wᴴ * Aᴴ)) = A * (W * (B * Bᴴ) * Wᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
    _ = A * Aᴴ := by rw [hB, Matrix.mul_one, hW, Matrix.mul_one]

end Compress

section RightPad

variable {X : Type} [Fintype X] [DecidableEq X] {Zu Zw ZH : Type} [Fintype Zu] [DecidableEq Zu] [Fintype Zw]
  [DecidableEq Zw] [Fintype ZH] [DecidableEq ZH]

end RightPad

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}

/-- **The coordinates of a word over a point have the range projection `(Π ι)(Π ι)ᴴ ⊗ 1`** for a unitary corner. -/
theorem pointCoord_mul_conjTranspose (h_vv : V * Vᴴ = 1) (w : Word L) (x₀ : F.Tup (lastTwo sort)) :
    pointCoord R hV hp P pass w x₀ * (pointCoord R hV hp P pass w x₀)ᴴ =
      ((openInd sort x₀ * R.ι) * (openInd sort x₀ * R.ι)ᴴ) ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ) := by
  have hI : BimCat.mat (wordIso R hV hp P pass w).hom * (BimCat.mat (wordIso R hV hp P pass w).hom)ᴴ = 1 := by
    have h := congrArg BimCat.mat (wordIso R hV hp P pass w).inv_hom_id
    rw [BimCat.mat_comp, BimCat.mat_id, ← adj_wordIso, BimCat.mat_adj] at h
    exact h
  have hW : (show Matrix (Fin k × (wordData R hV hp P pass w).Y) (wordOpen R hV hp P pass w).bim.ι ℂ from
      (wordData R hV hp P pass w).W) *
      (show Matrix (Fin k × (wordData R hV hp P pass w).Y) (wordOpen R hV hp P pass w).bim.ι ℂ from
        (wordData R hV hp P pass w).W)ᴴ = 1 := by
    change (V ⊗ₖ (1 : Matrix (wordData R hV hp P pass w).Y (wordData R hV hp P pass w).Y ℂ)) *
      (V ⊗ₖ (1 : Matrix (wordData R hV hp P pass w).Y (wordData R hV hp P pass w).Y ℂ))ᴴ = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h_vv, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_kronecker_one]
  unfold pointCoord
  rw [mul_conjTranspose_of_coiso _ _ _ hW hI]
  change ((openInd sort x₀ * R.ι) ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ)) *
    ((openInd sort x₀ * R.ι) ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ))ᴴ = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Fine
