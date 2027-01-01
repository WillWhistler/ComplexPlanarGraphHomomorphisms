module

public import SymPlGH.Evaluation.Odd.Record.Words
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The entries of a slice of a middle action (Section 15)

Section 15.

The product of a reading `P` of a pair of legs with the sum of the Kronecker forms `B_i ⊗ (E_i ⊗ 1)` of a state `E_i`
inserted in the middle beside a move `B_i` on the first letter has the entries
`Σ_i Σ_(a, w) P(r, (a, w, c₂)) B_i(a, c₁) E_i(w)` (`mid_mul_sum_apply`): the reading of the legs with the middle
coordinate `w` read on the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

/-- **The entries of the product of a reading of legs with a state inserted in the middle beside moves**: the reading
of the legs with the middle coordinate read on the state. -/
theorem mid_mul_sum_apply {Rw C Cc D M Wm V C2 U : Type} [Fintype C] [Fintype D] [Fintype M] [Fintype Wm]
    [Fintype V] [DecidableEq V] [Fintype U] {ι : Type} [Fintype ι] (φ : C ≃ D × M) (ψ : M ≃ Wm × V)
    (colE : Cc ≃ D × C2) (χ : C2 ≃ U × V) (P : Matrix Rw C ℂ) (B : ι → Matrix D D ℂ) (Ec : ι → Matrix Wm U ℂ)
    (r : Rw) (c : Cc) :
    (P * ∑ i, (B i ⊗ₖ (Ec i ⊗ₖ (1 : Matrix V V ℂ)).submatrix ψ χ).submatrix φ colE) r c =
      ∑ i, ∑ a, ∑ w, P r (φ.symm (a, ψ.symm (w, (χ (colE c).2).2))) * B i a (colE c).1 *
        Ec i w (χ (colE c).2).1 := by
  rw [Matrix.mul_apply, ← ((Equiv.prodCongr (Equiv.refl D) ψ.symm).trans φ.symm).sum_comp]
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Finset.mul_sum, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    id_eq, Equiv.apply_symm_apply]
  have e : ∀ (a : D) (w : Wm), (∑ v : V, ∑ i, P r (φ.symm (a, ψ.symm (w, v))) *
      (B i a (colE c).1 * (Ec i w (χ (colE c).2).1 * if v = (χ (colE c).2).2 then 1 else 0))) =
      ∑ i, P r (φ.symm (a, ψ.symm (w, (χ (colE c).2).2))) * B i a (colE c).1 * Ec i w (χ (colE c).2).1 := by
    intro a w
    rw [Finset.sum_eq_single (χ (colE c).2).2 (fun v _ hv => by simp [hv])
      (fun hn => absurd (Finset.mem_univ _) hn)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_true, mul_one, mul_assoc]
  simp only [e]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun w _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- A sum beside the identity is the sum of the terms beside the identity. -/
private theorem sum_kron_one {ι A B : Type} [Fintype ι] [DecidableEq B] (f : ι → Matrix A A ℂ) :
    (∑ k, f k) ⊗ₖ (1 : Matrix B B ℂ) = ∑ k, f k ⊗ₖ (1 : Matrix B B ℂ) := by
  ext a b
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- **The matching of a slice of a middle action with the slice of a pin-moved action** (Lemma 15.17): let `mid s w`
be the action in the middle at the pin `s` and the middle coordinate `w`, cut to the pin `t` by `SL t`
(`SL t · mid s w = [s = t] mid t w`), and let the pins move through the first letter by the adjoint blocks
`BF t' = (blk t' t)†` and the points of the code, weighted by the state `κρ`, by the points of the opening passed
through the first letter (`Σ_k κρ(x, k) BY k = Σ_y emb(x, y) S y`). Then the reading
`Σ_(t', w, k) κρ((t', w), k) mid t w ((BF t' BY k) ⊗ 1)` of the legs on the moved state is the slice at `t` of the
passed partition `Σ_y (Σ_x emb(x, y) Σ_s mid s x₂ (blk x₁ s† ⊗ 1)) (S y ⊗ 1)` of the pin-moved action. -/
theorem midSlice_match {Pt Wc Hc K Y₁ Y₂ : Type} [Fintype Pt] [DecidableEq Pt] [Fintype Wc] [Fintype Hc]
    [Fintype K] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (mid : Pt → Wc → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (blk : Pt → Pt → Matrix Y₁ Y₁ ℂ) (emb : Matrix (Pt × Wc) Hc ℂ)
    (S : Hc → Matrix Y₁ Y₁ ℂ) (SL : Pt → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (t : Pt)
    (hSL : ∀ s w, SL t * mid s w = if s = t then mid t w else 0) (κρ : Pt × Wc → K → ℂ)
    (BF : Pt → Matrix Y₁ Y₁ ℂ) (BY : K → Matrix Y₁ Y₁ ℂ) (hBF : ∀ t', BF t' = (blk t' t)ᴴ)
    (hBY : ∀ x, ∑ k, κρ x k • BY k = ∑ y, emb x y • S y) :
    ∑ t', ∑ w, ∑ k, κρ (t', w) k • (mid t w * ((BF t' * BY k) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      SL t * ∑ y, (∑ x, emb x y • ∑ s, mid s x.2 * ((blk x.1 s)ᴴ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) *
        (S y ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
  have hR : ∀ y, SL t * ((∑ x, emb x y • ∑ s, mid s x.2 * ((blk x.1 s)ᴴ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) *
      (S y ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      ∑ x, emb x y • (mid t x.2 * (((blk x.1 t)ᴴ * S y) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) := by
    intro y
    rw [← Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    rw [Finset.sum_eq_single t (fun s _ hs => by
      rw [← Matrix.mul_assoc, hSL]
      simp only [hs, ite_false, Matrix.zero_mul]) (fun hn => absurd (Finset.mem_univ _) hn)]
    rw [← Matrix.mul_assoc, hSL]
    simp only [ite_true]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [Matrix.mul_sum]
  simp only [hR]
  conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w _ => ?_
  have h1 : ∑ k, κρ (t', w) k • (mid t w * ((BF t' * BY k) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      mid t w * (((blk t' t)ᴴ * ∑ k, κρ (t', w) k • BY k) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
    rw [Matrix.mul_sum, sum_kron_one, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_kronecker, Matrix.mul_smul, hBF]
  rw [h1, hBY, Matrix.mul_sum, sum_kron_one, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_kronecker, Matrix.mul_smul]

end SymPlGH.Evaluation.Odd.Record
