module

public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize

/-!
# Partial traces of maps realized along a column chain (Section 15)

Lemma 15.17 (the contractions are ordinary positive traces), Lemma 15.17
(the realization of the bundle along the column chain).

The realization of a map of openings along a column chain is blockwise: its block at the carrier labels `z, y` is the
right multiplication by the image under `K` of the value at the unit of the block of the map
(`RefChain.realizeMat_apply`). Hence a relation between a partial sum of blocks of one map and the adjoint of a block
of another (the trace law of a product and a unit) is carried by the realization (`RefChain.realizeMat_ptrace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}

namespace RefChain

variable (C : RefChain R m' η')
variable {Y Z V T : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype V] [DecidableEq V]
  [Fintype T]

/-- **The realization is blockwise**: its entry at `(r, z), (r'', y)` is the right multiplication by `K` of the value
at the unit of the block of the map at `z, y`. -/
theorem realizeMat_apply (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) (r r'' : Fin k') (z : Z) (y : Y) :
    C.realizeMat f (r, z) (r'', y) = frobRight m' (C.K * fcol R.unitCol f z y) r r'' := by
  unfold realizeMat indMat
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun z' _ => by simp; intro _ h; exact absurd h hb)
      (by simp),
    Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **The realization is linear in scalars.** -/
theorem realizeMat_smul (c : ℂ) (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) :
    C.realizeMat (c • f) = c • C.realizeMat f := by
  ext ⟨r, z⟩ ⟨r'', y⟩
  rw [Matrix.smul_apply, C.realizeMat_apply, C.realizeMat_apply]
  simp only [frobRight, fcol, blockAt, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The right Frobenius action is additive over finite sums. -/
theorem frobRight_sum (b : T → Matrix (Fin k') Unit ℂ) :
    frobRight m' (∑ t, b t) = ∑ t, frobRight m' (b t) := by
  ext i j
  simp only [frobRight, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The realization carries the trace law**: if a partial sum of the blocks of `f` along `t ↦ (ψ t, φ x t)` is the
adjoint of the block of `g` at `x`, the same holds for the realizations. -/
theorem realizeMat_ptrace {W₀ : Type} [Fintype W₀] [DecidableEq W₀] (f : Matrix (Fin k × Z) (Fin k × Y) ℂ)
    {g : Matrix (Fin k × V) (Fin k × W₀) ℂ} (hg : LeftLin (F.compMulOf sort R.ι) g) (w₀ : W₀) (ψ : T → Z)
    (φ : V → T → Y) (h : ∀ x i j, ∑ t, f (i, ψ t) (j, φ x t) = Star.star (g (j, x) (i, w₀))) (x : V)
    (r r'' : Fin k') :
    ∑ t, C.realizeMat f (r, ψ t) (r'', φ x t) = Star.star (C.realizeMat g (r'', x) (r, w₀)) := by
  set G : Matrix (Fin k × Unit) (Fin k × Unit) ℂ := Matrix.of fun p q => g (p.1, x) (q.1, w₀) with hG
  have hGl : LeftLin (F.compMulOf sort R.ι) G := by
    intro a
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    have := congrFun (congrFun (blockAt_comm hg x w₀ a) i) j
    simpa [G, Matrix.mul_apply, blockAt, Fintype.sum_prod_type, kroneckerMap_apply] using this
  have hc := congrFun (congrFun (C.realizeMat_conjTranspose hGl) (r, ())) (r'', ())
  rw [C.realizeMat_apply, Matrix.conjTranspose_apply, C.realizeMat_apply] at hc
  have hb : ∑ t, blockAt f (ψ t) (φ x t) = blockAt Gᴴ () () := by
    ext i j
    simp only [Matrix.sum_apply, blockAt, Matrix.of_apply, Matrix.conjTranspose_apply, G]
    exact h x i j
  have hg' : fcol R.unitCol G () () = fcol R.unitCol g x w₀ := rfl
  simp only [C.realizeMat_apply]
  rw [← hg', ← hc]
  have e : ∑ t, frobRight m' (C.K * fcol R.unitCol f (ψ t) (φ x t)) = frobRight m' (C.K * fcol R.unitCol Gᴴ () ()) := by
    rw [← frobRight_sum, ← Matrix.mul_sum]
    simp only [fcol, ← Matrix.sum_mul, hb]
  have := congrFun (congrFun e r) r''
  rw [Matrix.sum_apply] at this
  exact this
