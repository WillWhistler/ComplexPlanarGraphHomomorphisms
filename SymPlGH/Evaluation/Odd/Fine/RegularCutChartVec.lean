module

public import SymPlGH.Evaluation.Odd.Fine.RegularCutChart

/-!
# A chart of the host from its realization in the pair of a wire (Lemma 15.16)

Section 15 (`C:= S Sᵛ = e F_A(V) F_A(V)ᵛ e`, with the product contracting the adjacent
`Sᵛ S` by `m^(-1/2) ev`), Lemma 15.16.

A vector of the pair `V ⊗ Vᵛ` of a wire `ℂ^Y` is an operator of the wire (`pairVecOp`, `v ↦ (v(i, j))_(i j)`), and the
inner product of the pair is the trace form of the operators (`trace_pairVecOp_mul`). A realization `G` of the host in
the pair, isometric up to `c` (`Gᴴ G = c`), carrying the product to the composition scaled by `s` and the unit to `t`
times a projection `V Vᴴ` with `s t = 1` (the text's `m^(-1/2)` and `m^(1/2)`), gives the chart `a ↦ s G(a)` into the
operators of the cut, compressed by `V` (`WireChart.ofPair`), with the scale `|s|² c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section PairOp

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A vector of the pair `V ⊗ Vᵛ` as an operator of the wire**: `v ↦ (v(i, j))_(i j)`. -/
def pairVecOp : Matrix (Y × Y) Unit ℂ →ₗ[ℂ] Matrix Y Y ℂ where
  toFun v := Matrix.of fun i j => v (i, j) ()
  map_add' v w := by ext i j; rfl
  map_smul' t v := by ext i j; rfl

/-- The entry of the operator of a pair vector `v` at `(i, j)` is `v (i, j)`. -/
theorem pairVecOp_apply (v : Matrix (Y × Y) Unit ℂ) (i j : Y) : pairVecOp v i j = v (i, j) () := rfl

/-- **The inner product of the pair is the trace form of the operators.** -/
theorem trace_pairVecOp_mul (v w : Matrix (Y × Y) Unit ℂ) :
    ((pairVecOp v)ᴴ * pairVecOp w).trace = (vᴴ * w) () () := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, pairVecOp_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

end PairOp

namespace WireChart

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {Y κ : Type} [Fintype Y] [DecidableEq Y] [Fintype κ] [DecidableEq κ]

/-- The scaled realization as a linear map into the operators of the wire. -/
def pairMap (G : Matrix (Y × Y) X ℂ) (s : ℂ) : Matrix X Unit ℂ →ₗ[ℂ] Matrix Y Y ℂ where
  toFun a := s • pairVecOp (G * a)
  map_add' a b := by rw [Matrix.mul_add, map_add, smul_add]
  map_smul' t a := by rw [Matrix.mul_smul, map_smul, smul_comm, RingHom.id_apply]

/-- The pair map of `a` is `s` times the operator of `G a`. -/
theorem pairMap_apply (G : Matrix (Y × Y) X ℂ) (s : ℂ) (a : Matrix X Unit ℂ) :
    pairMap G s a = s • pairVecOp (G * a) := rfl

/-- **The chart of the host from its realization in the pair of the wire** (Lemma 15.16): a realization
isometric up to `c`, carrying the product to `s` times the composition and the unit to `t V Vᴴ` with `s t = 1`, read on
the cut `V` of the wire. -/
def ofPair (laws : SpecialDaggerFrobeniusMatrix m η 1) (G : Matrix (Y × Y) X ℂ) (s t : ℂ) (c : ℝ)
    (V : Matrix Y κ ℂ) (hV : Vᴴ * V = 1) (hiso : Gᴴ * G = (c : ℂ) • 1)
    (hmul : ∀ a b : Matrix X Unit ℂ,
      pairVecOp (G * (frobeniusLeftAction m a * b)) = s • (pairVecOp (G * a) * pairVecOp (G * b)))
    (hunit : pairVecOp (G * η) = t • (V * Vᴴ)) (hst : s * t = 1) : WireChart m η κ :=
  compress laws (pairMap G s) V hV
    (by rw [pairMap_apply, hunit, smul_smul, hst, one_smul])
    (fun a b => by
      rw [pairMap_apply, pairMap_apply, pairMap_apply, hmul, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul])
    (((starRingEnd ℂ) s * s).re * c)
    (fun a b => by
      have hre : ((((starRingEnd ℂ) s * s).re : ℝ) : ℂ) = (starRingEnd ℂ) s * s := by
        rw [mul_comm, Complex.mul_conj]
        simp
      have hG : ((G * a)ᴴ * (G * b)) () () = (c : ℂ) * (aᴴ * b) () () := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, hiso, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      rw [pairMap_apply, pairMap_apply, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        trace_smul, trace_pairVecOp_mul, hG, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul, hre, Complex.star_def]
      ring)

/-- The chart built from a pair realization sends `a` to the compression of the pair map of `a`. -/
theorem ofPair_χ (laws : SpecialDaggerFrobeniusMatrix m η 1) (G : Matrix (Y × Y) X ℂ) (s t : ℂ) (c : ℝ)
    (V : Matrix Y κ ℂ) (hV hiso hmul hunit hst) (a : Matrix X Unit ℂ) :
    (ofPair laws G s t c V hV hiso hmul hunit hst).χ a = Vᴴ * (s • pairVecOp (G * a)) * V := rfl

end WireChart

end SymPlGH.Evaluation.Odd.Fine
