module

public import SymPlGH.Evaluation.Odd.Chains.BalancedIso
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Evaluation.Odd.Chains.BimPositions

@[expose] public section

attribute [local simp] Function.swap

/-!
# The traces of balanced products of maps of bimodules (Lemmas 15.16 and 15.17)

See Lemma 15.16 and its proof (`W` is free of rank `q` on each side over `K`, and its right `K`-multiplicity at
a block of size `d_α` is `a d_α`; the unscaled contraction is the partial trace of `p` on `W`; the same holds over
`K⁺`, so the right `K⁺`-multiplicities of `M` are `a d_α`) and Lemma 15.17 (the squared norm of the unit is the
dimension, as these identities multiply).

In the bimodules over the reference `K` with its Frobenius normalization `(b_i, τ)`, the balanced product of two
endomorphisms is the compression of their Kronecker product to the range of the balancing projection
`Π = ∑ r_M(b_i) ⊗ l_N(b_i)` (`BimCat.tmat`), so its trace is a sum over the orthonormal basis of the reference of the
products of the twisted traces of the two factors:

* `trace_tmat`: `Tr (f ⊗ g) = ∑_i Tr(f r_M(b_i)) Tr(g l_N(b_i))` (at `f = g = 1`, the dimension of the balanced product,
  `RefBimodule.trace_balancing`);
* `trace_whiskerLeft`: for `M` of right trace `a τ` (free of rank `a` on the right), `Tr (1_M ⊗ h) = a Tr h`;
* `trace_whiskerRight`: for `N` of left trace `q τ(z ·)` (the left cut of a bimodule free of rank `q` by a central
  `z`), `Tr (g ⊗ 1_N) = q Tr (g r_M(z))`;
* `trace_cut_of_range`: for an isometry `j` onto the left cut `z Z` by a central `z`, `Tr (j f j^*) = Tr (f l_Z(z))`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The trace of the balanced product of two endomorphisms** is the sum over the orthonormal basis of the
reference of the products of their twisted traces. -/
theorem trace_tmat {M N : BimCat F} (f : M ⟶ M) (g : N ⟶ N) :
    (tmat (mat f) (mat g)).trace =
      ∑ i, (mat f * M.bim.right (op (F.b i))).trace * (mat g * N.bim.left (F.b i)).trace := by
  unfold tmat
  rw [Matrix.trace_mul_cycle, (bc M N).range]
  change ((∑ i, M.bim.right (op (F.b i)) ⊗ₖ N.bim.left (F.b i)) * (mat f ⊗ₖ mat g)).trace = _
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_kronecker_mul, Matrix.trace_kronecker, Matrix.trace_mul_comm (M.bim.right _),
    Matrix.trace_mul_comm (N.bim.left _)]

/-- The unit of the reference expanded on its basis: `∑ τ(b_i) b_i = 1`. -/
theorem sum_tau_smul_b : ∑ i, F.τ (F.b i) • F.b i = 1 := by
  have h := F.expand 1
  simpa only [mul_one] using h

/-- A central element expanded on the basis: `∑ τ(z b_i) b_i = z`. -/
theorem sum_tau_mul_smul_b (z : K) : ∑ i, F.τ (z * F.b i) • F.b i = z := by
  have h := F.expand z
  calc ∑ i, F.τ (z * F.b i) • F.b i = ∑ i, F.τ (F.b i * z) • F.b i :=
        Finset.sum_congr rfl fun i _ => by rw [F.trace_comm]
    _ = z := h

/-- **The trace of `1_M ⊗ h` for `M` free of rank `a` on the right** is `a Tr h`. -/
theorem trace_whiskerLeft (M : BimCat F) {N : BimCat F} (h : N ⟶ N) {a : ℂ}
    (hM : ∀ x, (M.bim.right (op x)).trace = a * F.τ x) : (mat (M ◁ h)).trace = a * (mat h).trace := by
  change (tmat (mat (𝟙 M)) (mat h)).trace = _
  rw [trace_tmat, mat_id]
  simp only [Matrix.one_mul, hM]
  calc ∑ i, a * F.τ (F.b i) * (mat h * N.bim.left (F.b i)).trace
      = a * (mat h * N.bim.left (∑ i, F.τ (F.b i) • F.b i)).trace := by
        rw [map_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
    _ = a * (mat h).trace := by rw [sum_tau_smul_b, map_one, Matrix.mul_one]

/-- **The trace of `g ⊗ 1_N` for `N` of left trace `q τ(z ·)`** is `q Tr (g r_M(z))`. -/
theorem trace_whiskerRight {M : BimCat F} (g : M ⟶ M) (N : BimCat F) {q : ℂ} {z : K}
    (hN : ∀ x, (N.bim.left x).trace = q * F.τ (z * x)) :
    (mat (g ▷ N)).trace = q * (mat g * M.bim.right (op z)).trace := by
  change (tmat (mat g) (mat (𝟙 N))).trace = _
  rw [trace_tmat, mat_id]
  simp only [Matrix.one_mul, hN]
  calc ∑ i, (mat g * M.bim.right (op (F.b i))).trace * (q * F.τ (z * F.b i))
      = q * (mat g * M.bim.right (op (∑ i, F.τ (z * F.b i) • F.b i))).trace := by
        rw [Finset.op_sum, map_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [op_smul, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
    _ = q * (mat g * M.bim.right (op z)).trace := by rw [sum_tau_mul_smul_b]

/-- **The trace of the compression to a cut**: for an isometry `j` onto the left cut of `Z` by a central `z`,
`Tr (j f j^*) = Tr (f l_Z(z))`. -/
theorem trace_cut_of_range {E Z : BimCat F} (j : E ⟶ Z) {z : K} (hz : ∀ a, z * a = a * z)
    (range : adj j ≫ j = unitLeft (centralUnit (F := F) z hz) Z) (f : Z ⟶ Z) :
    (mat (j ≫ f ≫ adj j)).trace = (mat f * Z.bim.left z).trace := by
  have hr : mat j * (mat j)ᴴ = Z.bim.left z := by
    rw [← mat_unitLeft z hz Z, ← range, mat_comp, mat_adj]
  rw [mat_comp, mat_comp, mat_adj, Matrix.trace_mul_comm ((mat j)ᴴ * mat f) (mat j), ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (mat j * (mat j)ᴴ) (mat f), hr]

end SymPlGH.Evaluation.Odd.Chains.BimCat
