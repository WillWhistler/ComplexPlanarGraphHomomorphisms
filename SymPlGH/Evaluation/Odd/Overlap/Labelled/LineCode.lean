module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.WordVec
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.ComplexReading
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteFrames
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.SiteBasis

/-!
# The code of a resolution into lines and its copy

See Lemma 15.21.

A resolution of a factor into lines `u_a` (pairwise trace orthogonal, nonzero) gives the
orthonormal vectors `ŵ_a = lineVec u_a / Tr(u_a^* u_a)` of the word `[t, t]`, and the code
projection `Q = ∑ |ŵ_a⟩⟨ŵ_a|` (`codeProj_eq`). The contraction `comp = 1 ⊗ (Tr ∘ m) ⊗ 1` of the
middle legs sends `ŵ_b ⊗ ŵ_c` to `[b = c] ŵ_b` (`comp_w`), so `Δ = (Q ⊗ Q) comp^* Q` is the copy
`ŵ_a ↦ ŵ_a ⊗ ŵ_a` (`copy_mulVec`); all three are actual when `Q` is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open scoped ComplexOrder

variable {S : SiteAlphabet} {t : Fin S.types} {d : ℕ} (u : Fin d → SiteMat S t)

/-- The squared norm `Tr(u_a^* u_a)` of a line generator. -/
def sq (a : Fin d) : ℂ := trace ((u a)ᴴ * u a)

/-- The normalised code vector of a line. -/
def wv (a : Fin d) : WordSiteIdx S [t, t] → ℂ := (sq u a)⁻¹ • lineVec (u a)

/-- The squared norms of the lines are real. -/
theorem star_sq (a : Fin d) : star (sq u a) = sq u a := by
  unfold sq
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The squared norm of a nonzero line is nonzero. -/
theorem sq_ne_zero {a : Fin d} (h : u a ≠ 0) : sq u a ≠ 0 := by
  intro h0
  exact h (trace_conjTranspose_mul_self_eq_zero_iff.mp h0)

/-- `trace (x yᴴ)` is the conjugate of `trace (xᴴ y)`. -/
theorem trace_mul_adj_comm (x y : SiteMat S t) : trace (x * yᴴ) = star (trace (xᴴ * y)) := by
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]

variable (hne : ∀ a, u a ≠ 0) (horth : ∀ a b, a ≠ b → trace ((u a)ᴴ * u b) = 0)
include hne horth

/-- The lines are trace-orthogonal, with `tr (uₐᴴ uₐ)` their squared norm. -/
theorem trace_lines (a b : Fin d) : trace ((u a)ᴴ * u b) = if a = b then sq u a else 0 := by
  split_ifs with h
  · subst h; rfl
  · exact horth a b h

/-- The code vectors are orthonormal. -/
theorem wv_orth (a b : Fin d) : star (wv u a) ⬝ᵥ wv u b = if a = b then 1 else 0 := by
  simp only [wv, lineVec_eq, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dot_vkron, dot_vecOf, dot_vecOf, conjTranspose_conjTranspose, trace_mul_adj_comm, trace_lines u hne horth, star_inv₀, star_sq]
  split_ifs with h
  · subst h
    rw [star_sq]
    have := sq_ne_zero u (hne a)
    field_simp
  · simp

/-- The code vectors of the lines are nonzero. -/
theorem wv_ne_zero (a : Fin d) : wv u a ≠ 0 := by
  intro h
  have := wv_orth u hne horth a a
  rw [h] at this
  simp at this

omit hne horth in
/-- The code projection in the form of `HasLineCode`. -/
def codeProj : SiteMatrix ℂ S [t, t] [t, t] :=
  Matrix.of fun y z => ∑ a, lineVec (u a) y * star (lineVec (u a) z) / trace ((u a)ᴴ * u a) ^ 2

/-- The code projection is the sum of the rank-one maps of the code vectors. -/
theorem codeProj_eq : codeProj u = ∑ a, vecMulVec (wv u a) (star (wv u a)) := by
  ext y z
  simp only [codeProj, Matrix.of_apply, Matrix.sum_apply, vecMulVec_apply, wv, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, star_mul, star_inv₀]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show trace ((u a)ᴴ * u a) = sq u a from rfl, star_sq]
  have := sq_ne_zero u (hne a)
  field_simp

/-- The code projection applied to `v` expands in the code vectors. -/
theorem codeProj_mulVec (v : WordSiteIdx S [t, t] → ℂ) :
    codeProj u *ᵥ v = ∑ a, (star (wv u a) ⬝ᵥ v) • wv u a := by
  rw [codeProj_eq u hne horth, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vecMulVec_mulVec, op_smul_eq_smul]

/-- The composition matrix sends the tensor of the code vectors of `b` and `c` to the code vector
    of `b` when `b = c`, and to `0` otherwise. -/
theorem compM_w (b c : Fin d) :
    compM t *ᵥ vkron (X := [t, t]) (X' := [t, t]) (wv u b) (wv u c) =
      if b = c then wv u b else 0 := by
  unfold wv
  rw [vkron_smul_left, vkron_smul_right, mulVec_smul, mulVec_smul, lineVec_eq, lineVec_eq,
    compM_lines, trace_lines u hne horth]
  split_ifs with h
  · subst h
    rw [← lineVec_eq, smul_smul, smul_smul]
    have := sq_ne_zero u (hne b)
    congr 1
    field_simp
  · rw [zero_smul, smul_zero, smul_zero]

/-- The tensor square of the code projection is the double sum of outer products of Kronecker line
    vectors. -/
theorem kronQ_eq : siteKron (codeProj u) (codeProj u) =
    ∑ b, ∑ c, vecMulVec (vkron (X := [t, t]) (X' := [t, t]) (wv u b) (wv u c))
      (star (vkron (X := [t, t]) (X' := [t, t]) (wv u b) (wv u c))) := by
  apply ext_vkron
  intro p q
  rw [siteKron_mulVec_vkron, codeProj_mulVec u hne horth, codeProj_mulVec u hne horth,
    Matrix.sum_mulVec, vkron_sum_left]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.sum_mulVec, vkron_smul_left, vkron_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [vecMulVec_mulVec, op_smul_eq_smul, dot_vkron, vkron_smul_right, smul_smul]

/-- The copy of the code. -/
def copyM : SiteMatrix ℂ S [t, t] [t, t, t, t] :=
  mulW (B := WordSiteIdx S [t, t]) (mulW (B := WordSiteIdx S [t, t, t, t])
    (siteKron (codeProj u) (codeProj u)) (compM t)ᴴ) (codeProj u)

/-- Pairing a code vector with the code projection of `v` is pairing it with `v`. -/
theorem dot_w_codeProj (b : Fin d) (v : WordSiteIdx S [t, t] → ℂ) :
    star (wv u b) ⬝ᵥ (codeProj u *ᵥ v) = star (wv u b) ⬝ᵥ v := by
  rw [codeProj_mulVec u hne horth, dotProduct_sum, Finset.sum_eq_single b]
  · rw [dotProduct_smul, wv_orth u hne horth, if_true_of' rfl, smul_eq_mul, mul_one]
  · intro a _ hab
    rw [dotProduct_smul, wv_orth u hne horth, if_false_of' (Ne.symm hab), smul_zero]
  · simp

/-- **The copy**: `Δ v = ∑_a ⟨ŵ_a, v⟩ ŵ_a ⊗ ŵ_a`. -/
theorem copy_mulVec (v : WordSiteIdx S [t, t] → ℂ) :
    copyM (u := u) *ᵥ v = ∑ a, (star (wv u a) ⬝ᵥ v) •
      vkron (X := [t, t]) (X' := [t, t]) (wv u a) (wv u a) := by
  rw [copyM, mulW, mulW, ← mulVec_mulVec, ← mulVec_mulVec, kronQ_eq u hne horth, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.sum_mulVec, Finset.sum_eq_single b]
  · rw [vecMulVec_mulVec, op_smul_eq_smul, dot_adj_mulVec, compM_w u hne horth, if_true_of' rfl,
      dot_w_codeProj u hne horth]
  · intro c _ hc
    rw [vecMulVec_mulVec, op_smul_eq_smul, dot_adj_mulVec, compM_w u hne horth,
      if_false_of' (Ne.symm hc), star_zero, zero_dotProduct, zero_smul]
  · simp

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
