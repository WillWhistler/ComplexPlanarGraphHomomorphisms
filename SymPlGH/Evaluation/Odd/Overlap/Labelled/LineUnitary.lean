module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineCode
public import SymPlGH.Evaluation.Odd.Matching.LineResolution
public import Mathlib.Analysis.Matrix.Order

/-!
# The lines of an actual code are spanned by unitaries (Lemma 15.21, first step)

Lemma 15.21 (the controlled operator `m (P_a ⊗ I) m^*` is an
actual positive endomorphism acting at `a` by left multiplication by `b_a b_a^†`; by Lemma 13.1 it is
`Π_a / d` with `Π_a = I`, so `u_a:= d^(1/2) b_a` is unitary: left multiplication by
`u_a` permutes the orthonormal basis up to phases).

The controlled operator is `T = (1 ⊗ m (m ⊗ 1)) (Δ ⊗ 1)` on `[t, t] ++ [t]`, with `Δ` the copy of
the code. It equals `∑_a |ŵ_a⟩⟨ŵ_a| ⊗ L(h_a)` with `h_a = u_a u_a^* / Tr(u_a^* u_a)`
(`ctrl_eq`), so it is positive, and Lemma 13.1 gives `T² = c T`, hence `h_a² = c h_a` for every line.
At the unit line `h = 1/n`, so `c = 1/n`, and `n h_a` is a projection of trace `n`, the identity
(`lines_unitary`).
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

variable {S : SiteAlphabet} {t : Fin S.types}

/-- `m (m ⊗ 1)`: the product of three legs. -/
def mul3 (t : Fin S.types) : SiteMatrix ℂ S [t, t, t] [t] :=
  mulW (B := WordSiteIdx S [t, t]) (siteMul t)
    (siteKron (siteMul t : SiteMatrix ℂ S [t, t] [t]) (1 : SiteMatrix ℂ S [t] [t]))

/-- The triple multiplication acts on Kronecker products of vectorised matrices by multiplying
    them. -/
theorem mul3_apply (a b : SiteMat S t) (x : WordSiteIdx S [t] → ℂ) :
    mul3 t *ᵥ vkron (X := [t, t]) (X' := [t]) (vkron (vecOf a) (vecOf b)) x =
      vecOf (a * b * matOfVec x) := by
  rw [mul3, mulW, ← mulVec_mulVec, siteKron_mulVec_vkron, siteMul_vkron, one_mulVec,
    ← vecOf_matOfVec x, siteMul_vkron, vecOf_matOfVec]

/-- Re-bracketing a Kronecker product of two two-letter vectors and a one-letter vector. -/
theorem reassoc5 (p q : WordSiteIdx S [t, t] → ℂ) (x : WordSiteIdx S [t] → ℂ) :
    vkron (X := [t, t] ++ [t, t]) (X' := [t]) (vkron (X := [t, t]) (X' := [t, t]) p q) x =
      vkron (X := [t, t]) (X' := [t, t] ++ [t]) p (vkron (X := [t, t]) (X' := [t]) q x) := by
  funext ⟨y₁, y₂, y₃, y₄, y₅, ⟨⟩⟩
  change p (y₁, y₂, ()) * q (y₃, y₄, ()) * x (y₅, ()) =
    p (y₁, y₂, ()) * (q (y₃, y₄, ()) * x (y₅, ()))
  ring

/-- The left multiplication matrix commutes with scalar multiplication. -/
theorem Lmat_smul (c : ℂ) (h : SiteMat S t) : Lmat (c • h) = c • Lmat h := by
  ext y z; simp [Lmat]

/-- The inverse of a nonnegative complex number is nonnegative. -/
theorem inv_nonneg_complex {z : ℂ} (hz : 0 ≤ z) : 0 ≤ z⁻¹ := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp hz
  have : z = (z.re : ℂ) := Complex.ext rfl (by simp [h2])
  rw [this, ← Complex.ofReal_inv]
  exact Complex.zero_le_real.mpr (inv_nonneg.mpr h1)

variable {d : ℕ} (u : Fin d → SiteMat S t)

/-- The normalised `u_a u_a^*`. -/
def hh (a : Fin d) : SiteMat S t := (sq u a)⁻¹ • (u a * (u a)ᴴ)

/-- The controlled operator of Lemma 15.21. -/
def ctrl : SiteMatrix ℂ S [t, t, t] [t, t, t] :=
  mulW (B := WordSiteIdx S [t, t, t, t, t])
    (siteKron (1 : SiteMatrix ℂ S [t, t] [t, t]) (mul3 t))
    (siteKron (copyM u) (1 : SiteMatrix ℂ S [t] [t]))

variable (hne : ∀ a, u a ≠ 0) (horth : ∀ a b, a ≠ b → trace ((u a)ᴴ * u b) = 0)
include hne horth

/-- The controlled map acts on Kronecker products by the line-dependent left multiplication. -/
theorem ctrl_apply (v : WordSiteIdx S [t, t] → ℂ) (x : WordSiteIdx S [t] → ℂ) :
    ctrl u *ᵥ vkron (X := [t, t]) (X' := [t]) v x =
      ∑ a, (star (wv u a) ⬝ᵥ v) • vkron (X := [t, t]) (X' := [t]) (wv u a)
        (vecOf (hh u a * matOfVec x)) := by
  rw [ctrl, mulW, ← mulVec_mulVec, siteKron_mulVec_vkron, one_mulVec, copy_mulVec u hne horth,
    vkron_sum_left, mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vkron_smul_left, mulVec_smul, reassoc5, siteKron_mulVec_vkron, one_mulVec]
  congr 1
  congr 1
  rw [wv, lineVec_eq, vkron_smul_left, mulVec_smul, mul3_apply, hh, smul_mul_assoc]
  rfl

/-- The controlled map is the sum over lines of the line projection tensored with the left
    multiplication by `hh u a`. -/
theorem ctrl_eq : ctrl u = ∑ a, siteKron (vecMulVec (wv u a) (star (wv u a))) (Lmat (hh u a)) := by
  refine ext_vkron (X := [t, t]) (X' := [t]) fun v x => ?_
  rw [ctrl_apply u hne horth, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [siteKron_mulVec_vkron, vecMulVec_mulVec, op_smul_eq_smul, vkron_smul_left, Lmat_mulVec]

/-- Each left multiplication by `hh u a` is positive semidefinite. -/
theorem hh_posSemidef (a : Fin d) : (Lmat (hh u a)).PosSemidef := by
  rw [hh, Lmat_smul]
  refine Matrix.PosSemidef.smul ?_ ?_
  · rw [← Lmat_mul, ← Lmat_conjTranspose]
    exact posSemidef_self_mul_conjTranspose _
  · exact inv_nonneg_complex (posSemidef_conjTranspose_mul_self (u a)).trace_nonneg

/-- The controlled map is positive semidefinite. -/
theorem ctrl_posSemidef : (ctrl u).PosSemidef := by
  rw [ctrl_eq u hne horth]
  refine posSemidef_sum _ fun a _ => ?_
  exact ((posSemidef_vecMulVec_self_star (wv u a)).kronecker (hh_posSemidef u hne horth a)).submatrix _

/-- The controlled map sends the Kronecker product of a line vector with `x` to the line vector
    tensored with the left multiplication of `x`. -/
theorem ctrl_w (a : Fin d) (x : WordSiteIdx S [t] → ℂ) :
    ctrl u *ᵥ vkron (X := [t, t]) (X' := [t]) (wv u a) x =
      vkron (X := [t, t]) (X' := [t]) (wv u a) (vecOf (hh u a * matOfVec x)) := by
  rw [ctrl_apply u hne horth, Finset.sum_eq_single a]
  · rw [wv_orth u hne horth, if_true_of' rfl, one_smul]
  · intro b _ hb; rw [wv_orth u hne horth, if_false_of' hb, zero_smul]
  · simp

/-- **The lines of an actual code are spanned by unitaries.** -/
theorem lines_unitary {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) (hQ : codeProj u ∈ CActual C [t, t] [t, t]) {a₀ : Fin d}
    (hunit : u a₀ = 1) (a : Fin d) :
    u a * (u a)ᴴ = (sq u a / (Fintype.card (Fin (S.spin t)) : ℂ)) • 1 := by
  have hM3 : mul3 t ∈ CActual C [t, t, t] [t] :=
    CActual.mul_mem C (CActual.siteMul_mem C t)
      (CActual.kron_mem C (CActual.siteMul_mem C t) (CActual.one_mem C [t]))
  have htrm : trm t ∈ CActual C [t, t] [] :=
    CActual.mul_mem C (CActual.siteTrace_mem C t) (CActual.siteMul_mem C t)
  have hcomp : compM t ∈ CActual C [t, t, t, t] [t, t] :=
    CActual.kron_mem C (CActual.kron_mem C (CActual.one_mem C [t]) htrm) (CActual.one_mem C [t])
  have hQQ : siteKron (codeProj u) (codeProj u) ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.kron_mem C hQ hQ
  have hcopy : copyM u ∈ CActual C [t, t] [t, t, t, t] :=
    CActual.mul_mem C (CActual.mul_mem C hQQ (CActual.adj_mem C hcomp)) hQ
  have hT : ctrl u ∈ CActual C [t, t, t] [t, t, t] :=
    CActual.mul_mem C (CActual.kron_mem C (CActual.one_mem C [t, t]) hM3)
      (CActual.kron_mem C hcopy (CActual.one_mem C [t]))
  obtain ⟨c, p, -, idem, -, hTp⟩ := CActual.r1 C hT (ctrl_posSemidef u hne horth)
  have sqT : ctrl u * ctrl u = (c : ℂ) • ctrl u := by
    rw [hTp, smul_mul_smul_comm, idem, smul_smul]
  -- the block equation `h_b² = c h_b`
  have block : ∀ b, hh u b * hh u b = (c : ℂ) • hh u b := by
    intro b
    have e := congrArg (· *ᵥ vkron (X := [t, t]) (X' := [t]) (wv u b) (vecOf 1)) sqT
    rw [← mulVec_mulVec, ctrl_w u hne horth, ctrl_w u hne horth, smul_mulVec, ctrl_w u hne horth,
      ← vkron_smul_right] at e
    have e2 := vkron_right_inj (wv_ne_zero u hne horth b) e
    rw [matOfVec_vecOf, matOfVec_vecOf, Matrix.mul_one] at e2
    have e3 : vecOf (hh u b * hh u b) = vecOf ((c : ℂ) • hh u b) := by
      rw [e2]; funext y; simp [vecOf]
    exact vecOf_injective e3
  -- the unit line
  have n0 : (Fintype.card (Fin (S.spin t)) : ℂ) ≠ 0 := by
    have := hne a₀
    rw [hunit] at this
    intro h0
    apply this
    have : S.spin t = 0 := by simpa using h0
    ext i; exact absurd i.isLt (by omega)
  set n : ℂ := (Fintype.card (Fin (S.spin t)) : ℂ)
  have sq0 : sq u a₀ = n := by rw [sq, hunit, conjTranspose_one, Matrix.mul_one, trace_one]
  have h0 : hh u a₀ = n⁻¹ • 1 := by
    rw [hh, hunit, conjTranspose_one, Matrix.mul_one, sq0]
  have ne : Nonempty (Fin (S.spin t)) := by
    by_contra h
    apply n0
    simp only [n]
    rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h), Nat.cast_zero]
  have cval : (c : ℂ) = n⁻¹ := by
    have := block a₀
    rw [h0, smul_mul_smul_comm, Matrix.mul_one, smul_smul] at this
    have := smul_left_injective ℂ (one_ne_zero (α := SiteMat S t)) this
    exact (mul_right_cancel₀ (inv_ne_zero n0) this).symm
  -- `n h_a` is a projection of trace `n`
  have hsq := sq_ne_zero u (hne a)
  have proj : (n • hh u a) * (n • hh u a) = n • hh u a := by
    rw [smul_mul_smul_comm, block a, smul_smul, cval]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    field_simp
  have herm : (n • hh u a)ᴴ = n • hh u a := by
    rw [hh, conjTranspose_smul, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
      star_inv₀, star_sq]
    simp [n]
  have tr : trace (n • hh u a) = Fintype.card (Fin (S.spin t)) := by
    rw [trace_smul, hh, trace_smul, trace_mul_comm, smul_eq_mul, smul_eq_mul]
    change n * ((sq u a)⁻¹ * sq u a) = n
    rw [inv_mul_cancel₀ hsq, mul_one]
  have one := Matching.eq_one_of_trace proj herm tr
  have : u a * (u a)ᴴ = (sq u a / n) • (n • hh u a) := by
    rw [hh, smul_smul, smul_smul, show sq u a / n * n * (sq u a)⁻¹ = 1 by field_simp, one_smul]
  rw [this, one]

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
