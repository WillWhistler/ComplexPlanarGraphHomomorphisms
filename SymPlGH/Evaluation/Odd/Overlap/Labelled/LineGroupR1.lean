module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineTrace
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.RankOneR1

/-!
# (R1) on the controlled traces of the compressed conjugations

Lemma 15.21 ((R1) applied to the controlled trace of the compressed
conjugations, an actual positive diagonal operator on the control, whose value at the unit is the
rank of the code projection).

`K = (1 ⊗ Q) ctrlG (1 ⊗ Q) = ∑_a |ŵ_a⟩⟨ŵ_a| ⊗ Q W_a Q / s_a` (`Kop_eq`), `E = K K^*`
(`Eop_eq`), and its controlled code trace is `∑_a λ_a |ŵ_a⟩⟨ŵ_a|` with
`λ_a = |s_a|^{-2} ∑_b ‖(Q W_a Q)^* ŵ_b‖²` (`ctraceE_eq`). (R1) makes all `λ_a` equal
(`lam_const`).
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

variable {S : SiteAlphabet} {t : Fin S.types} {d : ℕ} (u : Fin d → SiteMat S t)
  (pd : Fin d → ZMod 2)

/-- The squared norm of a vector, as a real number. -/
def nsq {ι : Type} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ y, Complex.normSq (x y)

/-- The squared norm `star x ⬝ᵥ x` of a vector is the real number `nsq x`. -/
theorem dot_self_nsq {ι : Type} [Fintype ι] (x : ι → ℂ) : star x ⬝ᵥ x = ((nsq x : ℝ) : ℂ) := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-- The code projection on the second pair of legs. -/
def Qt : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t] :=
  siteKron (X := [t, t]) (Y := [t, t]) (X' := [t, t]) (Y' := [t, t])
    (1 : SiteMatrix ℂ S [t, t] [t, t]) (codeProj u)

/-- The compressed controlled conjugation. -/
def Kop : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t] :=
  mulW (B := WordSiteIdx S [t, t, t, t]) (mulW (B := WordSiteIdx S [t, t, t, t]) (Qt u) (ctrlG u)) (Qt u)

/-- The compressed conjugation by one line unitary. -/
def Xa (a : Fin d) : SiteMatrix ℂ S [t, t] [t, t] := codeProj u * Wop u pd a * codeProj u

/-- The controlled product `K K^*`. -/
def Eop : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t] :=
  mulW (B := WordSiteIdx S [t, t, t, t]) (Kop u) (Kop u)ᴴ

variable (hne : ∀ a, u a ≠ 0) (horth : ∀ a b, a ≠ b → trace ((u a)ᴴ * u b) = 0)
  (hhom : ∀ a, Algebra.Super.IsHom (sitePar S t) (pd a) (u a))
include hne horth hhom

/-- The operator `Kop` is the sum over lines of the line projection tensored with the scaled
    operator `Xa`. -/
theorem Kop_eq : Kop u = ∑ a, siteKron (vecMulVec (wv u a) (star (wv u a)))
    ((sq u a)⁻¹ • Xa u pd a) := by
  refine ext_vkron (X := [t, t]) (X' := [t, t]) fun v z => ?_
  rw [Kop, mulW, mulW, ← mulVec_mulVec, ← mulVec_mulVec, Qt, siteKron_mulVec_vkron, one_mulVec,
    ctrlG_eq u pd hne horth hhom, Matrix.sum_mulVec, Matrix.sum_mulVec, mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [siteKron_mulVec_vkron, siteKron_mulVec_vkron, siteKron_mulVec_vkron, one_mulVec, Xa,
    smul_mulVec, smul_mulVec, mulVec_smul, ← mulVec_mulVec, ← mulVec_mulVec]

/-- The adjoint of `Kop` is the sum over lines of the line projection tensored with the adjoint
    scaled operator `Xa`. -/
theorem Kop_herm_eq : (Kop u)ᴴ = ∑ a, siteKron (vecMulVec (wv u a) (star (wv u a)))
    (star (sq u a)⁻¹ • (Xa u pd a)ᴴ) := by
  rw [Kop_eq u pd hne horth hhom, conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [siteKron_conjTranspose, conjTranspose_vecMulVec, star_star, conjTranspose_smul]

/-- The rank-one maps of the code vectors act as orthogonal projections on the code vectors. -/
theorem vecMulVec_w_mulVec (a b : Fin d) :
    vecMulVec (wv u a) (star (wv u a)) *ᵥ wv u b = if a = b then wv u a else 0 := by
  rw [vecMulVec_mulVec, op_smul_eq_smul, wv_orth u hne horth]
  split_ifs <;> simp

/-- The operator `Eop` is the sum over lines of the line projection tensored with the scaled square
    `Xa Xaᴴ`. -/
theorem Eop_eq : Eop u = ∑ a, siteKron (vecMulVec (wv u a) (star (wv u a)))
    (((sq u a)⁻¹ * star (sq u a)⁻¹) • (Xa u pd a * (Xa u pd a)ᴴ)) := by
  refine ext_vkron (X := [t, t]) (X' := [t, t]) fun v z => ?_
  rw [Eop, mulW, ← mulVec_mulVec, Kop_herm_eq u pd hne horth hhom, Matrix.sum_mulVec,
    Kop_eq u pd hne horth hhom, mulVec_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpv : vecMulVec (wv u a) (star (wv u a)) *ᵥ v = (star (wv u a) ⬝ᵥ v) • wv u a := by
    rw [vecMulVec_mulVec, op_smul_eq_smul]
  have hP : ∀ b, vecMulVec (wv u b) (star (wv u b)) *ᵥ ((star (wv u a) ⬝ᵥ v) • wv u a) =
      if b = a then (star (wv u a) ⬝ᵥ v) • wv u a else 0 := by
    intro b
    rw [mulVec_smul, vecMulVec_w_mulVec u pd hne horth hhom]
    split_ifs with h
    · subst h; rfl
    · rw [smul_zero]
  rw [Matrix.sum_mulVec, Finset.sum_eq_single a]
  · rw [siteKron_mulVec_vkron, siteKron_mulVec_vkron, siteKron_mulVec_vkron, hpv, hP a,
      if_true_of' rfl, smul_mulVec, smul_mulVec, mulVec_smul, smul_mulVec, ← mulVec_mulVec,
      smul_smul]
  · intro b _ hb
    rw [siteKron_mulVec_vkron, siteKron_mulVec_vkron, hpv, hP b, if_false_of' hb]
    funext y; simp [vkron]
  · simp

/-- The weight of a line in the controlled trace. -/
def lamR (a : Fin d) : ℝ :=
  Complex.normSq (sq u a)⁻¹ * ∑ b, nsq ((Xa u pd a)ᴴ *ᵥ wv u b)

/-- The code trace of `Eop` is the sum of the line projections weighted by `lamR`. -/
theorem ctraceE_eq : ctrace u (Eop u) = ∑ a, ((lamR u pd a : ℝ) : ℂ) •
    vecMulVec (wv u a) (star (wv u a)) := by
  rw [Eop_eq u pd hne horth hhom, ctrace_eq u hne horth]
  refine Finset.sum_congr rfl fun a _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [lamR, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ShiftClock.dot_mulVec_adj, dot_self_nsq,
    smul_eq_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- When one line is the identity, every weight `lamR` is positive. -/
theorem lamR_pos {a₀ : Fin d} (hunit : u a₀ = 1) (a : Fin d) : 0 < lamR u pd a := by
  have hs := sq_ne_zero u (hne a)
  have hs0 := sq_ne_zero u (hne a₀)
  -- `X_a^* ŵ_a ≠ 0`
  have key : star (wv u a₀) ⬝ᵥ ((Xa u pd a)ᴴ *ᵥ wv u a) ≠ 0 := by
    rw [ShiftClock.dot_mulVec_adj, conjTranspose_conjTranspose, Xa, ← mulVec_mulVec,
      ← mulVec_mulVec, codeProj_w u hne horth]
    have hW : Wop u pd a *ᵥ wv u a₀ = ((sq u a₀)⁻¹ * sq u a) • wv u a := by
      rw [wv, wv, lineVec_eq, hunit, conjTranspose_one, mulVec_smul, Wop_apply, gconj_one,
        Matrix.mul_one, Matrix.one_mul, ← lineVec_eq, smul_smul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      field_simp
    rw [hW, mulVec_smul, codeProj_w u hne horth, star_smul, smul_dotProduct,
      wv_orth u hne horth, if_true_of' rfl, smul_eq_mul, mul_one]
    exact star_ne_zero.mpr (mul_ne_zero (inv_ne_zero hs0) hs)
  have hx : (Xa u pd a)ᴴ *ᵥ wv u a ≠ 0 := fun h => key (by rw [h, dotProduct_zero])
  have pos1 : 0 < nsq ((Xa u pd a)ᴴ *ᵥ wv u a) := by
    obtain ⟨y, hy⟩ : ∃ y, ((Xa u pd a)ᴴ *ᵥ wv u a) y ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hy)
      (Finset.single_le_sum (f := fun y => Complex.normSq (((Xa u pd a)ᴴ *ᵥ wv u a) y))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ y))
  have pos2 : 0 < ∑ b, nsq ((Xa u pd a)ᴴ *ᵥ wv u b) :=
    lt_of_lt_of_le pos1 (Finset.single_le_sum (f := fun b => nsq ((Xa u pd a)ᴴ *ᵥ wv u b))
      (fun b _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a))
  exact mul_pos (Complex.normSq_pos.mpr (inv_ne_zero hs)) pos2

section Actual

omit hne horth hhom

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
  (hQ : codeProj u ∈ CActual C [t, t] [t, t])
include hQ

/-- The copy of a line code is actual. -/
theorem copyM_mem : copyM u ∈ CActual C [t, t] [t, t, t, t] := by
  have htrm : trm t ∈ CActual C [t, t] [] :=
    CActual.mul_mem C (CActual.siteTrace_mem C t) (CActual.siteMul_mem C t)
  have hcomp : compM t ∈ CActual C [t, t, t, t] [t, t] :=
    CActual.kron_mem C (CActual.kron_mem C (CActual.one_mem C [t]) htrm) (CActual.one_mem C [t])
  have hQQ : siteKron (codeProj u) (codeProj u) ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.kron_mem C hQ hQ
  exact CActual.mul_mem C (CActual.mul_mem C hQQ (CActual.adj_mem C hcomp)) hQ

/-- The line multiplication is actual. -/
theorem lineMul_mem : lineMul t ∈ CActual C [t, t, t, t] [t, t] := by
  have hA : swapA t ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.kron_mem C (CActual.kron_mem C (CActual.one_mem C [t]) (CActual.siteSwap_mem C t t))
      (CActual.one_mem C [t])
  have hB : swapB t ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.kron_mem C (CActual.one_mem C [t, t]) (CActual.siteSwap_mem C t t)
  exact CActual.mul_mem C (CActual.kron_mem C (CActual.siteMul_mem C t) (CActual.siteMul_mem C t))
    (CActual.mul_mem C hB hA)

/-- The operator `Eop` is an actual map. -/
theorem Eop_mem : Eop u ∈ CActual C [t, t, t, t] [t, t, t, t] := by
  have hQt : Qt u ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.kron_mem C (CActual.one_mem C [t, t]) hQ
  have hG : ctrlG u ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.mul_mem C (CActual.kron_mem C (CActual.one_mem C [t, t]) (lineMul_mem u C hQ))
      (CActual.kron_mem C (copyM_mem u C hQ) (CActual.one_mem C [t, t]))
  have hK : Kop u ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.mul_mem C (CActual.mul_mem C hQt hG) hQt
  exact CActual.mul_mem C hK (CActual.adj_mem C hK)

/-- The controlled trace of an actual map is actual. -/
theorem ctrace_mem {E : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t]}
    (hE : E ∈ CActual C [t, t, t, t] [t, t, t, t]) : ctrace u E ∈ CActual C [t, t] [t, t] := by
  have hη : mulW (B := WordSiteIdx S [t, t]) (codeProj u) (cupC t) ∈ CActual C [] [t, t] :=
    CActual.mul_mem C hQ (cupC_mem C t)
  have hcap : capRow u ∈ CActual C [t, t] [] := CActual.adj_mem C hη
  have hcup : cupCol u ∈ CActual C [] [t, t, t, t] := CActual.mul_mem C (copyM_mem u C hQ) hη
  exact CActual.mul_mem C
    (CActual.mul_mem C (CActual.kron_mem C (CActual.one_mem C [t, t]) hcap)
      (CActual.kron_mem C (CActual.one_mem C [t, t]) (CActual.adj_mem C (copyM_mem u C hQ))))
    (CActual.mul_mem C (CActual.kron_mem C hE (CActual.one_mem C [t, t]))
      (CActual.kron_mem C (CActual.one_mem C [t, t]) hcup))

end Actual

/-- **(R1) on the controlled trace**: all line weights agree. -/
theorem lam_const {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    (hQ : codeProj u ∈ CActual C [t, t] [t, t]) {a₀ : Fin d} (hunit : u a₀ = 1) (a : Fin d) :
    lamR u pd a = lamR u pd a₀ :=
  Structure.eq_of_r1 C (ctrace_mem u C hQ (Eop_mem u C hQ)) (wv u) (wv_orth u hne horth)
    (lamR u pd) (lamR_pos u pd hne horth hhom hunit) (ctraceE_eq u pd hne horth hhom) a a₀

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
