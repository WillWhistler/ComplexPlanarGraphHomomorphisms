module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineCtrl
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteTurn

/-!
# The controlled trace of the compressed conjugations

Lemma 15.21 (with the control retained, the compression of `Q_a` to `Q` is
a projection by Lemma 13.1, and its controlled partial trace has the values `Tr(Q Q_a)`, equal to the rank
of `Q` by Lemma 13.1, so `Q_a = Q`).

The code unit `η = Q m^*(1) = ∑_b ŵ_b` (`eta_eq`), the copy and its adjoint, the code product
(`mu_w`), give the controlled code trace of `∑_a |ŵ_a⟩⟨ŵ_a| ⊗ B_a`:
`∑_a (∑_b ⟨ŵ_b, B_a ŵ_b⟩) |ŵ_a⟩⟨ŵ_a|`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

variable {S : SiteAlphabet} {t : Fin S.types} {d : ℕ} (u : Fin d → SiteMat S t)

/-- The code unit `Q m^*(1)`. -/
def etaV : WordSiteIdx S [t, t] → ℂ := codeProj u *ᵥ fun y => cupC t y ()

/-- The cup vector is the sum of the Kronecker products of matching basis vectors. -/
theorem cup_vkron (t : Fin S.types) :
    (fun y => cupC t y ()) = ∑ i : Fin (S.spin t), ∑ j : Fin (S.spin t),
      vkron (X := [t]) (X' := [t]) (vecOf (Matrix.single i j (1 : ℂ)))
        (vecOf (Matrix.single j i (1 : ℂ))) := by
  funext ⟨⟨a, b⟩, ⟨c, e⟩, ⟨⟩⟩
  rw [cupC_apply, Finset.sum_apply]
  simp only [Finset.sum_apply]
  change _ = ∑ i, ∑ j, Matrix.single i j (1 : ℂ) a b * Matrix.single j i (1 : ℂ) c e
  simp only [Matrix.single_apply]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · by_cases h1 : b = c <;> by_cases h2 : a = e <;> simp [h1, h2]
  · intro j _ hj; simp only [hj, and_false, ite_false, zero_mul]
  · simp
  · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp only [hi, false_and, ite_false, zero_mul]
  · simp


omit u in
/-- The Kronecker product of a vector on a two-letter word with a scalar on the empty word is
    scalar multiplication. -/
theorem vkron_tt_nil (x : WordSiteIdx S [t, t] → ℂ) (c : ℂ) :
    vkron (X := [t, t]) (X' := []) x (fun _ => c) = c • x := by
  funext ⟨y₁, y₂, ⟨⟩⟩
  change x (y₁, y₂, ()) * c = c * x (y₁, y₂, ())
  ring

omit u in
/-- The Kronecker product of a vector on a two-letter word with the unit on the empty word is the
    vector. -/
theorem vkron_tt_one (x : WordSiteIdx S [t, t] → ℂ) :
    vkron (X := [t, t]) (X' := []) x (fun _ => 1) = x := by
  rw [vkron_tt_nil, one_smul]

/-- The column of the code cup `Δ η`. -/
def cupCol : SiteMatrix ℂ S [] [t, t, t, t] :=
  mulW (B := WordSiteIdx S [t, t]) (copyM u)
    (mulW (B := WordSiteIdx S [t, t]) (codeProj u) (cupC t))

/-- The row of the code counit `η^*`. -/
def capRow : SiteMatrix ℂ S [t, t] [] :=
  (mulW (B := WordSiteIdx S [t, t]) (codeProj u) (cupC t))ᴴ

/-- **The controlled code trace** of an operator on `[t,t] ++ [t,t]`. -/
def ctrace (E : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t]) : SiteMatrix ℂ S [t, t] [t, t] :=
  mulW (B := WordSiteIdx S [t, t, t, t, t, t])
    (mulW (B := WordSiteIdx S [t, t, t, t])
      (siteKron (X := [t, t]) (Y := [t, t]) (X' := [t, t]) (Y' := [])
        (1 : SiteMatrix ℂ S [t, t] [t, t]) (capRow u))
      (siteKron (X := [t, t]) (Y := [t, t]) (X' := [t, t, t, t]) (Y' := [t, t])
        (1 : SiteMatrix ℂ S [t, t] [t, t]) (copyM u)ᴴ))
    (mulW (B := WordSiteIdx S [t, t, t, t, t, t])
      (siteKron (X := [t, t, t, t]) (Y := [t, t, t, t]) (X' := [t, t]) (Y' := [t, t])
        E (1 : SiteMatrix ℂ S [t, t] [t, t]))
      (siteKron (X := [t, t]) (Y := [t, t]) (X' := []) (Y' := [t, t, t, t])
        (1 : SiteMatrix ℂ S [t, t] [t, t]) (cupCol u)))

variable (hne : ∀ a, u a ≠ 0) (horth : ∀ a b, a ≠ b → trace ((u a)ᴴ * u b) = 0)
include hne horth

/-- Each line vector has overlap one with the cup vector. -/
theorem dot_w_cup (b : Fin d) : star (wv u b) ⬝ᵥ (fun y => cupC t y ()) = 1 := by
  have key : ∀ i j, star (vkron (X := [t]) (X' := [t]) (vecOf (u b)) (vecOf (u b)ᴴ)) ⬝ᵥ
      vkron (X := [t]) (X' := [t]) (vecOf (Matrix.single i j (1 : ℂ)))
        (vecOf (Matrix.single j i (1 : ℂ))) = star (u b i j) * u b i j := by
    intro i j
    rw [dot_vkron, dot_vecOf, dot_vecOf, conjTranspose_conjTranspose]
    simp [trace, Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [wv, lineVec_eq, star_smul, smul_dotProduct, cup_vkron, dotProduct_sum]
  simp_rw [dotProduct_sum, key]
  have hs : ∑ i, ∑ j, star (u b i j) * u b i j = sq u b := by
    rw [sq, trace]
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [Finset.sum_comm]
  rw [hs, star_inv₀, star_sq, smul_eq_mul, inv_mul_cancel₀ (sq_ne_zero u (hne b))]

/-- The code projection fixes the code vectors. -/
theorem codeProj_w (b : Fin d) : codeProj u *ᵥ wv u b = wv u b := by
  rw [codeProj_mulVec u hne horth, Finset.sum_eq_single b]
  · rw [wv_orth u hne horth, if_true_of' rfl, one_smul]
  · intro a _ hab; rw [wv_orth u hne horth, if_false_of' hab, zero_smul]
  · simp

/-- The code projection is self-adjoint. -/
theorem codeProj_herm : (codeProj u)ᴴ = codeProj u := by
  rw [codeProj_eq u hne horth, conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_vecMulVec, star_star]

/-- Each line vector has overlap one with the code unit vector. -/
theorem dot_w_eta (b : Fin d) : star (wv u b) ⬝ᵥ etaV u = 1 := by
  rw [etaV, dot_w_codeProj u hne horth, dot_w_cup u hne horth]

/-- The copy map sends the code unit vector to the sum of the doubled line vectors. -/
theorem copy_eta : copyM u *ᵥ etaV u =
    ∑ b, vkron (X := [t, t]) (X' := [t, t]) (wv u b) (wv u b) := by
  rw [copy_mulVec u hne horth]
  exact Finset.sum_congr rfl fun b _ => by rw [dot_w_eta u hne horth, one_smul]

/-- The tensor square of the code projection is self-adjoint. -/
theorem kronQ_herm : (siteKron (codeProj u) (codeProj u))ᴴ = siteKron (codeProj u) (codeProj u) := by
  rw [siteKron_conjTranspose, codeProj_herm u hne horth]

/-- **The code product**: `μ (x ⊗ ŵ_b) = ⟨ŵ_b, x⟩ ŵ_b`. -/
theorem mu_w (x : WordSiteIdx S [t, t] → ℂ) (b : Fin d) :
    (copyM u)ᴴ *ᵥ vkron (X := [t, t]) (X' := [t, t]) x (wv u b) = (star (wv u b) ⬝ᵥ x) • wv u b := by
  have e : (copyM u)ᴴ = mulW (B := WordSiteIdx S [t, t]) (codeProj u)
      (mulW (B := WordSiteIdx S [t, t, t, t]) (compM t) (siteKron (codeProj u) (codeProj u))) := by
    rw [copyM, mulW, mulW, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      kronQ_herm u hne horth, codeProj_herm u hne horth, mulW, mulW]
  rw [e, mulW, mulW, ← mulVec_mulVec, ← mulVec_mulVec, siteKron_mulVec_vkron, codeProj_w u hne horth,
    codeProj_mulVec u hne horth x, vkron_sum_left, mulVec_sum, mulVec_sum, Finset.sum_eq_single b]
  · rw [vkron_smul_left, mulVec_smul, compM_w u hne horth, if_true_of' rfl, mulVec_smul,
      codeProj_w u hne horth]
  · intro a _ hab
    rw [vkron_smul_left, mulVec_smul, compM_w u hne horth, if_false_of' hab, smul_zero, mulVec_zero]
  · simp

/-- The cup column applied to the all-ones vector is the sum of the doubled line vectors. -/
theorem cupCol_vec : (cupCol u *ᵥ fun _ => 1) = ∑ b, vkron (X := [t, t]) (X' := [t, t]) (wv u b) (wv u b) := by
  rw [cupCol, mulW, mulW, ← mulVec_mulVec, ← mulVec_mulVec, ← copy_eta u hne horth, etaV]
  congr 2
  funext y
  simp [mulVec, dotProduct]

/-- The cap row sends each line vector to one. -/
theorem capRow_w (b : Fin d) : (capRow u *ᵥ wv u b) = fun _ => 1 := by
  funext z
  have hz : ∀ y, (mulW (B := WordSiteIdx S [t, t]) (codeProj u) (cupC t)) y z = etaV u y := by
    intro y; rfl
  have h := dot_w_eta u hne horth b
  have e : (capRow u *ᵥ wv u b) z = star (star (wv u b) ⬝ᵥ etaV u) := by
    simp only [capRow, mulVec, dotProduct, conjTranspose_apply, hz, star_sum, star_mul, star_star,
      Pi.star_apply]
  rw [e, h, star_one]

/-- The controlled trace of a controlled sum. -/
theorem ctrace_eq (B : Fin d → SiteMatrix ℂ S [t, t] [t, t]) :
    ctrace u (∑ a, siteKron (vecMulVec (wv u a) (star (wv u a))) (B a)) =
      ∑ a, (∑ b, star (wv u b) ⬝ᵥ (B a *ᵥ wv u b)) • vecMulVec (wv u a) (star (wv u a)) := by
  apply mat_ext_mulVec
  intro v
  have hv : v = vkron (X := [t, t]) (X' := []) v (fun _ => 1) := (vkron_tt_one v).symm
  conv_lhs => rw [hv]
  simp only [ctrace, mulW]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, siteKron_mulVec_vkron, one_mulVec,
    cupCol_vec u hne horth, vkron_sum_right, mulVec_sum, mulVec_sum, mulVec_sum]
  have step : ∀ b, siteKron (X := [t, t]) (Y := [t, t]) (X' := [t, t]) (Y' := [])
      (1 : SiteMatrix ℂ S [t, t] [t, t]) (capRow u) *ᵥ
      (siteKron (X := [t, t]) (Y := [t, t]) (X' := [t, t, t, t]) (Y' := [t, t])
        (1 : SiteMatrix ℂ S [t, t] [t, t]) (copyM u)ᴴ *ᵥ
      (siteKron (X := [t, t, t, t]) (Y := [t, t, t, t]) (X' := [t, t]) (Y' := [t, t])
        (∑ a, siteKron (vecMulVec (wv u a) (star (wv u a))) (B a))
        (1 : SiteMatrix ℂ S [t, t] [t, t]) *ᵥ
        vkron (X := [t, t]) (X' := [t, t, t, t]) v
          (vkron (X := [t, t]) (X' := [t, t]) (wv u b) (wv u b)))) =
      ∑ a, ((star (wv u a) ⬝ᵥ v) * (star (wv u b) ⬝ᵥ (B a *ᵥ wv u b))) • wv u a := by
    intro b
    rw [← reassoc6, siteKron_mulVec_vkron, one_mulVec, Matrix.sum_mulVec, vkron_sum_left,
      mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [siteKron_mulVec_vkron, vecMulVec_mulVec, op_smul_eq_smul, vkron_smul_left,
      vkron_smul_left, mulVec_smul, mulVec_smul, reassoc6, siteKron_mulVec_vkron, one_mulVec,
      mu_w u hne horth, siteKron_mulVec_vkron, one_mulVec, mulVec_smul, capRow_w u hne horth,
      show (fun _ : WordSiteIdx S [] => (1 : ℂ)) = fun _ => 1 from rfl]
    rw [show (star (wv u b) ⬝ᵥ (B a *ᵥ wv u b)) • (fun _ : WordSiteIdx S [] => (1 : ℂ)) =
      fun _ => star (wv u b) ⬝ᵥ (B a *ᵥ wv u b) by funext; simp, vkron_tt_nil, smul_smul]
  rw [Finset.sum_congr rfl fun b _ => step b, Finset.sum_comm, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
