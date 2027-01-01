module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineFour

/-!
# The positions of the lines commute

Lemma 15.21; here the count of commuting partners is
read on the controlled right multiplication.

The right-hand controlled map `lineMulR : A ⊗ B ⊗ X ⊗ Y ↦ X A ⊗ B Y` (the exchanges carry the sign
`(-1)^{2|A||X|} = 1`) gives `ctrlR = ∑_a |ŵ_a⟩⟨ŵ_a| ⊗ W^R_a / s_a`, `W^R_a (X ⊗ Y) = X w_a ⊗ w_a^* Y`
(`ctrlR_eq`). The controlled code trace of `(1⊗Q) ctrlR^* ctrlG (1⊗Q)` has the weights
`n^{-4} ∑_b |Tr((w_b w_a)^* w_a w_b)|²`, which (R1) makes constant (`comm_count`).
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

variable {S : SiteAlphabet} {t : Fin S.types}

/-- The parity twist is an involution. -/
theorem twist_twist (e : ZMod 2) (x : WordSiteIdx S [t] → ℂ) : twist e (twist e x) = x := by
  funext y
  simp only [twist, ← mul_assoc, Algebra.Super.sgn_mul_self, one_mul]

/-- The exchange of the first two legs. -/
def swapC (t : Fin S.types) : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t] :=
  siteKron (siteSwap t t : SiteMatrix ℂ S [t, t] [t, t]) (1 : SiteMatrix ℂ S [t, t] [t, t])

/-- The right-hand controlled multiplication `A ⊗ B ⊗ X ⊗ Y ↦ X A ⊗ B Y`. -/
def lineMulR (t : Fin S.types) : SiteMatrix ℂ S [t, t, t, t] [t, t] :=
  mulW (B := WordSiteIdx S [t, t, t, t])
    (siteKron (siteMul t : SiteMatrix ℂ S [t, t] [t]) (siteMul t : SiteMatrix ℂ S [t, t] [t]))
    (mulW (B := WordSiteIdx S [t, t, t, t]) (swapC t) (swapA t))

/-- The right line multiplication acts on Kronecker products of vectorised matrices, with the first
    two homogeneous of equal parity, by multiplying them. -/
theorem lineMulR_apply {e : ZMod 2} (A B X Y : SiteMat S t)
    (hA : Algebra.Super.IsHom (sitePar S t) e A) (hB : Algebra.Super.IsHom (sitePar S t) e B) :
    lineMulR t *ᵥ vkron (X := [t, t]) (X' := [t, t]) (vkron (vecOf A) (vecOf B))
      (vkron (vecOf X) (vecOf Y)) =
      vkron (X := [t]) (X' := [t]) (vecOf (X * A)) (vecOf (B * Y)) := by
  rw [lineMulR, mulW, mulW, ← mulVec_mulVec, ← mulVec_mulVec, reassoc4, swapA,
    siteKron_mulVec_vkron, siteKron_mulVec_vkron, one_mulVec, one_mulVec,
    swap_vkron _ _ (isHomV_vecOf hB), ← reassoc4, swapC, siteKron_mulVec_vkron, one_mulVec,
    swap_vkron _ _ (isHomV_vecOf hA), twist_twist, siteKron_mulVec_vkron, siteMul_vkron,
    siteMul_vkron]

variable {d : ℕ} (w : Fin d → SiteMat S t) (pd : Fin d → ZMod 2)

/-- The right conjugation by a line unitary on the two legs. -/
def WRop (a : Fin d) : SiteMatrix ℂ S [t, t] [t, t] := siteKron (Rmat (w a)) (Lmat (w a)ᴴ)

/-- The right-hand controlled conjugation. -/
def ctrlR : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t] :=
  mulW (B := WordSiteIdx S [t, t, t, t, t, t])
    (siteKron (1 : SiteMatrix ℂ S [t, t] [t, t]) (lineMulR t))
    (siteKron (copyM w) (1 : SiteMatrix ℂ S [t, t] [t, t]))

/-- The controlled product of the two conjugations, compressed to the code. -/
def Gop : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t] :=
  mulW (B := WordSiteIdx S [t, t, t, t])
    (mulW (B := WordSiteIdx S [t, t, t, t]) (mulW (B := WordSiteIdx S [t, t, t, t]) (Qt w)
      (ctrlR w)ᴴ) (ctrlG w)) (Qt w)

variable (hne : ∀ a, w a ≠ 0) (horth : ∀ a b, a ≠ b → trace ((w a)ᴴ * w b) = 0)
  (hhom : ∀ a, Algebra.Super.IsHom (sitePar S t) (pd a) (w a))
include hne horth hhom

/-- The right controlled map is the sum over lines of the line projection tensored with the scaled
    right operator of the line. -/
theorem ctrlR_eq : ctrlR w = ∑ a, siteKron (vecMulVec (wv w a) (star (wv w a)))
    ((sq w a)⁻¹ • WRop w a) := by
  refine ext_vkron_nested (X := [t, t]) (X₁ := [t]) (X₂ := [t]) fun v x y => ?_
  rw [ctrlR, mulW, ← mulVec_mulVec, siteKron_mulVec_vkron, one_mulVec, copy_mulVec w hne horth,
    vkron_sum_left, mulVec_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vkron_smul_left, mulVec_smul, reassoc6, siteKron_mulVec_vkron, one_mulVec,
    siteKron_mulVec_vkron, vecMulVec_mulVec, op_smul_eq_smul, vkron_smul_left, smul_mulVec]
  congr 2
  rw [wv, lineVec_eq, vkron_smul_left, mulVec_smul, ← vecOf_matOfVec x, ← vecOf_matOfVec y,
    lineMulR_apply _ _ _ _ (hhom a) (hhom a).conjTranspose, WRop, siteKron_mulVec_vkron,
    Rmat_mulVec, Lmat_mulVec, matOfVec_vecOf, matOfVec_vecOf]

/-- The adjoint of the right controlled map is the sum over lines of the line projection tensored
    with the adjoint scaled right operator. -/
theorem ctrlR_herm_eq : (ctrlR w)ᴴ = ∑ a, siteKron (vecMulVec (wv w a) (star (wv w a)))
    (star (sq w a)⁻¹ • (WRop w a)ᴴ) := by
  rw [ctrlR_eq w pd hne horth hhom, conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [siteKron_conjTranspose, conjTranspose_vecMulVec, star_star, conjTranspose_smul]

/-- The operator `Gop` is the sum over lines of the line projection tensored with the
    code-compressed product of right and full operators of the line. -/
theorem Gop_eq : Gop w = ∑ a, siteKron (vecMulVec (wv w a) (star (wv w a)))
    ((star (sq w a)⁻¹ * (sq w a)⁻¹) •
      (codeProj w * (WRop w a)ᴴ * Wop w pd a * codeProj w)) := by
  refine ext_vkron (X := [t, t]) (X' := [t, t]) fun v z => ?_
  rw [Gop, mulW, mulW, mulW, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Qt,
    siteKron_mulVec_vkron, one_mulVec, ctrlG_eq w pd hne horth hhom, Matrix.sum_mulVec,
    mulVec_sum, ctrlR_herm_eq w pd hne horth hhom, mulVec_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpv : vecMulVec (wv w a) (star (wv w a)) *ᵥ v = (star (wv w a) ⬝ᵥ v) • wv w a := by
    rw [vecMulVec_mulVec, op_smul_eq_smul]
  have hP : ∀ b, vecMulVec (wv w b) (star (wv w b)) *ᵥ ((star (wv w a) ⬝ᵥ v) • wv w a) =
      if b = a then (star (wv w a) ⬝ᵥ v) • wv w a else 0 := by
    intro b
    rw [mulVec_smul, vecMulVec_w_mulVec w pd hne horth hhom]
    split_ifs with h
    · subst h; rfl
    · rw [smul_zero]
  rw [siteKron_mulVec_vkron, hpv, Matrix.sum_mulVec, mulVec_sum, Finset.sum_eq_single a]
  · rw [siteKron_mulVec_vkron, hP a, if_true_of' rfl, siteKron_mulVec_vkron, one_mulVec,
      siteKron_mulVec_vkron, hpv]
    congr 1
    simp only [smul_mulVec, mulVec_smul, ← mulVec_mulVec, smul_smul]
    rw [mul_comm]
  · intro b _ hb
    rw [siteKron_mulVec_vkron, hP b, if_false_of' hb]
    funext y; simp [vkron, mulVec, dotProduct]
  · simp

/-- The commutation trace `Tr((w_b w_a)^* w_a w_b)`. -/
def Tcomm (a b : Fin d) : ℂ := trace ((w b * w a)ᴴ * (w a * w b))

/-- The weight of a line in the controlled commutation trace. -/
def lamG (a : Fin d) : ℝ := (nR t)⁻¹ ^ 4 * ∑ b, Complex.normSq (Tcomm w a b)

/-- The right operator of line `a` sends the line vector of `b` to a scaled Kronecker vector. -/
theorem WR_wv (a b : Fin d) : WRop w a *ᵥ wv w b =
    (sq w b)⁻¹ • vkron (X := [t]) (X' := [t]) (vecOf (w b * w a)) (vecOf ((w a)ᴴ * (w b)ᴴ)) := by
  rw [wv, lineVec_eq, mulVec_smul, WRop, siteKron_mulVec_vkron, Rmat_mulVec, Lmat_mulVec,
    matOfVec_vecOf, matOfVec_vecOf]

/-- When all lines have squared norm `nR t`, the code trace of `Gop` is the sum of the line
    projections weighted by `lamG`. -/
theorem ctraceG_eq (hsq : ∀ a, sq w a = (nR t : ℂ)) : ctrace w (Gop w) =
    ∑ a, ((lamG w a : ℝ) : ℂ) • vecMulVec (wv w a) (star (wv w a)) := by
  have hQh := codeProj_herm w hne horth
  rw [Gop_eq w pd hne horth hhom, ctrace_eq w hne horth]
  refine Finset.sum_congr rfl fun a _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [lamG, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    codeProj_w w hne horth, ShiftClock.dot_mulVec_adj (codeProj w), hQh, codeProj_w w hne horth,
    ShiftClock.dot_mulVec_adj (WRop w a)ᴴ, conjTranspose_conjTranspose,
    WR_wv w pd hne horth hhom, W_wv w pd hne horth hhom, star_smul, smul_dotProduct,
    dotProduct_smul, dot_vkron, dot_vecOf, dot_vecOf, conjTranspose_mul (w a)ᴴ,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, hsq, hsq, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  have hT : trace (w b * w a * ((w b)ᴴ * (w a)ᴴ)) = star (Tcomm w a b) := by
    rw [Tcomm, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_mul, trace_mul_comm]
  rw [hT, show trace ((w b * w a)ᴴ * (w a * w b)) = Tcomm w a b from rfl,
    Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- When all lines have squared norm `nR t` and one line is the identity, every weight `lamG` is
    positive. -/
theorem lamG_pos (hsq : ∀ a, sq w a = (nR t : ℂ)) {a₀ : Fin d} (hunit : w a₀ = 1) (a : Fin d) :
    0 < lamG w a := by
  have hT : Tcomm w a a₀ = (nR t : ℂ) := by
    rw [Tcomm, hunit, Matrix.one_mul, Matrix.mul_one]; exact hsq a
  have hn := nR_pos w hne horth a
  have p1 : 0 < Complex.normSq (Tcomm w a a₀) := by
    rw [hT, Complex.normSq_ofReal]; positivity
  have p2 : 0 < ∑ b, Complex.normSq (Tcomm w a b) :=
    lt_of_lt_of_le p1 (Finset.single_le_sum (f := fun b => Complex.normSq (Tcomm w a b))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a₀))
  exact mul_pos (pow_pos (inv_pos.mpr hn) 4) p2

/-- If the code projection is actual, so is `Gop`. -/
theorem Gop_mem {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    (hQ : codeProj w ∈ CActual C [t, t] [t, t]) : Gop w ∈ CActual C [t, t, t, t] [t, t, t, t] := by
  have hQt : Qt w ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.kron_mem C (CActual.one_mem C [t, t]) hQ
  have hA : swapA t ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.kron_mem C (CActual.kron_mem C (CActual.one_mem C [t]) (CActual.siteSwap_mem C t t))
      (CActual.one_mem C [t])
  have hC : swapC t ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.kron_mem C (CActual.siteSwap_mem C t t) (CActual.one_mem C [t, t])
  have hLR : lineMulR t ∈ CActual C [t, t, t, t] [t, t] :=
    CActual.mul_mem C (CActual.kron_mem C (CActual.siteMul_mem C t) (CActual.siteMul_mem C t))
      (CActual.mul_mem C hC hA)
  have hR : ctrlR w ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.mul_mem C (CActual.kron_mem C (CActual.one_mem C [t, t]) hLR)
      (CActual.kron_mem C (copyM_mem w C hQ) (CActual.one_mem C [t, t]))
  have hG : ctrlG w ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.mul_mem C (CActual.kron_mem C (CActual.one_mem C [t, t]) (lineMul_mem w C hQ))
      (CActual.kron_mem C (copyM_mem w C hQ) (CActual.one_mem C [t, t]))
  exact CActual.mul_mem C (CActual.mul_mem C (CActual.mul_mem C hQt (CActual.adj_mem C hR)) hG) hQt

/-- **(R1) on the commutation weights**: `∑_b |Tr((w_b w_a)^* w_a w_b)|² = d n²` for every line. -/
theorem comm_sum {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    (hQ : codeProj w ∈ CActual C [t, t] [t, t]) (hsq : ∀ a, sq w a = (nR t : ℂ))
    {a₀ : Fin d} (hunit : w a₀ = 1) (a : Fin d) :
    ∑ b, Complex.normSq (Tcomm w a b) = (d : ℝ) * (nR t) ^ 2 := by
  have h := Structure.eq_of_r1 C (ctrace_mem w C hQ (Gop_mem w pd hne horth hhom C hQ)) (wv w)
    (wv_orth w hne horth) (lamG w) (lamG_pos w pd hne horth hhom hsq hunit)
    (ctraceG_eq w pd hne horth hhom hsq) a a₀
  have h0 : ∑ b, Complex.normSq (Tcomm w a₀ b) = (d : ℝ) * (nR t) ^ 2 := by
    have : ∀ b, Tcomm w a₀ b = (nR t : ℂ) := fun b => by
      rw [Tcomm, hunit, Matrix.one_mul, Matrix.mul_one]; exact hsq b
    simp only [this, Complex.normSq_ofReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [lamG, lamG] at h
  have hn : (nR t)⁻¹ ^ 4 ≠ 0 := pow_ne_zero _ (inv_ne_zero (nR_pos w hne horth a).ne')
  rw [mul_left_cancel₀ hn h, h0]

/-- **The positions commute**: with the group law `w_a w_b = c(a,b) w_{ab}` of unitaries, every
`ab = ba`. -/
theorem op_comm_lines {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) (hQ : codeProj w ∈ CActual C [t, t] [t, t])
    (hsq : ∀ a, sq w a = (nR t : ℂ)) {a₀ : Fin d} (hunit : w a₀ = 1)
    (unitary : ∀ a, (w a)ᴴ * w a = 1) (op : Fin d → Fin d → Fin d) (c : Fin d → Fin d → ℂ)
    (law : ∀ a b, w a * w b = c a b • w (op a b)) (a b : Fin d) : op a b = op b a := by
  have hn := nR_pos w hne horth a
  have ne : Nonempty (Fin (S.spin t)) := by
    have := hne a₀; rw [hunit] at this
    by_contra h
    apply this; ext i; exact ((not_nonempty_iff.mp h).false i).elim
  have cnorm : ∀ x y, star (c x y) * c x y = 1 := by
    intro x y
    have u1 : (w x * w y)ᴴ * (w x * w y) = 1 := ShiftClock.unitary_mul (unitary x) (unitary y)
    rw [law, conjTranspose_smul, smul_mul_smul_comm, unitary] at u1
    exact smul_left_injective ℂ (one_ne_zero (α := SiteMat S t)) (u1.trans (one_smul ℂ 1).symm)
  have hc : ∀ x y, Complex.normSq (c x y) = 1 := by
    intro x y
    have h1 := cnorm x y
    rw [Complex.star_def, mul_comm, Complex.mul_conj] at h1
    exact_mod_cast h1
  have tr : ∀ x y, trace ((w x)ᴴ * w y) = if x = y then (nR t : ℂ) else 0 := by
    intro x y
    split_ifs with h
    · subst h; exact hsq x
    · exact horth x y h
  have hT : ∀ b', Complex.normSq (Tcomm w a b') = if op a b' = op b' a then (nR t) ^ 2 else 0 := by
    intro b'
    rw [Tcomm, law, law, conjTranspose_smul, smul_mul_smul_comm, trace_smul, tr, smul_eq_mul]
    split_ifs with h1 h2 h2
    · rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mul, Complex.star_def,
        Complex.normSq_conj, hc, hc]
      ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  have hsum := comm_sum w pd hne horth hhom C hQ hsq hunit a
  simp only [hT, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul] at hsum
  have hn2 : (nR t) ^ 2 ≠ 0 := pow_ne_zero _ hn.ne'
  have hcard : ((Finset.univ.filter fun b' => op a b' = op b' a).card : ℝ) = (d : ℝ) :=
    mul_right_cancel₀ hn2 hsum
  have hcard' : (Finset.univ.filter fun b' : Fin d => op a b' = op b' a).card =
      (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast hcard
  have hf : (Finset.univ.filter fun b' : Fin d => op a b' = op b' a) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard'.ge
  have hb : b ∈ Finset.univ.filter fun b' : Fin d => op a b' = op b' a := by
    rw [hf]; exact Finset.mem_univ b
  exact (Finset.mem_filter.mp hb).2

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
