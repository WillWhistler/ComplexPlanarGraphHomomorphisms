module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.SlotSplit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The partial trace over a site in front of a word

See Lemma 15.21.

The cup `m^*(1) = Σ E_{ab} ⊗ E_{ba}` of a site pairs each matrix unit with its transpose; bending the
first leg of an operator `O` on `t :: w` with it and its adjoint is the ordinary partial trace over the
site (`ptraceS_apply`), an actual operation (`ptraceS_mem`), positive on projections
(`ptraceS_posSemidef`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped ComplexOrder
open PlanarCounting.Statement (ExactFieldPresentation)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- The cup of the site `t` tensored with the word `w`. -/
def cupT (t : Fin S.types) (w : List (Fin S.types)) :
    Matrix (WordSiteIdx S ([t] ++ ([t] ++ w))) (WordSiteIdx S w) ℂ :=
  (siteKron (cupC t) (1 : SiteMatrix ℂ S w w)).submatrix
    (fun x : WordSiteIdx S ([t] ++ ([t] ++ w)) => x) (fun x : WordSiteIdx S w => x)

/-- The cup map inserting two copies of letter `t` is actual. -/
theorem cupT_mem (C : ActualCollection L S conj) (t : Fin S.types) (w : List (Fin S.types)) :
    cupT t w ∈ CActual C w ([t] ++ ([t] ++ w)) :=
  CActual.kron_mem C (cupC_mem C t) (CActual.one_mem C w)

/-- Entry formula for the cup map: a Kronecker delta pairing the inserted spins and fixing the
    rest. -/
theorem cupT_apply (t : Fin S.types) (w : List (Fin S.types)) (a b c d : Fin (S.spin t))
    (y y' : WordSiteIdx S w) :
    cupT t w (((a, b), ((c, d), y)) : WordSiteIdx S ([t] ++ ([t] ++ w))) y' =
      if b = c ∧ a = d ∧ y = y' then 1 else 0 := by
  change cupC t ((a, b), ((c, d), ())) () * (1 : SiteMatrix ℂ S w w) y y' = _
  rw [cupC_apply, Matrix.one_apply]
  by_cases h : b = c ∧ a = d
  · simp only [h, and_self, ↓reduceIte, one_mul, true_and]
  · have : ¬ (b = c ∧ a = d ∧ y = y') := fun h' => h ⟨h'.1, h'.2.1⟩
    simp only [h, ↓reduceIte, zero_mul, this]

/-- **The partial trace over the site in front.** -/
def ptraceS (t : Fin S.types) (w : List (Fin S.types))
    (O : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ) :
    Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ :=
  mulW (B := WordSiteIdx S ([t] ++ ([t] ++ w)))
    (mulW (B := WordSiteIdx S ([t] ++ ([t] ++ w))) (cupT t w)ᴴ (siteKron (1 : SiteMatrix ℂ S [t] [t]) O))
    (cupT t w)

/-- The partial trace over a front site of an actual map is actual. -/
theorem ptraceS_mem (C : ActualCollection L S conj) (t : Fin S.types) (w : List (Fin S.types))
    {O : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ}
    (hO : O ∈ CActual C ([t] ++ w) ([t] ++ w)) : ptraceS t w O ∈ CActual C w w :=
  CActual.mul_mem C (CActual.mul_mem C (CActual.adj_mem C (cupT_mem C t w))
    (CActual.kron_mem C (CActual.one_mem C [t]) hO)) (cupT_mem C t w)

/-- Contracting with the cup on a site picks out the diagonal. -/
theorem sum_mul_cupT (t : Fin S.types) (w : List (Fin S.types))
    (f : WordSiteIdx S ([t] ++ ([t] ++ w)) → ℂ) (y : WordSiteIdx S w) :
    ∑ j, f j * cupT t w j y = ∑ z : SiteIdx S t,
      f ((z, ((z.2, z.1), y)) : WordSiteIdx S ([t] ++ ([t] ++ w))) := by
  classical
  change ∑ j : SiteIdx S t × (SiteIdx S t × WordSiteIdx S w), f j * cupT t w j y = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (z.2, z.1)]
  · rw [Finset.sum_eq_single y]
    · obtain ⟨a, b⟩ := z
      rw [cupT_apply]; simp
    · intro y'' _ hy
      obtain ⟨a, b⟩ := z
      rw [cupT_apply]; simp [hy]
    · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun y'' _ => ?_
    obtain ⟨a, b⟩ := z
    obtain ⟨c1, c2⟩ := c
    rw [cupT_apply]
    have : ¬ (b = c1 ∧ a = c2 ∧ y'' = y) := by
      rintro ⟨rfl, rfl, -⟩; exact hc rfl
    simp [this]
  · simp

/-- **The partial trace over the site on coordinates.** -/
theorem ptraceS_apply (t : Fin S.types) (w : List (Fin S.types))
    (O : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ) (y y' : WordSiteIdx S w) :
    ptraceS t w O y y' = ∑ x : SiteIdx S t, O ((x, y) : WordSiteIdx S (t :: w)) ((x, y') : WordSiteIdx S (t :: w)) := by
  classical
  have hstar : ∀ j, star (cupT t w j y) = cupT t w j y := by
    intro j
    obtain ⟨⟨a, b⟩, ⟨⟨c, d⟩, y''⟩⟩ := j
    rw [cupT_apply]; split_ifs <;> simp
  simp only [ptraceS, mulW, Matrix.mul_apply, conjTranspose_apply, hstar]
  simp_rw [mul_comm (cupT t w _ y)]
  simp_rw [sum_mul_cupT t w _ y]
  rw [sum_mul_cupT t w _ y']
  rw [Finset.sum_comm]
  have hK : ∀ (z z' : SiteIdx S t), siteKron (1 : SiteMatrix ℂ S [t] [t]) O
      ((z, ((z.2, z.1), y)) : WordSiteIdx S ([t] ++ ([t] ++ w)))
      ((z', ((z'.2, z'.1), y')) : WordSiteIdx S ([t] ++ ([t] ++ w))) =
      (if z = z' then 1 else 0) * O (((z.2, z.1), y) : WordSiteIdx S (t :: w)) (((z'.2, z'.1), y') : WordSiteIdx S (t :: w)) := by
    intro z z'
    change (1 : SiteMatrix ℂ S [t] [t]) (z, ()) (z', ()) * _ = _
    rw [Matrix.one_apply]
    by_cases h : z = z'
    · subst h; simp only [↓reduceIte, one_mul]; rfl
    · have : ¬ ((z, ()) : WordSiteIdx S [t]) = (z', ()) := fun e => h (congrArg Prod.fst e)
      simp [h, this]
  simp only [hK, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun z => rfl)

/-- The partial trace over a front site of an orthogonal projection is positive semidefinite. -/
theorem ptraceS_posSemidef (t : Fin S.types) (w : List (Fin S.types))
    {O : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ} (hOO : O * O = O)
    (hOh : Oᴴ = O) : (ptraceS t w O).PosSemidef := by
  have hK : mulW (B := WordSiteIdx S ([t] ++ ([t] ++ w))) (siteKron (1 : SiteMatrix ℂ S [t] [t]) O)
      (siteKron (1 : SiteMatrix ℂ S [t] [t]) O) = siteKron (1 : SiteMatrix ℂ S [t] [t]) O := by
    rw [siteKron_mul]
    unfold mulW
    rw [Matrix.one_mul, hOO]
  have hKh : (siteKron (1 : SiteMatrix ℂ S [t] [t]) O)ᴴ = siteKron (1 : SiteMatrix ℂ S [t] [t]) O := by
    rw [siteKron_conjTranspose, conjTranspose_one, hOh]
  have e : ptraceS t w O = (mulW (B := WordSiteIdx S ([t] ++ ([t] ++ w)))
      (siteKron (1 : SiteMatrix ℂ S [t] [t]) O) (cupT t w))ᴴ *
      mulW (B := WordSiteIdx S ([t] ++ ([t] ++ w))) (siteKron (1 : SiteMatrix ℂ S [t] [t]) O) (cupT t w) := by
    unfold mulW at hK ⊢
    rw [conjTranspose_mul, hKh, ptraceS]
    unfold mulW
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (siteKron (1 : SiteMatrix ℂ S [t] [t]) O), hK]
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
