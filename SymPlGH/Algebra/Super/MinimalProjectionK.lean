module

public import SymPlGH.Algebra.Super.GoodField
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# A minimal projection with entries in a good field

For a star subalgebra `S` of `M_n(ℂ)` spanned by matrices with entries in a good field `F`, a
nonzero self-adjoint idempotent `f ∈ S` with entries in `F`, of least rank among those, is minimal:
`f x f ∈ ℂ f` for every `x ∈ S` (`exists_minimalProjectionK`). The spectral projections of a
self-adjoint element with entries in `F` are polynomials in it with coefficients in `F`
(`exists_spectralK`), the characteristic roots lying in `F`.

The argument (least rank, spectral projections) is that of the module
`SymPlGH.Evaluation.Odd.Record.ComplexMinimalIdempotentAlgebraic`, for an arbitrary star
subalgebra and an arbitrary good field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.Super

open Matrix Polynomial
open scoped BigOperators

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A proper subprojection has smaller rank. -/
theorem rank_lt_of_subprojection {E F : Matrix n n ℂ}
    (hEE : E * E = E) (hEF : E * F = F) (hFF : F * F = F) (hFE : F * E = F) (hne : F ≠ E) :
    F.rank < E.rank := by
  simp only [← Matrix.finrank_range_mulVecLin]
  apply Submodule.finrank_lt_finrank_of_lt
  rw [lt_iff_le_and_ne]
  constructor
  · rintro _ ⟨v, rfl⟩
    refine ⟨F *ᵥ v, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, hEF]
  · intro heq
    have hD : E - F ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    obtain ⟨v, hv⟩ : ∃ v, (E - F) *ᵥ v ≠ 0 := by
      by_contra h
      push Not at h
      apply hD
      ext i j
      have := congrFun (h (Pi.single j 1)) i
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    have hw : (E - F) *ᵥ v ∈ LinearMap.range E.mulVecLin :=
      ⟨(E - F) *ᵥ v, by simp only [mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, hEE, hEF]⟩
    rw [← heq] at hw
    obtain ⟨u, hu⟩ := hw
    simp only [mulVecLin_apply] at hu
    have h1 : F *ᵥ ((E - F) *ᵥ v) = (E - F) *ᵥ v := by rw [← hu, mulVec_mulVec, hFF]
    have h2 : F *ᵥ ((E - F) *ᵥ v) = 0 := by
      rw [mulVec_mulVec, Matrix.mul_sub, hFE, hFF, sub_self, zero_mulVec]
    exact hv (h1.symm.trans h2)

/-- If all coefficients of `p` and `q` lie in the field `F.K`, then so do all coefficients of `p *
    q`. -/
theorem coeff_mul_mem {F : GoodField} {p q : ℂ[X]} (hp : ∀ k, p.coeff k ∈ F.K)
    (hq : ∀ k, q.coeff k ∈ F.K) : ∀ k, (p * q).coeff k ∈ F.K := fun k => by
  rw [coeff_mul]; exact F.K.sum_mem fun x _ => F.K.mul_mem (hp x.1) (hq x.2)

/-- A constant polynomial with value in `F.K` has all coefficients in `F.K`. -/
theorem coeff_C_mem {F : GoodField} {c : ℂ} (hc : c ∈ F.K) : ∀ k, (Polynomial.C c).coeff k ∈ F.K :=
  fun k => by rw [coeff_C]; split
              · exact hc
              · exact F.K.zero_mem

/-- For `c` in `F.K`, all coefficients of `X - C c` lie in `F.K`. -/
theorem coeff_X_sub_C_mem {F : GoodField} {c : ℂ} (hc : c ∈ F.K) :
    ∀ k, (X - Polynomial.C c).coeff k ∈ F.K := fun k => by
  rw [coeff_sub, coeff_X, coeff_C]
  refine F.K.sub_mem ?_ ?_
  · split
    · exact F.K.one_mem
    · exact F.K.zero_mem
  · split
    · exact hc
    · exact F.K.zero_mem

/-- **Spectral projections** of a self-adjoint matrix with entries in a good field, as polynomials
in it with coefficients in the field. -/
theorem exists_spectralK (F : GoodField) (H : Matrix n n ℂ) (hHh : Hᴴ = H) (hHK : KMat F H) :
    ∃ (s : Finset ℂ) (P : ℂ → Matrix n n ℂ),
      (∀ μ ∈ s, ∃ p : ℂ[X], (∀ k, p.coeff k ∈ F.K) ∧ P μ = aeval H p) ∧
      (∀ μ, P μ * P μ = P μ) ∧ (∀ μ, (P μ)ᴴ = P μ) ∧ ∑ μ ∈ s, P μ = 1 ∧
      ∀ μ, H * P μ = μ • P μ := by
  classical
  have herm : H.IsHermitian := hHh
  set d : n → ℂ := RCLike.ofReal ∘ herm.eigenvalues with hd
  set φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) herm.eigenvectorUnitary with hφ
  have spec : H = φ (diagonal d) := herm.spectral_theorem
  have dK : ∀ i, d i ∈ F.K := by
    intro i
    refine F.eig_mem H hHK (d i) ?_
    rw [herm.charpoly_eq, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hd])
  set ind : ℂ → n → ℂ := fun μ i => if d i = μ then 1 else 0 with hind
  set P : ℂ → Matrix n n ℂ := fun μ => φ (diagonal (ind μ)) with hP
  set s : Finset ℂ := Finset.univ.image d with hs
  have sK : ∀ ν ∈ s, ν ∈ F.K := by
    intro ν hν
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hν
    exact dK i
  have hsum : ∑ μ ∈ s, P μ = 1 := by
    have h : ∑ μ ∈ s, diagonal (ind μ) = 1 := by
      ext i j
      rw [Matrix.sum_apply, Matrix.one_apply]
      simp only [diagonal_apply, hind]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [Finset.sum_ite_eq]
        simp [hs]
      · simp [hij]
    simp only [hP]
    rw [← map_sum, h, map_one]
  have hHP : ∀ μ, H * P μ = μ • P μ := by
    intro μ
    rw [spec, hP]
    dsimp only
    rw [← map_mul, ← map_smul, diagonal_mul_diagonal]
    congr 1
    ext i j
    simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul, hind]
    by_cases hij : i = j
    · subst hij
      by_cases hμ : d i = μ <;> simp [hμ]
    · simp [hij]
  have hPP : ∀ μ, P μ * P μ = P μ := by
    intro μ
    simp only [hP]
    rw [← map_mul, diagonal_mul_diagonal]
    congr 2
    funext i
    simp only [hind]
    split_ifs <;> simp
  have hPh : ∀ μ, (P μ)ᴴ = P μ := by
    intro μ
    simp only [hP]
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
    congr 2
    funext i
    simp only [hind, Pi.star_apply]
    split_ifs <;> simp
  have hPpoly : ∀ μ ∈ s, ∃ p : ℂ[X], (∀ k, p.coeff k ∈ F.K) ∧ P μ = aeval H p := by
    intro μ hμs
    let p : ℂ[X] := ∏ ν ∈ s.erase μ, (Polynomial.C (μ - ν)⁻¹ * (X - Polynomial.C ν))
    have hpa : ∀ k, p.coeff k ∈ F.K := by
      refine Finset.prod_induction _ (fun q : ℂ[X] => ∀ k, q.coeff k ∈ F.K)
        (fun a b ha hb => coeff_mul_mem ha hb) (coeff_C_mem F.K.one_mem) ?_
      intro ν hν
      have hνs := sK ν (Finset.mem_of_mem_erase hν)
      exact coeff_mul_mem (coeff_C_mem (F.K.inv_mem (F.K.sub_mem (sK μ hμs) hνs)))
        (coeff_X_sub_C_mem hνs)
    have hpe : (fun i => p.eval (d i)) = ind μ := by
      funext i
      simp only [p, eval_prod, eval_mul, eval_C, eval_sub, eval_X, hind]
      by_cases hμ : d i = μ
      · simp only [hμ, ↓reduceIte]
        exact Finset.prod_eq_one fun ν hν => inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hν).symm)
      · simp only [hμ, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hμ, by simp [hs]⟩) (by simp)
    have hdiag : aeval (diagonal d) p = diagonal (ind μ) := by
      change aeval (diagonalAlgHom ℂ d) p = _
      rw [aeval_algHom_apply, aeval_pi_apply]
      simp only [coe_aeval_eq_eval]
      rw [hpe]
      rfl
    exact ⟨p, hpa, by rw [spec, aeval_algHom_apply, hdiag]⟩
  exact ⟨s, P, hPpoly, hPP, hPh, hsum, hHP⟩

/-- Evaluating a polynomial at an element of a matrix subalgebra gives an element of that
    subalgebra. -/
theorem aeval_mem_subalgebra (S : Subalgebra ℂ (Matrix n n ℂ)) {H : Matrix n n ℂ} (hH : H ∈ S)
    (p : ℂ[X]) : aeval H p ∈ S := by
  rw [aeval_eq_sum_range]
  exact S.sum_mem fun k _ => S.smul_mem (S.pow_mem hH k) _

/-- If `H` commutes with `f`, then every polynomial in `H` commutes with `f`. -/
theorem aeval_commute {H f : Matrix n n ℂ} (h : H * f = f * H) (p : ℂ[X]) :
    aeval H p * f = f * aeval H p := by
  rw [aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  exact ((Commute.pow_left h k)).eq

/-- **A minimal projection with entries in a good field.** -/
theorem exists_minimalProjectionK (F : GoodField) (S : Subalgebra ℂ (Matrix n n ℂ))
    (hstar : ∀ x ∈ S, xᴴ ∈ S) (gen : Set (Matrix n n ℂ))
    (hgen : Submodule.span ℂ gen = Subalgebra.toSubmodule S) (hgenK : ∀ x ∈ gen, KMat F x)
    (h1 : (1 : Matrix n n ℂ) ≠ 0) :
    ∃ f ∈ S, f * f = f ∧ fᴴ = f ∧ f ≠ 0 ∧ KMat F f ∧ ∀ x ∈ S, ∃ c : ℂ, f * x * f = c • f := by
  classical
  let Q : Matrix n n ℂ → Prop := fun M => M ∈ S ∧ M * M = M ∧ Mᴴ = M ∧ M ≠ 0 ∧ KMat F M
  have hex : ∃ k, ∃ M, Q M ∧ M.rank = k :=
    ⟨_, 1, ⟨S.one_mem, Matrix.one_mul 1, conjTranspose_one, h1, KMat.one⟩, rfl⟩
  obtain ⟨f, ⟨hfS, hff, hfh, hf0, hfK⟩, hrank⟩ := Nat.find_spec hex
  have hmin : ∀ G, Q G → G * f = G → f * G = G → G = f := by
    intro G hG hGf hfG
    by_contra hne
    have hlt := rank_lt_of_subprojection hff hfG hG.2.1 hGf hne
    have hle := Nat.find_min' hex ⟨G, hG, rfl⟩
    rw [hrank] at hlt
    omega
  -- a self-adjoint `h ∈ f S f` with entries in `F` is a multiple of `f`
  have selfAdj : ∀ h, h ∈ S → hᴴ = h → KMat F h → h * f = h → f * h = h → ∃ c : ℂ, h = c • f := by
    intro h hS hh hK hhf hfh'
    obtain ⟨s, P, hPpoly, hPP, hPh, hsum, hHP⟩ := exists_spectralK F h hh hK
    have hcomm : h * f = f * h := by rw [hhf, hfh']
    have each : ∀ μ ∈ s, P μ * f = 0 ∨ P μ * f = f := by
      intro μ hμ
      obtain ⟨p, hpK, hPp⟩ := hPpoly μ hμ
      have Pc : P μ * f = f * P μ := by rw [hPp]; exact aeval_commute hcomm p
      by_cases h0 : P μ * f = 0
      · exact Or.inl h0
      · right
        refine hmin _ ⟨S.mul_mem (by rw [hPp]; exact aeval_mem_subalgebra S hS p) hfS, ?_, ?_, h0, ?_⟩
          (by rw [Matrix.mul_assoc, hff]) (by rw [← Matrix.mul_assoc, ← Pc, Matrix.mul_assoc, hff])
        · calc P μ * f * (P μ * f) = P μ * (f * P μ) * f := by simp only [Matrix.mul_assoc]
            _ = P μ * (P μ * f) * f := by rw [Pc]
            _ = (P μ * P μ) * (f * f) := by simp only [Matrix.mul_assoc]
            _ = P μ * f := by rw [hPP, hff]
        · rw [conjTranspose_mul, hfh, hPh, ← Pc]
        · exact (hPp ▸ hK.aeval p hpK).mul hfK
    refine ⟨∑ μ ∈ s.filter (fun μ => P μ * f = f), μ, ?_⟩
    calc h = h * f := hhf.symm
      _ = h * (∑ μ ∈ s, P μ) * f := by rw [hsum, Matrix.mul_one]
      _ = ∑ μ ∈ s, μ • (P μ * f) := by
          rw [Matrix.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun μ _ => by rw [hHP, Matrix.smul_mul]
      _ = ∑ μ ∈ s.filter (fun μ => P μ * f = f), μ • f := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rcases each μ hμ with e | e
          · rw [e, smul_zero, ite_eq_right (fun h' => hf0 h'.symm)]
          · rw [e, ite_eq_left rfl]
      _ = _ := by rw [Finset.sum_smul]
  -- an element of `f S f` with entries in `F`
  have kElt : ∀ y, y ∈ S → KMat F y → ∃ c : ℂ, f * y * f = c • f := by
    intro y hyS hyK
    set z := f * y * f with hz
    have zS : z ∈ S := S.mul_mem (S.mul_mem hfS hyS) hfS
    have zK : KMat F z := (hfK.mul hyK).mul hfK
    have zf : z * f = z := by rw [hz, Matrix.mul_assoc, hff]
    have fz : f * z = z := by rw [hz, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hff]
    have zhf : zᴴ * f = zᴴ := by rw [← fz, conjTranspose_mul, hfh, Matrix.mul_assoc, hff]
    have fzh : f * zᴴ = zᴴ := by rw [← zf, conjTranspose_mul, hfh, ← Matrix.mul_assoc, hff]
    have half : (1 / 2 : ℂ) ∈ F.K := by simp
    have ihalf : (Complex.I / 2) ∈ F.K := by
      rw [div_eq_mul_one_div]; exact F.K.mul_mem F.I_mem half
    obtain ⟨c₁, h₁⟩ := selfAdj ((1 / 2 : ℂ) • (z + zᴴ)) (S.smul_mem (S.add_mem zS (hstar z zS)) _)
      (by rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]; simp)
      ((zK.add zK.conjTranspose).smul half)
      (by rw [Matrix.smul_mul, Matrix.add_mul, zf, zhf])
      (by rw [Matrix.mul_smul, Matrix.mul_add, fz, fzh])
    obtain ⟨c₂, h₂⟩ := selfAdj ((Complex.I / 2) • (zᴴ - z)) (S.smul_mem (S.sub_mem (hstar z zS) zS) _)
      (by
        rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
        have : star (Complex.I / 2) = -(Complex.I / 2) := by simp [Complex.conj_I]; ring
        rw [this, neg_smul, ← smul_neg, neg_sub])
      ((zK.conjTranspose.sub zK).smul ihalf)
      (by rw [Matrix.smul_mul, Matrix.sub_mul, zf, zhf])
      (by rw [Matrix.mul_smul, Matrix.mul_sub, fz, fzh])
    refine ⟨c₁ + Complex.I * c₂, ?_⟩
    have e : z = (1 / 2 : ℂ) • (z + zᴴ) + Complex.I • ((Complex.I / 2) • (zᴴ - z)) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination (-(zᴴ a b - z a b) / 2) * Complex.I_sq
    rw [e, h₁, h₂, smul_smul, ← add_smul]
  -- all of `S`, by linearity
  refine ⟨f, hfS, hff, hfh, hf0, hfK, fun x hx => ?_⟩
  have hx' : x ∈ Submodule.span ℂ gen := by rw [hgen]; exact hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    have hyS : y ∈ S := by
      have : y ∈ Subalgebra.toSubmodule S := hgen ▸ Submodule.subset_span hy
      exact this
    exact kElt y hyS (hgenK y hy)
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb iha ihb =>
    obtain ⟨c, hc⟩ := iha
    obtain ⟨c', hc'⟩ := ihb
    exact ⟨c + c', by rw [Matrix.mul_add, Matrix.add_mul, hc, hc', add_smul]⟩
  | smul t a ha iha =>
    obtain ⟨c, hc⟩ := iha
    exact ⟨t * c, by rw [Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul]⟩

end SymPlGH.Algebra.Super
