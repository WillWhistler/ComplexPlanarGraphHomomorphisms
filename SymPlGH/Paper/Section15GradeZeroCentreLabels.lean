module

public import SymPlGH.Paper.Section15CentreNumberingFibre

/-!
# Lemma 15.63, the centre: in signed coordinates an even equality structure whose labels are the summands

Let `A` be a special dagger Frobenius algebra of a symmetric monoidal dagger category, read in a unitary super fibre
`ω` (signed coordinates), with the standard norm of its unit, a nonzero fibre and finitely many power rays of the
reading of the diagram `G = Z μ (Z ⊗ Z) μ^* Z` (the hypotheses under which the projection `Z` onto the centre exists).
In the coordinates `A` is a sum of graded-simple summands; let `z_a` be their units.

* `centre_equalityStructure_of_reading`: **the centre is an even equality structure whose labels are the
  summands**: the units `z_a` are even and central, orthogonal idempotents with the sum `1`, nonzero, and every even
  central element is a combination of them (they are the units of the summands); they are orthogonal of squared norm
  `d`, the dimension of every summand; the reading of the arrow `Z` is the orthogonal projection onto their span; and
  with `m_Z = d^{1/2} μ` and `u_Z = d^{-1/2} η` the vectors `e_a = d^{-1/2} z_a` are an orthonormal basis of the
  centre copied by the product, `m_Z (e_a ⊗ e_b) = [a = b] e_a`, with `Σ_a e_a = u_Z`; the cup `K = d (Z ⊗ 1) μ^* η`
  of the centre reads as `Σ_a z_a ⊗ z_a`; the trace of the reading of `Z` is the number of labels `r`; the fibre has
  dimension `r d`; and the column `μ^* (1 ⊗ Z) μ` is `d⁻¹`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix
open SymPlGH.Evaluation.Symmetric SymPlGH.Algebra.SuperStar SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

universe u v

section Normalised

/-- The square of `d^{1/2}` is `d`. -/
theorem sqrtNat_mul_self (d : ℕ) : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem sqrtNat_ne_zero {d : ℕ} (hd : 0 < d) : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
  have h : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  exact_mod_cast h.ne'

theorem sqrtNat_star (d : ℕ) : star ((Real.sqrt d : ℝ) : ℂ) = ((Real.sqrt d : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

/-- Orthogonal vectors of squared norm `d`, divided by `d^{1/2}`, are orthonormal. -/
theorem normalised_orthonormal {ι V : Type} [DecidableEq ι] [Fintype V] {z : ι → V → ℂ} {d : ℕ} (hd : 0 < d)
    (h : ∀ a b, star (z a) ⬝ᵥ z b = if a = b then (d : ℂ) else 0) (a b : ι) :
    star (((Real.sqrt d : ℝ) : ℂ)⁻¹ • z a) ⬝ᵥ (((Real.sqrt d : ℝ) : ℂ)⁻¹ • z b) = if a = b then 1 else 0 := by
  have hs := sqrtNat_mul_self d
  rw [star_smul, smul_dotProduct, dotProduct_smul, h, star_inv₀, sqrtNat_star]
  split_ifs
  · rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, hs, inv_mul_cancel₀ (by exact_mod_cast hd.ne')]
  · simp

/-- Orthogonal idempotents for a product `M`, divided by `d^{1/2}`, are copied by `d^{1/2} M`. -/
theorem normalised_copied {ι V W : Type} [DecidableEq ι] [Fintype V] (M : Matrix W (V × V) ℂ)
    {z : ι → V → ℂ} {zw : ι → W → ℂ} {d : ℕ} (hd : 0 < d)
    (h : ∀ a b, M *ᵥ vecTensor (z a) (z b) = if a = b then zw a else 0) (a b : ι) :
    ((Real.sqrt d : ℝ) : ℂ) • (M *ᵥ vecTensor (((Real.sqrt d : ℝ) : ℂ)⁻¹ • z a) (((Real.sqrt d : ℝ) : ℂ)⁻¹ • z b)) =
      if a = b then ((Real.sqrt d : ℝ) : ℂ)⁻¹ • zw a else 0 := by
  have hs0 := sqrtNat_ne_zero hd
  rw [vecTensor_smul_left, vecTensor_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, h, smul_smul, smul_smul]
  split_ifs
  · congr 1
    field_simp
  · simp

end Normalised

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S} (ω : UnitarySuperFibre S e)

/-- **The centre of `A`, read in the fibre `ω`, is an even equality structure whose labels are the summands**: there
are `r > 0` units `z_a` of the summands, of one dimension `d > 0`: even, central, orthogonal idempotents with the sum
`1`, nonzero, spanning the even centre; orthogonal of squared norm `d`; the reading of `Z` is the projection onto their
span; `e_a = d^{-1/2} z_a` is an orthonormal basis copied by `m_Z = d^{1/2} μ` with `Σ_a e_a = d^{-1/2} η`; the cup of
the centre reads as `Σ_a z_a ⊗ z_a`; the reading of `Z` has the trace `r`; the fibre has dimension `r d`; and
`μ^* (1 ⊗ Z) μ = d⁻¹`. -/
abbrev CentreEqualityStructure (A : FrobeniusAlgebra e) : Prop :=
    ∃ (r d : ℕ) (z : Fin r → Fin (ω.n A.obj) → ℂ), 0 < r ∧ 0 < d ∧
      (∀ a, ω.γ A.obj *ᵥ z a = z a) ∧
      (∀ a y, fibreMul ω A y (z a) = fibreMul ω A (z a) y) ∧
      (∀ a b, fibreMul ω A (z a) (z b) = if a = b then z a else 0) ∧
      (∀ a, z a ≠ 0) ∧
      ∑ a, z a = fibreCol ω A.unit ∧
      (∀ t, ω.γ A.obj *ᵥ t = t → (∀ y, fibreMul ω A y t = fibreMul ω A t y) →
        ∃ c : Fin r → ℂ, t = ∑ a, c a • z a) ∧
      (∀ a b, star (z a) ⬝ᵥ z b = if a = b then (d : ℂ) else 0) ∧
      (∀ x, ω.map (sepMor e A.mul A.unit) *ᵥ x = ∑ a, (((d : ℂ))⁻¹ * (star (z a) ⬝ᵥ x)) • z a) ∧
      (∀ a b, star (((Real.sqrt d : ℝ) : ℂ)⁻¹ • z a) ⬝ᵥ (((Real.sqrt d : ℝ) : ℂ)⁻¹ • z b) =
        if a = b then 1 else 0) ∧
      (∀ a b, ((Real.sqrt d : ℝ) : ℂ) • fibreMul ω A (((Real.sqrt d : ℝ) : ℂ)⁻¹ • z a)
          (((Real.sqrt d : ℝ) : ℂ)⁻¹ • z b) = if a = b then ((Real.sqrt d : ℝ) : ℂ)⁻¹ • z a else 0) ∧
      ∑ a, ((Real.sqrt d : ℝ) : ℂ)⁻¹ • z a = ((Real.sqrt d : ℝ) : ℂ)⁻¹ • fibreCol ω A.unit ∧
      fibreCol ω (centreControl A (d : ℂ)) = ω.J A.obj A.obj *ᵥ ∑ a, vecTensor (z a) (z a) ∧
      (ω.map (sepMor e A.mul A.unit)).trace = (r : ℂ) ∧
      ω.n A.obj = r * d ∧
      e.adjoint A.mul ≫ (A.obj ◁ sepMor e A.mul A.unit) ≫ A.mul = ((d : ℂ))⁻¹ • 𝟙 A.obj

open FinSuperStarAlgebra in
/-- **The centre read in signed coordinates is an even equality structure whose labels are the summands**
(Lemma 15.63): under the hypotheses of the centre projection, the units `z_a` of the summands are even, central,
orthogonal idempotents with the sum `1`, nonzero, and span the even centre; they are orthogonal of squared norm `d`;
the reading of `Z` is the projection onto their span; `e_a = d^{-1/2} z_a` is an orthonormal basis of the centre,
copied by `m_Z = d^{1/2} μ`, with `Σ_a e_a = u_Z = d^{-1/2} η`; the cup of the centre reads as `Σ_a z_a ⊗ z_a`; the
reading of `Z` has the trace `r`; the fibre has dimension `r d`; and `μ^* (1 ⊗ Z) μ = d⁻¹`. -/
theorem centre_equalityStructure_of_reading (A : FrobeniusAlgebra e)
    (hnorm : A.unit ≫ e.adjoint A.unit = (ω.n A.obj : ℂ) • 𝟙 (𝟙_ S)) (hpos : ω.n A.obj ≠ 0)
    (hG : FinitePowerRays (ω.map (centreDiagram A))) :
    CentreEqualityStructure ω A := by
  have hclos := ω.closure_of_unitNorm A.mul_assoc A.unit_mul A.mul_unit A.special A.frobenius hnorm
  obtain ⟨F, hN, hm, hu, hγ⟩ := ω.exists_frobeniusReading_of_closure A.mul A.unit A.mul_assoc A.unit_mul
    A.mul_unit A.special A.frobenius hclos
  have hsep := ω.sep_eq_map_sepMor A.mul A.unit F hN hm hu hγ
  obtain ⟨N, γ, mB, uB, st, γ_invol, γ_herm, assoc, unit_left, unit_right, even, star_mul, star_star,
    star_even, trace, form⟩ := F
  dsimp only at hN hm hu hγ
  subst hN
  simp only [Fin.cast_eq_self] at hm hu hγ hsep
  have em : mB = ω.map A.mul * ω.J A.obj A.obj := by ext k ⟨i, j⟩; exact hm k i j
  have eγ : γ = ω.γ A.obj := by ext k l; exact hγ k l
  have eu : uB = fibreCol ω A.unit := funext hu
  subst em eγ eu
  set F : FinSuperStarAlgebra := ⟨ω.n A.obj, ω.γ A.obj, ω.map A.mul * ω.J A.obj A.obj, fibreCol ω A.unit, st,
    γ_invol, γ_herm, assoc, unit_left, unit_right, even, star_mul, star_star, star_even, trace, form⟩ with hF
  have hJ1 := (ω.j_unitary A.obj A.obj).1
  have hJ2 := (ω.j_unitary A.obj A.obj).2
  have hZ : ω.map (sepMor e A.mul A.unit) = F.sep := by ext k l; exact (hsep k l).symm
  have hmul : ω.map A.mul = F.m * (ω.J A.obj A.obj)ᴴ := by
    change ω.map A.mul = ω.map A.mul * ω.J A.obj A.obj * (ω.J A.obj A.obj)ᴴ
    rw [Matrix.mul_assoc, hJ2, Matrix.mul_one]
  have hadj : ω.map (e.adjoint A.mul) = ω.J A.obj A.obj * F.mᴴ := by
    rw [ω.map_adjoint, hmul, conjTranspose_mul, conjTranspose_conjTranspose]
  have hsp : F.m * F.mᴴ = 1 := by
    change (ω.map A.mul * ω.J A.obj A.obj) * (ω.map A.mul * ω.J A.obj A.obj)ᴴ = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ω.J A.obj A.obj), hJ2, Matrix.one_mul,
      ← ω.map_adjoint, ← ω.map_comp, A.special, ω.map_id]
  have htensor : ∀ f g : A.obj ⟶ A.obj, ω.map (f ⊗ₘ g) =
      ω.J A.obj A.obj * (ω.map f ⊗ₖ ω.map g) * (ω.J A.obj A.obj)ᴴ := fun f g => by
    rw [← ω.j_natural, Matrix.mul_assoc, hJ2, Matrix.mul_one]
  have hGF : ω.map (centreDiagram A) = F.centreG := by
    unfold centreDiagram
    simp only [ω.map_comp, hZ, hmul, hadj, htensor]
    rw [FinSuperStarAlgebra.centreG]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ω.J A.obj A.obj)ᴴ (ω.J A.obj A.obj), hJ1, Matrix.one_mul,
      ← Matrix.mul_assoc (ω.J A.obj A.obj)ᴴ (ω.J A.obj A.obj), hJ1, Matrix.one_mul]
  have hcol : ω.map (e.adjoint A.mul ≫ (A.obj ◁ sepMor e A.mul A.unit) ≫ A.mul) =
      F.m * ((1 : Matrix (Fin F.N) (Fin F.N) ℂ) ⊗ₖ F.sep) * F.mᴴ := by
    simp only [ω.map_comp, ω.map_whiskerLeft_eq, hZ, hmul, hadj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ω.J A.obj A.obj)ᴴ (ω.J A.obj A.obj), hJ1, Matrix.one_mul,
      ← Matrix.mul_assoc (ω.J A.obj A.obj)ᴴ (ω.J A.obj A.obj), hJ1, Matrix.one_mul]
  -- the blocks, all of one dimension
  obtain ⟨Zb⟩ := FinSuperStarAlgebra.nonempty_evenBlocks F
  have hr : Zb.r ≠ 0 := by
    intro h0
    have hu0 := FinSuperStarAlgebra.u_ne_zero (A := F) hpos
    rw [← Zb.sum] at hu0
    apply hu0
    have : IsEmpty (Fin Zb.r) := by rw [h0]; exact Fin.isEmpty'
    exact Finset.sum_of_isEmpty _
  let l₀ : Fin Zb.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have hd : ∀ l, Zb.k l = Zb.k l₀ := fun l => Zb.k_eq_of_powers hsp (hGF ▸ hG) l l₀
  have hinner : ∀ a b, star (Zb.z a) ⬝ᵥ Zb.z b = if a = b then ((Zb.k l₀ : ℕ) : ℂ) else 0 := by
    intro a b
    have h := Zb.inner_z a b
    rw [Zb.τ_z hsp, hd a] at h
    exact h
  have horth : ∀ a b, (ω.map A.mul * ω.J A.obj A.obj) *ᵥ vecTensor (Zb.z a) (Zb.z b) =
      if a = b then Zb.z a else 0 := fun a b => Zb.orth a b
  have hk0 : 0 < Zb.k l₀ := Zb.k_pos hsp l₀
  refine ⟨Zb.r, Zb.k l₀, Zb.z, Nat.pos_of_ne_zero hr, hk0, fun a => (Zb.central a).1,
    fun a y => (Zb.central a).2 y, Zb.orth, Zb.ne, Zb.sum, fun t h1 h2 => Zb.span t ⟨h1, h2⟩, hinner,
    fun x => ?_, normalised_orthonormal hk0 hinner, normalised_copied _ hk0 horth, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hZ, Zb.sep_mulVec hsp]
    simp only [hd]
    rfl
  · rw [← Finset.smul_sum]
    exact congrArg _ Zb.sum
  · -- the reading of the centre control
    funext ij
    have hc : ω.map (centreControl A (Zb.k l₀ : ℂ)) =
        (Zb.k l₀ : ℂ) • (ω.J A.obj A.obj * ((F.sep ⊗ₖ (1 : Matrix (Fin F.N) (Fin F.N) ℂ)) * (F.mᴴ *
          ω.map A.unit))) := by
      unfold centreControl
      rw [map_smul, ω.map_comp, ω.map_comp, ω.map_whiskerRight_eq, hZ, hadj]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ω.J A.obj A.obj)ᴴ (ω.J A.obj A.obj), hJ1, Matrix.one_mul]
    have hu' : (fun k => ω.map A.unit k ω.unitIdx) = F.u := rfl
    have hv : (fun k => (F.mᴴ * ω.map A.unit) k ω.unitIdx) = F.mᴴ *ᵥ F.u := by
      funext k; rfl
    have hsum := sep_one_mH_u Zb hsp
    simp only [hd] at hsum
    have hk : (Zb.k l₀ : ℂ) ≠ 0 := by exact_mod_cast (Zb.k_pos hsp l₀).ne'
    unfold fibreCol
    rw [hc, Matrix.smul_apply]
    change (Zb.k l₀ : ℂ) • ((ω.J A.obj A.obj *ᵥ ((F.sep ⊗ₖ (1 : Matrix (Fin F.N) (Fin F.N) ℂ)) *ᵥ
      (F.mᴴ *ᵥ F.u))) ij) = _
    rw [hsum, ← Finset.smul_sum, mulVec_smul, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hk, one_smul]
  · rw [hZ]; exact Zb.trace_sep hsp
  · have h := N_eq_sum_k Zb hsp
    simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact_mod_cast h
  · apply ω.injective
    rw [hcol, Zb.column_eq hsp hd, map_smul, ω.map_id]


end SymPlGH.Paper.Section15
