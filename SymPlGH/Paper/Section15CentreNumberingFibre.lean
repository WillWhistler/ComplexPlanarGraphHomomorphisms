module

public import SymPlGH.Evaluation.Odd.Structure.VacuumCentreFibreCount
public import SymPlGH.Algebra.SuperStar.SepTrace

/-!
# The centre of a vacuum read in its super fibre: the copying structure of a finite set

Let `A` be a special dagger Frobenius algebra of a symmetric monoidal dagger category with a unitary super fibre
`ω`, with the standard norm of its unit, a nonzero fibre and finitely many power rays of the reading of the diagram
`G = Z μ (Z ⊗ Z) μ^* Z` (the hypotheses under which the centre projection `Z` of a vacuum exists, Section 15). Then
`ω` reads the centre of `A` as the copying structure of a finite set `I`:

* `centrePoints_of_reading`: there are `r = |I|` vectors `z_a` of the fibre of `A`, even and central for the
  product, orthogonal idempotents summing to the unit, all of squared norm `d_B` (the common dimension of the
  blocks). The reading of `Z` is the orthogonal projection onto their span, `Z x = Σ_a d_B⁻¹ ⟨z_a, x⟩ z_a`; the
  reading of the centre control `K = d_B (Z ⊗ 1) μ^* η` (`centreControl`) is `Σ_a z_a ⊗ z_a`; the trace of the
  reading of `Z` is `r`; and the fibre of `A` has dimension `r d_B`.

The vectors `z_a` are not arrows of the category; the arrows `Z`, `K` and the product carry them.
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

section Algebra

open FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra} (Z : A.EvenBlocks) (hsp : A.m * A.mᴴ = 1)
include hsp

/-- The column of the unit with the centre on the first leg: `(sep ⊗ 1) mᴴ u = Σ_l k_l⁻¹ z_l ⊗ z_l`. -/
theorem sep_one_mH_u :
    (A.sep ⊗ₖ (1 : Matrix (Fin A.N) (Fin A.N) ℂ)) *ᵥ (A.mᴴ *ᵥ A.u) =
      ∑ l, ((Z.k l : ℂ))⁻¹ • vecTensor (Z.z l) (Z.z l) := by
  refine vec2_ext fun a b => ?_
  have h1 : inner (vecTensor a b) ((A.sep ⊗ₖ (1 : Matrix (Fin A.N) (Fin A.N) ℂ)) *ᵥ (A.mᴴ *ᵥ A.u)) =
      inner (vecTensor b a) (((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ A.sep) *ᵥ (A.mᴴ *ᵥ A.u)) := by
    simp only [inner_kron_mulVec, conjTranspose_one, one_mulVec, sep_conjTranspose]
    rw [inner_vecTensor_mH, inner_vecTensor_mH, (sep_evenCentral a).2 b]
  rw [h1, Z.one_sep_mH hsp, inner_sum_right', inner_sum_right']
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_right', inner_smul_right', inner_vecTensor, inner_vecTensor, one_mul']
  ring

/-- The dimension of a special algebra is the sum of the dimensions of its blocks. -/
theorem N_eq_sum_k : (A.N : ℂ) = ∑ l, (Z.k l : ℂ) := by
  have h : (1 : Matrix (Fin A.N) (Fin A.N) ℂ) = ∑ l, A.leftMat (Z.z l) := by
    rw [← map_sum, Z.sum, leftMat_u]
  have ht := congrArg Matrix.trace h
  rw [trace_one, Fintype.card_fin, trace_sum] at ht
  rw [ht]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Z.range l, Matrix.trace_mul_comm, Z.iso l, trace_one, Fintype.card_fin]

end Algebra

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S}

/-- **The centre control** `K = d (Z ⊗ 1) μ^* η` of an algebra object, `Z` its separability morphism (the Z
control of a vacuum with its centre projection, `VacuumCentre.zControl`, when the self-passage is the symmetry). -/
def centreControl (A : FrobeniusAlgebra e) (d : ℂ) : 𝟙_ S ⟶ A.obj ⊗ A.obj :=
  d • ((A.unit ≫ e.adjoint A.mul) ≫ (sepMor e A.mul A.unit ▷ A.obj))

/-- The centre control of a vacuum whose self-passage is the symmetry is its Z control. -/
theorem zControl_eq_centreControl (V : VacuumCentre e) (hself : V.self.map = (β_ V.obj V.obj).hom) :
    V.zControl = centreControl V.toFrobeniusAlgebra (V.dB : ℂ) := by
  have hZ : sepMorW e V.mul V.unit V.self.map = sepMor e V.mul V.unit := by rw [hself]; rfl
  unfold VacuumCentre.zControl centreControl
  rw [hZ]

variable (ω : UnitarySuperFibre S e)

/-- The product of an algebra object read in the fibre, `x y = ω(μ) J (x ⊗ y)`. -/
def fibreMul (A : FrobeniusAlgebra e) (x y : Fin (ω.n A.obj) → ℂ) : Fin (ω.n A.obj) → ℂ :=
  (ω.map A.mul * ω.J A.obj A.obj) *ᵥ vecTensor x y

/-- The column of a state read in the fibre. -/
def fibreCol {X : S} (f : 𝟙_ S ⟶ X) : Fin (ω.n X) → ℂ := fun k => ω.map f k ω.unitIdx

/-- **The centre of an algebra read in the super fibre is the copying structure of a finite set** (Section 15:
the centre `Z` of the vacuum, numbered without a basis): under the hypotheses of the centre projection, there are
`r` vectors `z_a` of the fibre, even, central, orthogonal idempotents with sum the unit and squared norm `d`, the
reading of `Z` is the projection `x ↦ Σ_a d⁻¹ ⟨z_a, x⟩ z_a`, the centre control reads as `Σ_a z_a ⊗ z_a`, the
trace of the reading of `Z` is `r`, the fibre has dimension `r d`, and the column `μ^* (1 ⊗ Z) μ` is `d⁻¹`. -/
theorem centrePoints_of_reading (A : FrobeniusAlgebra e)
    (hnorm : A.unit ≫ e.adjoint A.unit = (ω.n A.obj : ℂ) • 𝟙 (𝟙_ S)) (hpos : ω.n A.obj ≠ 0)
    (hG : FinitePowerRays (ω.map (centreDiagram A))) :
    ∃ (r d : ℕ) (z : Fin r → Fin (ω.n A.obj) → ℂ), 0 < r ∧ 0 < d ∧
      (∀ a, ω.γ A.obj *ᵥ z a = z a) ∧
      (∀ a y, fibreMul ω A y (z a) = fibreMul ω A (z a) y) ∧
      (∀ a b, fibreMul ω A (z a) (z b) = if a = b then z a else 0) ∧
      ∑ a, z a = fibreCol ω A.unit ∧
      (∀ a, star (z a) ⬝ᵥ z a = (d : ℂ)) ∧
      (∀ x, ω.map (sepMor e A.mul A.unit) *ᵥ x = ∑ a, (((d : ℂ))⁻¹ * (star (z a) ⬝ᵥ x)) • z a) ∧
      fibreCol ω (centreControl A (d : ℂ)) = ω.J A.obj A.obj *ᵥ ∑ a, vecTensor (z a) (z a) ∧
      (ω.map (sepMor e A.mul A.unit)).trace = (r : ℂ) ∧
      ω.n A.obj = r * d ∧
      e.adjoint A.mul ≫ (A.obj ◁ sepMor e A.mul A.unit) ≫ A.mul = ((d : ℂ))⁻¹ • 𝟙 A.obj := by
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
  refine ⟨Zb.r, Zb.k l₀, Zb.z, Nat.pos_of_ne_zero hr, Zb.k_pos hsp l₀, fun a => (Zb.central a).1,
    fun a y => (Zb.central a).2 y, Zb.orth, Zb.sum, fun a => ?_, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · have h := Zb.inner_z a a
    rw [ite_eq_left rfl, Zb.τ_z hsp, hd a] at h
    exact h
  · rw [hZ, Zb.sep_mulVec hsp]
    simp only [hd]
    rfl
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

/-- **The unit norm of a vacuum with its centre, read in the super fibre** (Section 15, the centre numbered
without a basis): for a vacuum with its centre projection whose self-passage is the symmetry, with the standard unit
norm `ηᴴ η = n`, a nonzero fibre and finite power rays of `G`, there is `r > 0`, the trace of the reading of `Z`
(the number of points of the centre), with `n = r d_B` and `ηᴴ η = r d_B`. So the unit of the centre,
`d_B^(-1/2) η`, has squared norm `r`. -/
theorem centreUnit_norm_of_reading (V : VacuumCentre e) (hself : V.self.map = (β_ V.obj V.obj).hom)
    (hnorm : V.unit ≫ e.adjoint V.unit = (ω.n V.obj : ℂ) • 𝟙 (𝟙_ S)) (hpos : ω.n V.obj ≠ 0)
    (hG : FinitePowerRays (ω.map (centreDiagram V.toFrobeniusAlgebra))) :
    ∃ r : ℕ, 0 < r ∧ (ω.map (sepMor e V.mul V.unit)).trace = (r : ℂ) ∧
      (ω.n V.obj : ℂ) = (r : ℂ) * (V.dB : ℂ) ∧
      V.unit ≫ e.adjoint V.unit = ((r : ℂ) * (V.dB : ℂ)) • 𝟙 (𝟙_ S) ∧
      (((Real.sqrt V.dB : ℝ) : ℂ)⁻¹ • V.unit) ≫ e.adjoint (((Real.sqrt V.dB : ℝ) : ℂ)⁻¹ • V.unit) =
        (r : ℂ) • 𝟙 (𝟙_ S) := by
  obtain ⟨r, d, z, hr, hd, -, -, -, -, -, -, -, htr, hn, hcol⟩ :=
    centrePoints_of_reading ω V.toFrobeniusAlgebra hnorm hpos hG
  have hZ : sepMorW e V.mul V.unit V.self.map = sepMor e V.mul V.unit := by rw [hself]; rfl
  have hcol' := V.centre_column
  rw [hZ] at hcol'
  have hid : 𝟙 V.obj ≠ 0 := by
    intro h0
    have := ω.map_id V.obj
    rw [h0, map_zero] at this
    have h1 := congrFun (congrFun this ⟨0, Nat.pos_of_ne_zero hpos⟩) ⟨0, Nat.pos_of_ne_zero hpos⟩
    simp at h1
  have hdd : (V.dB : ℂ) = (d : ℂ) := by
    have h2 : ((V.dB : ℂ)⁻¹ - (d : ℂ)⁻¹) • 𝟙 V.obj = 0 := by
      rw [sub_smul]
      change _ - _ = (0 : V.obj ⟶ V.obj)
      rw [← hcol', ← hcol]
      exact sub_self _
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have hv0 : (V.dB : ℂ) ≠ 0 := by exact_mod_cast V.dB_pos.ne'
      have := sub_eq_zero.mp h3
      exact inv_injective this
    · exact absurd h3 hid
  have hn' : (ω.n V.obj : ℂ) = (r : ℂ) * (V.dB : ℂ) := by rw [hdd, hn]; push_cast; ring
  refine ⟨r, hr, htr, hn', ?_, ?_⟩
  · change V.toFrobeniusAlgebra.unit ≫ _ = _
    rw [hnorm, hn']
  · rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul]
    change _ • (V.toFrobeniusAlgebra.unit ≫ _) = _
    rw [hnorm, hn', smul_smul]
    congr 1
    have hs := V.sqrt_dB_mul_self
    have hs0 : ((Real.sqrt V.dB : ℝ) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt V.dB := Real.sqrt_pos.mpr V.dB_pos
      exact_mod_cast this.ne'
    rw [map_inv₀, Complex.conj_ofReal, ← hs]
    field_simp

end SymPlGH.Paper.Section15
