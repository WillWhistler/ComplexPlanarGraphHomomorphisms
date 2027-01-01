module

public import SymPlGH.Decision.Spaces.Spectral
public import SymPlGH.Core.FrobeniusRegularLeftAction
public import SymPlGH.Core.Matrix.MatrixColumnTensor
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# The points of a commutative algebra of matrices

Let `𝒜` be a star subalgebra of `Matrix n n ℂ` whose elements commute. Its minimal nonzero self-adjoint
idempotents (`CommMinProj 𝒜`) are finitely many, pairwise orthogonal, sum to `1` (`commMinProj_sum`), and every
element of `𝒜` is a combination of them (`commMinProj_eq_sum`): `𝒜` is the algebra of functions on its minimal
projections.

Applied to a vector `η`, the minimal projections give the points `p_a = Q_a η` (`commPoint`): they sum to `η`, are
orthogonal with `‖p_a‖² = ηᴴ Q_a η`, span `𝒜 η`, and are nonzero when `η` separates `𝒜`.

For a product `m` with unit `η` on a space of vectors `𝒱` closed under the product and under the adjoint of the left
multiplications, and commutative there, the left multiplications `L_x` (`x ∈ 𝒱`) form such an algebra
(`leftActionAlg`). Its points are **copied points** of `𝒱` (`exists_copiedPoints`): orthogonal idempotents for `m`,
`m (p_a ⊗ p_b) = [a = b] p_a`, summing to `η` and spanning `𝒱`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix Polynomial SymPlGH.CopyPartition

section MinProj

variable {n : Type} [Fintype n] [DecidableEq n] (𝒜 : StarSubalgebra ℂ (Matrix n n ℂ))

theorem starSub_conjTranspose_mem {x : Matrix n n ℂ} (hx : x ∈ 𝒜) : xᴴ ∈ 𝒜 := by
  have h : star x ∈ 𝒜 := star_mem hx
  rwa [Matrix.star_eq_conjTranspose] at h

theorem starSub_aeval_mem {x : Matrix n n ℂ} (hx : x ∈ 𝒜) (q : ℂ[X]) : aeval x q ∈ 𝒜 := by
  rw [aeval_eq_sum_range]
  exact 𝒜.sum_mem fun i _ => 𝒜.smul_mem (𝒜.pow_mem hx i) _

/-- **A minimal projection of a star algebra of matrices**: a minimal nonzero self-adjoint idempotent. -/
structure IsCommMinProj (e : Matrix n n ℂ) : Prop where
  mem : e ∈ 𝒜
  sa : eᴴ = e
  idem : e * e = e
  ne : e ≠ 0
  min : ∀ f ∈ 𝒜, fᴴ = f → f * f = f → f * e = f → f = 0 ∨ f = e

/-- The minimal projections of a star algebra of matrices. -/
abbrev CommMinProj : Type := {e : Matrix n n ℂ // IsCommMinProj 𝒜 e}

noncomputable instance : DecidableEq (CommMinProj 𝒜) := Classical.decEq _

/-- The elements of the algebra below a projection. -/
def belowProj (e : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {z | z ∈ 𝒜 ∧ e * z = z}
  add_mem' := fun {z w} hz hw => ⟨𝒜.add_mem hz.1 hw.1, by rw [Matrix.mul_add, hz.2, hw.2]⟩
  zero_mem' := ⟨𝒜.zero_mem, Matrix.mul_zero e⟩
  smul_mem' := fun t z hz => ⟨𝒜.smul_mem hz.1 t, by rw [Matrix.mul_smul, hz.2]⟩

variable {𝒜} (hcomm : ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x * y = y * x)
include hcomm

/-- **Two different minimal projections are orthogonal.** -/
theorem commMinProj_mul_ne {e f : Matrix n n ℂ} (he : IsCommMinProj 𝒜 e) (hf : IsCommMinProj 𝒜 f) (hne : e ≠ f) :
    e * f = 0 := by
  have hc : f * e = e * f := hcomm f hf.mem e he.mem
  have hv : e * f ∈ 𝒜 := 𝒜.mul_mem he.mem hf.mem
  have hs : (e * f)ᴴ = e * f := by rw [conjTranspose_mul, hf.sa, he.sa, hc]
  have hi : e * f * (e * f) = e * f := by
    calc e * f * (e * f) = e * (f * e) * f := by simp only [Matrix.mul_assoc]
      _ = e * e * (f * f) := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = e * f := by rw [he.idem, hf.idem]
  have hbe : e * f * e = e * f := by rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, he.idem]
  have hbf : e * f * f = e * f := by rw [Matrix.mul_assoc, hf.idem]
  rcases he.min _ hv hs hi hbe with h0 | h1
  · exact h0
  · rcases hf.min _ hv hs hi hbf with h0' | h1'
    · exact h0'
    · exact absurd (h1.symm.trans h1') hne

theorem commMinProj_mul (κ κ' : CommMinProj 𝒜) : κ.1 * κ'.1 = if κ = κ' then κ.1 else 0 := by
  by_cases h : κ = κ'
  · subst h; rw [ite_eq_left rfl, κ.2.idem]
  · rw [ite_eq_right h]
    exact commMinProj_mul_ne hcomm κ.2 κ'.2 fun e => h (Subtype.ext e)

theorem commMinProj_linearIndependent : LinearIndependent ℂ (fun κ : CommMinProj 𝒜 => κ.1) := by
  refine linearIndependent_iff'.mpr fun s g hg κ hκ => ?_
  have h := congrArg (fun M => κ.1 * M) hg
  simp only [Finset.mul_sum, Matrix.mul_smul, commMinProj_mul hcomm, smul_ite, smul_zero,
    Finset.sum_ite_eq, ite_eq_left hκ, Matrix.mul_zero] at h
  by_contra hne
  exact κ.2.ne (by simpa [hne] using congrArg (fun M => (g κ)⁻¹ • M) h)

theorem commMinProj_finite : Finite (CommMinProj 𝒜) :=
  (commMinProj_linearIndependent hcomm).finite_of_isNoetherian

/-- **Every nonzero self-adjoint idempotent of the algebra lies over a minimal projection.** -/
theorem exists_commMinProj_le {e : Matrix n n ℂ} (hv : e ∈ 𝒜) (hs : eᴴ = e) (hi : e * e = e) (hne : e ≠ 0) :
    ∃ f, IsCommMinProj 𝒜 f ∧ f * e = f := by
  suffices H : ∀ k : ℕ, ∀ e : Matrix n n ℂ, Module.finrank ℂ (belowProj 𝒜 e) = k → e ∈ 𝒜 →
      eᴴ = e → e * e = e → e ≠ 0 → ∃ f, IsCommMinProj 𝒜 f ∧ f * e = f from H _ e rfl hv hs hi hne
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e hk hv hs hi hne
    by_cases hmin : ∀ f ∈ 𝒜, fᴴ = f → f * f = f → f * e = f → f = 0 ∨ f = e
    · exact ⟨e, ⟨hv, hs, hi, hne, hmin⟩, hi⟩
    · push Not at hmin
      obtain ⟨f, hfv, hfs, hfi, hfe, hf0, hfne⟩ := hmin
      have hef : e * f = f := by
        have h := congrArg conjTranspose hfe
        rwa [conjTranspose_mul, hs, hfs] at h
      have hlt : belowProj 𝒜 f < belowProj 𝒜 e := by
        refine lt_of_le_of_ne (fun z hz => ⟨hz.1, ?_⟩) (fun h => ?_)
        · rw [← hz.2, ← Matrix.mul_assoc, hef]
        · have he : e ∈ belowProj 𝒜 f := h ▸ (⟨hv, hi⟩ : e ∈ belowProj 𝒜 e)
          exact hfne (hfe.symm.trans he.2)
      obtain ⟨g, hg, hgf⟩ := ih _ (hk ▸ Submodule.finrank_lt_finrank_of_lt hlt) f rfl hfv hfs hfi hf0
      exact ⟨g, hg, by rw [← hgf, Matrix.mul_assoc, hfe]⟩

/-- **The minimal projections sum to the unit.** -/
theorem commMinProj_sum [Fintype (CommMinProj 𝒜)] : ∑ κ : CommMinProj 𝒜, κ.1 = 1 := by
  set s := ∑ κ : CommMinProj 𝒜, κ.1 with hsdef
  have hκs : ∀ κ : CommMinProj 𝒜, κ.1 * s = κ.1 := fun κ => by
    rw [hsdef, Finset.mul_sum]
    simp only [commMinProj_mul hcomm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsv : s ∈ 𝒜 := 𝒜.sum_mem fun κ _ => κ.2.mem
  have hss : sᴴ = s := by
    rw [hsdef, conjTranspose_sum]
    exact Finset.sum_congr rfl fun κ _ => κ.2.sa
  have hsi : s * s = s := by
    change (∑ κ : CommMinProj 𝒜, κ.1) * s = s
    rw [Finset.sum_mul]
    simp only [hκs]
    exact hsdef.symm
  by_contra hne
  have hf0 : 1 - s ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
  have hfv : 1 - s ∈ 𝒜 := 𝒜.sub_mem 𝒜.one_mem hsv
  have hfs : (1 - s)ᴴ = 1 - s := by rw [conjTranspose_sub, conjTranspose_one, hss]
  have hfi : (1 - s) * (1 - s) = 1 - s := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsi,
      sub_self, sub_zero]
  obtain ⟨g, hg, hgf⟩ := exists_commMinProj_le hcomm hfv hfs hfi hf0
  have h1 : g * s = g := hκs ⟨g, hg⟩
  rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_self] at hgf
  exact hg.ne hgf.symm

/-- **A self-adjoint element below a minimal projection is a multiple of it.** -/
theorem IsCommMinProj.eq_smul_of_sa {e : Matrix n n ℂ} (he : IsCommMinProj 𝒜 e) {h : Matrix n n ℂ} (hv : h ∈ 𝒜)
    (hs : hᴴ = h) (heh : e * h = h) : ∃ t : ℂ, h = t • e := by
  classical
  obtain ⟨Λ, E, hpoly, horth, hsa, hsum⟩ := Decision.Spaces.exists_spectralProjections h hs
  have hEv : ∀ μ, E μ ∈ 𝒜 := fun μ => by
    obtain ⟨q, hq⟩ := hpoly μ
    rw [hq]; exact starSub_aeval_mem 𝒜 hv q
  have key : ∀ μ ∈ Λ, E μ * e = 0 ∨ E μ * e = e := by
    intro μ hμ
    have hEe : E μ * e = e * E μ := hcomm _ (hEv μ) _ he.mem
    refine he.min _ (𝒜.mul_mem (hEv μ) he.mem) ?_ ?_ ?_
    · rw [conjTranspose_mul, he.sa, hsa μ hμ, hEe]
    · calc E μ * e * (E μ * e) = E μ * E μ * (e * e) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc e, ← hEe]; simp only [Matrix.mul_assoc]
        _ = E μ * e := by rw [horth μ hμ μ hμ, ite_eq_left rfl, he.idem]
    · rw [Matrix.mul_assoc, he.idem]
  have hhe : h = h * e := by rw [hcomm h hv e he.mem, heh]
  refine ⟨∑ μ ∈ Λ, if E μ * e = e then μ else 0, ?_⟩
  rw [hhe, Finset.sum_smul]
  conv_lhs => rw [hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Matrix.smul_mul]
  rcases key μ hμ with h0 | h1
  · by_cases hc : E μ * e = e
    · rw [ite_eq_left hc, hc]
    · rw [ite_eq_right hc, h0, smul_zero, zero_smul]
  · rw [ite_eq_left h1, h1]

/-- **An element below a minimal projection is a multiple of it.** -/
theorem IsCommMinProj.eq_smul {e : Matrix n n ℂ} (he : IsCommMinProj 𝒜 e) {z : Matrix n n ℂ} (hv : z ∈ 𝒜)
    (hez : e * z = z) : ∃ t : ℂ, z = t • e := by
  have hze : z * e = z := by rw [hcomm z hv e he.mem, hez]
  have hez' : e * zᴴ = zᴴ := by
    have h := congrArg conjTranspose hze
    rwa [conjTranspose_mul, he.sa] at h
  have hzs : zᴴ ∈ 𝒜 := starSub_conjTranspose_mem 𝒜 hv
  set h₁ : Matrix n n ℂ := (1 / 2 : ℂ) • (z + zᴴ) with hh₁
  set h₂ : Matrix n n ℂ := (-Complex.I / 2) • (z - zᴴ) with hh₂
  have hv₁ : h₁ ∈ 𝒜 := 𝒜.smul_mem (𝒜.add_mem hv hzs) _
  have hv₂ : h₂ ∈ 𝒜 := 𝒜.smul_mem (𝒜.sub_mem hv hzs) _
  have hs₁ : h₁ᴴ = h₁ := by
    rw [hh₁, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm zᴴ z]
    congr 1
    simp
  have hs₂ : h₂ᴴ = h₂ := by
    rw [hh₂, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hc : star (-Complex.I / 2) = Complex.I / 2 := by
      simp
    rw [hc]
    ring
  have he₁ : e * h₁ = h₁ := by rw [hh₁, Matrix.mul_smul, Matrix.mul_add, hez, hez']
  have he₂ : e * h₂ = h₂ := by rw [hh₂, Matrix.mul_smul, Matrix.mul_sub, hez, hez']
  obtain ⟨t₁, ht₁⟩ := he.eq_smul_of_sa hcomm hv₁ hs₁ he₁
  obtain ⟨t₂, ht₂⟩ := he.eq_smul_of_sa hcomm hv₂ hs₂ he₂
  refine ⟨t₁ + Complex.I * t₂, ?_⟩
  have hz : z = h₁ + Complex.I • h₂ := by
    rw [hh₁, hh₂, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((z i j - zᴴ i j) / 2) * hI
  rw [hz, ht₁, ht₂, smul_smul, add_smul]

/-- **Every element of the algebra is a combination of the minimal projections.** -/
theorem commMinProj_eq_sum [Fintype (CommMinProj 𝒜)] {z : Matrix n n ℂ} (hz : z ∈ 𝒜) :
    ∃ t : CommMinProj 𝒜 → ℂ, z = ∑ κ, t κ • κ.1 := by
  have h : ∀ κ : CommMinProj 𝒜, ∃ t : ℂ, κ.1 * z = t • κ.1 := fun κ =>
    κ.2.eq_smul hcomm (𝒜.mul_mem κ.2.mem hz) (by rw [← Matrix.mul_assoc, κ.2.idem])
  refine ⟨fun κ => Classical.choose (h κ), ?_⟩
  calc z = (∑ κ : CommMinProj 𝒜, κ.1) * z := by rw [commMinProj_sum hcomm, Matrix.one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun κ _ => Classical.choose_spec (h κ)

end MinProj

/-! ### The points on a vector -/

section Points

variable {n : Type} [Fintype n] [DecidableEq n] {𝒜 : StarSubalgebra ℂ (Matrix n n ℂ)}

/-- The point of a minimal projection on a vector `η`: `Q η`. -/
def commPoint (η : Matrix n Unit ℂ) (κ : CommMinProj 𝒜) : Matrix n Unit ℂ := κ.1 * η

variable (hcomm : ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x * y = y * x) (η : Matrix n Unit ℂ)
include hcomm

theorem commPoint_sum [Fintype (CommMinProj 𝒜)] : ∑ κ : CommMinProj 𝒜, commPoint η κ = η := by
  unfold commPoint
  rw [← Matrix.sum_mul, commMinProj_sum hcomm, Matrix.one_mul]

theorem commMinProj_mul_point (κ κ' : CommMinProj 𝒜) :
    κ.1 * commPoint η κ' = if κ = κ' then commPoint η κ else 0 := by
  unfold commPoint
  rw [← Matrix.mul_assoc, commMinProj_mul hcomm]
  split_ifs <;> simp

/-- **The points are orthogonal**, with `‖p_κ‖² = ηᴴ Q_κ η`. -/
theorem commPoint_inner (κ κ' : CommMinProj 𝒜) :
    (commPoint η κ)ᴴ * commPoint η κ' = if κ = κ' then ηᴴ * κ.1 * η else 0 := by
  unfold commPoint
  rw [conjTranspose_mul, κ.2.sa, Matrix.mul_assoc, ← Matrix.mul_assoc κ.1, commMinProj_mul hcomm]
  split_ifs <;> simp [Matrix.mul_assoc]

/-- **The points span `𝒜 η`.** -/
theorem exists_eq_sum_commPoint [Fintype (CommMinProj 𝒜)] {z : Matrix n n ℂ} (hz : z ∈ 𝒜) :
    ∃ t : CommMinProj 𝒜 → ℂ, z * η = ∑ κ, t κ • commPoint η κ := by
  obtain ⟨t, ht⟩ := commMinProj_eq_sum hcomm hz
  refine ⟨t, ?_⟩
  rw [ht, Matrix.sum_mul]
  simp only [Matrix.smul_mul, commPoint]

/-- The points are nonzero when `η` separates the algebra. -/
theorem commPoint_ne_zero (hsep : ∀ z ∈ 𝒜, z * η = 0 → z = 0) (κ : CommMinProj 𝒜) : commPoint η κ ≠ 0 :=
  fun h => κ.2.ne (hsep _ κ.2.mem h)

end Points


/-! ### Copied points of a commutative space of vectors -/

section Copied

variable {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)

theorem leftAction_add (x y : Matrix X Unit ℂ) :
    frobeniusLeftAction m (x + y) = frobeniusLeftAction m x + frobeniusLeftAction m y := by
  unfold frobeniusLeftAction insertLeftUnit
  rw [← Matrix.mul_add]
  congr 1
  ext p i
  simp [Matrix.add_apply, Matrix.kroneckerMap_apply, add_mul]

theorem leftAction_smul (t : ℂ) (x : Matrix X Unit ℂ) :
    frobeniusLeftAction m (t • x) = t • frobeniusLeftAction m x := by
  unfold frobeniusLeftAction insertLeftUnit
  rw [← Matrix.mul_smul]
  congr 1
  ext p i
  simp [Matrix.smul_apply, Matrix.kroneckerMap_apply, mul_assoc]

theorem leftAction_zero : frobeniusLeftAction m (0 : Matrix X Unit ℂ) = 0 := by
  have h := leftAction_smul m 0 0
  rwa [zero_smul, zero_smul] at h

theorem copiedLeftAction_mul_col (a x : Matrix X Unit ℂ) :
    frobeniusLeftAction m a * x = m * columnTensor a x := by
  rw [frobeniusLeftAction, Matrix.mul_assoc, insertLeftUnit_mul_column]

variable {m} {η : Matrix X Unit ℂ} {𝒱 : Submodule ℂ (Matrix X Unit ℂ)}

/-- **The left multiplications of a commutative space of vectors closed under the product and the adjoint**, a
star algebra of matrices. -/
def leftActionAlg (hη : η ∈ 𝒱) (hLη : frobeniusLeftAction m η = 1)
    (hmul : ∀ x ∈ 𝒱, ∀ y ∈ 𝒱, frobeniusLeftAction m x * y ∈ 𝒱)
    (hassoc : ∀ x ∈ 𝒱, ∀ y ∈ 𝒱,
      frobeniusLeftAction m (frobeniusLeftAction m x * y) = frobeniusLeftAction m x * frobeniusLeftAction m y)
    (hstar : ∀ x ∈ 𝒱, ∃ x' ∈ 𝒱, frobeniusLeftAction m x' = (frobeniusLeftAction m x)ᴴ) :
    StarSubalgebra ℂ (Matrix X X ℂ) where
  carrier := {M | ∃ x ∈ 𝒱, frobeniusLeftAction m x = M}
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, hmul x hx y hy, hassoc x hx y hy⟩
  one_mem' := ⟨η, hη, hLη⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, 𝒱.add_mem hx hy, leftAction_add m x y⟩
  zero_mem' := ⟨0, 𝒱.zero_mem, leftAction_zero m⟩
  algebraMap_mem' t := ⟨t • η, 𝒱.smul_mem t hη, by
    rw [leftAction_smul, hLη, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', e⟩ := hstar x hx
    exact ⟨x', hx', by rw [e, Matrix.star_eq_conjTranspose]⟩

/-- **A commutative space of vectors closed under a unital product and the adjoint of its left multiplications has
copied points**: nonzero orthogonal vectors `p_a` of `𝒱` with `m (p_a ⊗ p_b) = [a = b] p_a`, summing to the unit and
spanning `𝒱`. -/
theorem exists_copiedPoints (hη : η ∈ 𝒱) (hLη : frobeniusLeftAction m η = 1)
    (hunit : ∀ x ∈ 𝒱, frobeniusLeftAction m x * η = x)
    (hmul : ∀ x ∈ 𝒱, ∀ y ∈ 𝒱, frobeniusLeftAction m x * y ∈ 𝒱)
    (hassoc : ∀ x ∈ 𝒱, ∀ y ∈ 𝒱,
      frobeniusLeftAction m (frobeniusLeftAction m x * y) = frobeniusLeftAction m x * frobeniusLeftAction m y)
    (hstar : ∀ x ∈ 𝒱, ∃ x' ∈ 𝒱, frobeniusLeftAction m x' = (frobeniusLeftAction m x)ᴴ)
    (hcomm : ∀ x ∈ 𝒱, ∀ y ∈ 𝒱, frobeniusLeftAction m x * y = frobeniusLeftAction m y * x) :
    ∃ (N : ℕ) (p : Fin N → Matrix X Unit ℂ), (∀ a, p a ∈ 𝒱) ∧
      (∀ a b, m * columnTensor (p a) (p b) = if a = b then p a else 0) ∧
      (∑ a, p a = η) ∧
      (∀ a b, (p a)ᴴ * p b = if a = b then (p a)ᴴ * p a else 0) ∧
      (∀ a, p a ≠ 0) ∧
      Submodule.span ℂ (Set.range p) = 𝒱 := by
  classical
  set 𝒜 := leftActionAlg hη hLη hmul hassoc hstar with h𝒜
  have hc : ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← hassoc x hx y hy, ← hassoc y hy x hx, hcomm x hx y hy]
  haveI : Fintype (CommMinProj 𝒜) := @Fintype.ofFinite _ (commMinProj_finite hc)
  -- every minimal projection is the left multiplication by its point
  have hL : ∀ κ : CommMinProj 𝒜, commPoint η κ ∈ 𝒱 ∧ frobeniusLeftAction m (commPoint η κ) = κ.1 := by
    intro κ
    obtain ⟨x, hx, e⟩ := κ.2.mem
    have hp : commPoint η κ = x := by rw [commPoint, ← e, hunit x hx]
    rw [hp]
    exact ⟨hx, e⟩
  have hsep : ∀ z ∈ 𝒜, z * η = 0 → z = 0 := by
    rintro _ ⟨x, hx, rfl⟩ h0
    rw [hunit x hx] at h0
    rw [h0, leftAction_zero]
  let e := Fintype.equivFin (CommMinProj 𝒜)
  let p : Fin (Fintype.card (CommMinProj 𝒜)) → Matrix X Unit ℂ := fun a => commPoint η (e.symm a)
  refine ⟨Fintype.card (CommMinProj 𝒜), p, fun a => (hL _).1, fun a b => ?_, ?_, fun a b => ?_,
    fun a => commPoint_ne_zero hc η hsep _, ?_⟩
  · rw [← copiedLeftAction_mul_col, (hL _).2, commMinProj_mul_point hc]
    simp only [p, e.symm.injective.eq_iff]
  · rw [← commPoint_sum hc η]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  · rw [commPoint_inner hc, commPoint_inner hc]
    simp only [p, e.symm.injective.eq_iff, ite_true]
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (hL _).1
    · intro x hx
      obtain ⟨t, ht⟩ := exists_eq_sum_commPoint hc η (⟨x, hx, rfl⟩ : frobeniusLeftAction m x ∈ 𝒜)
      rw [hunit x hx] at ht
      rw [ht]
      refine Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e κ, ?_⟩)
      simp only [p, Equiv.symm_apply_apply]

/-- The same for a product read through a projection `Pb` that it absorbs, `m Pb = m`: the copied points satisfy
`m (Pb (p_a ⊗ p_b)) = [a = b] p_a`. -/
theorem copiedPoints_bal {Pb : Matrix (X × X) (X × X) ℂ} (hPb : m * Pb = m) {N : ℕ} {p : Fin N → Matrix X Unit ℂ}
    (hp : ∀ a b, m * columnTensor (p a) (p b) = if a = b then p a else 0) (a b : Fin N) :
    m * (Pb * columnTensor (p a) (p b)) = if a = b then p a else 0 := by
  rw [← Matrix.mul_assoc, hPb, hp]

end Copied

end SymPlGH.Paper.Section15
