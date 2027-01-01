module

public import SymPlGH.Paper.Section14StepsTransport
public import SymPlGH.Paper.Section14StepsOtherPassage
public import SymPlGH.Paper.Section14StepsSquareRange

/-!
# The transport of a displacement wire past a string (Section 14.6, "Carrying a base vector past a wire")

Let `𝕄` and `𝕹` be displacement wires of a side, with the bases `X_g` and `Y_h`, and let the transport `π` map
`𝕏 ⊗ 𝕄` into `𝕹 ⊗ 𝕏`: for every `g` and `ν, μ` the matrix `π_{X_g}(·, ·)(μ, ν)` lies in `𝕹` (`Maps`). Its restriction
`π : 𝕏 ⊗ 𝕄 → 𝕹 ⊗ 𝕏`, in the bases (`transR`):

* `pastC_inner`: `∑_{z,z'} π_Z(z, z')^* π_{Z'}(z, z') = ⟨Z, Z'⟩ I`;
* `transR_unitary`: the restriction is a unitary;
* `transR_base`: it sends `ξ ⊗ β_𝕄` to `β_𝕹 ⊗ ξ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsTransport

open Matrix SymPlGH.Paper.StepsChannelBridge SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsBaseVector
  SymPlGH.Paper.StepsOtherPassage
open scoped Matrix ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]
  {L : ι → ι → Matrix X X ℂ} {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- The vector `e_ν ⊗ Z` of `𝕏 ⊗ Mat`. -/
def tvec (ν : X) (Z : Matrix ι ι ℂ) : X × (ι × ι) → ℂ := fun p => if p.1 = ν then Z p.2.1 p.2.2 else 0

theorem pastMap_tvec (ν : X) (Z : Matrix ι ι ℂ) (z z' : ι) (μ : X) :
    (pastMap L *ᵥ tvec ν Z) ((z, z'), μ) = pastC L Z z z' μ ν := by
  simp only [Matrix.mulVec, dotProduct, pastMap, tvec, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, pastC, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ν (fun b _ hb => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    simp [hb]) (by simp)]
  simp only [if_true]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem tvec_dot (ν ν' : X) (Z Z' : Matrix ι ι ℂ) :
    star (tvec ν Z) ⬝ᵥ tvec ν' Z' = if ν = ν' then tf Z Z' else 0 := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, tvec]
  rw [Finset.sum_eq_single ν (fun b _ hb => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    simp [hb]) (by simp)]
  simp only [if_true]
  by_cases h : ν = ν'
  · subst h
    simp only [if_true, tf, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
    rw [Finset.sum_comm]
  · simp [h, Ne.symm h]

theorem pastC_inner (hL : PassageBlocks L) (Z Z' : Matrix ι ι ℂ) :
    ∑ z, ∑ z', (pastC L Z z z')ᴴ * pastC L Z' z z' = tf Z Z' • (1 : Matrix X X ℂ) := by
  ext ν ν'
  have iso := (pastMap_unitary hL).1
  have h := StepsSquareRange.dot_isometry (pastMap L) iso (tvec ν Z) (tvec ν' Z')
  rw [tvec_dot] at h
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, pastMap_tvec] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [h]

/-- The matrix factor of `π(e_ν ⊗ Z)` at the coordinate `μ` of `𝕏`. -/
def ymat (L : ι → ι → Matrix X X ℂ) (Z : Matrix ι ι ℂ) (ν μ : X) : Matrix ι ι ℂ :=
  Matrix.of fun z z' => pastC L Z z z' μ ν

/-- **`π` maps `𝕏 ⊗ 𝕄` into `𝕹 ⊗ 𝕏`.** -/
def Maps (L : ι → ι → Matrix X X ℂ) (M N : DisplacementWire A) : Prop :=
  ∀ g ν μ, ymat L (basis M g) ν μ ∈ Submodule.span ℂ (Set.range (basis N))

/-- **The restriction `π : 𝕏 ⊗ 𝕄 → 𝕹 ⊗ 𝕏`** in the bases, at `((h, μ), (ν, g))`. -/
def transR (L : ι → ι → Matrix X X ℂ) (M N : DisplacementWire A) : Matrix (Fin r × X) (X × Fin r) ℂ :=
  Matrix.of fun p q => tf (basis N p.1) (ymat L (basis M q.2) q.1 p.2)

theorem tf_sum_basis [Nonempty ι] (N : DisplacementWire A) (Y Y' : Matrix ι ι ℂ)
    (hY : Y ∈ Submodule.span ℂ (Set.range (basis N))) (hY' : Y' ∈ Submodule.span ℂ (Set.range (basis N))) :
    ∑ h, star (tf (basis N h) Y) * tf (basis N h) Y' = tf Y Y' := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hY
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hY'
  have e1 : ∀ (c₀ : Fin r → ℂ) h, tf (basis N h) (∑ i, c₀ i • basis N i) = c₀ h := fun c₀ h => tf_basis_elt N h c₀
  simp only [e1]
  have lin : ∀ (Z : Matrix ι ι ℂ), tf Z (∑ i, c' i • basis N i) = ∑ i, c' i * tf Z (basis N i) := fun Z => by
    simp only [tf, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
  rw [lin]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [tf_conj, e1, mul_comm]
  rfl

/-- **The restriction is a unitary** from `𝕏 ⊗ 𝕄` onto `𝕹 ⊗ 𝕏`. -/
theorem transR_unitary [Nonempty ι] (hL : PassageBlocks L) {M N : DisplacementWire A} (hmaps : Maps L M N) :
    (transR L M N)ᴴ * transR L M N = 1 ∧ transR L M N * (transR L M N)ᴴ = 1 := by
  have h1 : (transR L M N)ᴴ * transR L M N = 1 := by
    ext ⟨ν, g⟩ ⟨ν', g'⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, transR, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [tf_sum_basis N _ _ (hmaps g ν _) (hmaps g' ν' _)]
    have e := congrFun (congrFun (pastC_inner hL (basis M g) (basis M g')) ν) ν'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, tf_basis] at e
    have e2 : ∑ μ, tf (ymat L (basis M g) ν μ) (ymat L (basis M g') ν' μ) =
        ∑ z, ∑ z', ∑ μ, star (pastC L (basis M g) z z' μ ν) * pastC L (basis M g') z z' μ ν' := by
      simp only [tf, ymat, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun z' _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
    rw [e2, e]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases hg : g = g' <;> by_cases hν : ν = ν' <;> simp [hg, hν]
  exact ⟨h1, (mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp h1⟩

theorem transR_expand [Nonempty ι] {M N : DisplacementWire A} (hmaps : Maps L M N) (g : Fin r) (ν μ : X) :
    ymat L (basis M g) ν μ = ∑ h, transR L M N (h, μ) (ν, g) • basis N h := by
  have := elt_of_mem N (hmaps g ν μ)
  rw [elt] at this
  exact this

/-- The coefficient of `β_𝕹 ⊗ e_μ` in `π(e_ν ⊗ β_𝕄)` is `[μ = ν]`. -/
theorem transR_zero [Nonempty ι] (hL : PassageBlocks L) {M N : DisplacementWire A} (hmaps : Maps L M N)
    (ν μ : X) : transR L M N (0, μ) (ν, 0) = if μ = ν then 1 else 0 := by
  obtain ⟨z⟩ := ‹Nonempty ι›
  have e := congrFun (congrArg (· *ᵥ (fun _ : ι => (1 : ℂ))) (transR_expand hmaps 0 ν μ)) z
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, basis_mulVec_one, smul_ite, smul_zero] at e
  rw [Finset.sum_ite_eq'] at e
  simp only [Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul, mul_one] at e
  have hones : basis M 0 *ᵥ (fun _ : ι => (1 : ℂ)) = (sqd d)⁻¹ • fun _ => 1 := by
    rw [basis_mulVec_one]; simp
  have hrow := pastC_ones hL hones z (X := X) (L := L)
  have lhs : (ymat L (basis M 0) ν μ *ᵥ fun _ : ι => (1 : ℂ)) z = (sqd d)⁻¹ * if μ = ν then 1 else 0 := by
    have := congrFun (congrFun hrow μ) ν
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    simp only [ymat, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one]
    exact this
  rw [lhs] at e
  have hs : (sqd d)⁻¹ ≠ 0 := inv_ne_zero (sqd_ne_zero A z)
  have := mul_left_cancel₀ hs (e.trans (mul_comm _ _))
  exact this.symm

/-- **The transport sends `ξ ⊗ β_𝕄` to `β_𝕹 ⊗ ξ`**: the column `(ν, 0)` of the restriction is `e_0 ⊗ e_ν`. -/
theorem transR_base [Nonempty ι] (hL : PassageBlocks L) {M N : DisplacementWire A} (hmaps : Maps L M N)
    (ν μ : X) (h : Fin r) : transR L M N (h, μ) (ν, 0) = if h = 0 ∧ μ = ν then 1 else 0 := by
  set c : Fin r → X → ℂ := fun h μ => transR L M N (h, μ) (ν, 0) with hc
  have sq : ∀ w : ℂ, star w * w = ((Complex.normSq w : ℝ) : ℂ) := fun w => by
    rw [mul_comm, ← Complex.mul_conj]; rfl
  have hd := congrFun (congrFun (transR_unitary hL hmaps).1 (ν, 0)) (ν, 0)
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply, if_true] at hd
  have h0 : ∑ μ, star (c 0 μ) * c 0 μ = 1 := by
    simp only [hc, transR_zero hL hmaps]
    simp [apply_ite star]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at hd
  change ∑ μ, star (c 0 μ) * c 0 μ + ∑ x ∈ Finset.univ.erase 0, ∑ μ, star (c x μ) * c x μ = 1 at hd
  rw [h0, add_eq_left] at hd
  simp only [sq] at hd
  have hd2 : ((∑ x ∈ Finset.univ.erase (0 : Fin r), ∑ μ, Complex.normSq (c x μ) : ℝ) : ℂ) = 0 := by
    push_cast; exact hd
  have hd' := Complex.ofReal_eq_zero.mp hd2
  by_cases hh : h = 0
  · subst hh
    rw [transR_zero hL hmaps]
    simp
  · have mem : h ∈ Finset.univ.erase (0 : Fin r) := Finset.mem_erase.mpr ⟨hh, Finset.mem_univ _⟩
    have nonneg : ∀ x ∈ Finset.univ.erase (0 : Fin r), 0 ≤ ∑ μ, Complex.normSq (c x μ) :=
      fun x _ => Finset.sum_nonneg fun μ _ => Complex.normSq_nonneg _
    have hz := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hd' h mem
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ => Complex.normSq_nonneg (c h μ)).mp hz μ
      (Finset.mem_univ _)
    rw [if_neg (fun e => hh e.1)]
    exact Complex.normSq_eq_zero.mp hz'

end SymPlGH.Paper.StepsTransport
