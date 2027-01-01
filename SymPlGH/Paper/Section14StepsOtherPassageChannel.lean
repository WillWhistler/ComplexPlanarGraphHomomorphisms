module

public import SymPlGH.Paper.Section14StepsOtherPassage

/-!
# The map `Ψ` of the passage of the other colour (Section 14.6, Lemma 14.17 (f))

Let `𝕄 = W 𝒜` be a displacement wire of the left side and `u, u'` odd. The map `Ψ` of the proof of
Lemma 14.17 (f) (the right colour passes the two legs of the argument, `Φ_𝕄(X) = ∑_g W E_g X E_g W^*` is
applied, the colour passes back and is closed, with the factor `1/n`) has the Kraus family
`n^{-1/2} κ_{ŷy}(W E_g)` (`kapFamilyW`).

* `kraus_sandwich` : a Kraus family `∑_m A_{jm} F_l B_{jm}` defines a map that depends only on the map of `F`.
* `kapFamilyW_tp`, `kapFamilyW_unital`, `kapFamilyW_ones` : `Ψ` is unital, preserves the trace and fixes
  `𝟙𝟙^*`.
* `kap_mem_of_normal` (the step `The passage of the other colour'): when `Ψ` has a normal form, `κ_{ŷy}` carries
  `𝕄` into itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsOtherPassageChannel

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsBaseVector SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsCommutant
  SymPlGH.Paper.StepsOtherPassage
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "nn" => (Fintype.card ι : ℂ)

/-- **The map of a sandwiched Kraus family**: `∑_{j,l} (∑_m A_{jm} F_l B_{jm}) X (…)^*` is
`∑_{j,m,m'} A_{jm} Φ_F(B_{jm} X B_{jm'}^*) A_{jm'}^*`. -/
theorem kraus_sandwich_eq {J L Q : Type} [Fintype J] [Fintype L] [Fintype Q]
    (Aop Bop : J → Q → Matrix ι ι ℂ) (F : L → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    kraus (fun p : J × L => ∑ m, Aop p.1 m * F p.2 * Bop p.1 m) X =
      ∑ j, ∑ m, ∑ m', Aop j m * kraus F (Bop j m * X * (Bop j m')ᴴ) * (Aop j m')ᴴ := by
  simp only [kraus, Fintype.sum_prod_type, conjTranspose_sum, conjTranspose_mul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The map of a sandwiched Kraus family depends only on the map of `F`.** -/
theorem kraus_sandwich {J L M Q : Type} [Fintype J] [Fintype L] [Fintype M] [Fintype Q]
    (Aop Bop : J → Q → Matrix ι ι ℂ) {F : L → Matrix ι ι ℂ} {G : M → Matrix ι ι ℂ}
    (h : ∀ X, kraus F X = kraus G X) (X : Matrix ι ι ℂ) :
    kraus (fun p : J × L => ∑ m, Aop p.1 m * F p.2 * Bop p.1 m) X =
      kraus (fun p : J × M => ∑ m, Aop p.1 m * G p.2 * Bop p.1 m) X := by
  rw [kraus_sandwich_eq, kraus_sandwich_eq]
  simp only [h]

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d} (M : DisplacementWire A) (C : Matrix ι ι ℂ) (u u' : ℤ)

/-- **The Kraus family of `Ψ`**: `n^{-1/2} κ_{ŷy}(W E_g)`, indexed by `(ŷ, y, g)`. -/
def kapFamilyW : ι × ι × Fin r → Matrix ι ι ℂ := fun p =>
  (sqd (Fintype.card ι))⁻¹ • kap C u u' p.1 p.2.1 (M.W * A.E p.2.2)

variable {C u u'}

theorem sum_Pp_mul_Pp {a : ℤ} (ha : (pw C a).IsHadamard) (y₁ y₂ : ι) :
    ∑ y, Pp C a a y₁ y * Pp C a a y₂ y = if y₁ = y₂ then 1 else 0 := by
  simp only [Pp_mul_col ha ha]
  split_ifs with h
  · exact Pp_sum_row ha ha y₁
  · simp

/-- `∑_y κ_{ŷy}(F)^* κ_{ŷy}(F) = ∑_{y'} P'^{(u')}_{y'ŷ} F^* F P'^{(u')}_{y'ŷ}`. -/
theorem sum_kap_adj_mul (hu : (pw C u).IsHadamard) (yh : ι) (F : Matrix ι ι ℂ) :
    ∑ y, (kap C u u' yh y F)ᴴ * kap C u u' yh y F = ∑ a, Pp C u' u' a yh * (Fᴴ * F) * Pp C u' u' a yh := by
  have e : ∀ y, (kap C u u' yh y F)ᴴ * kap C u u' yh y F =
      ∑ a, ∑ b, Pp C u' u' a yh * Fᴴ * (Pp C u u a y * Pp C u u b y) * F * Pp C u' u' b yh := by
    intro y
    simp only [kap, conjTranspose_sum, conjTranspose_mul, Pp_herm, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
    exact Finset.sum_comm
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_Pp_mul_Pp hu]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [Matrix.mul_assoc]

/-- `∑_ŷ κ_{ŷy}(F) κ_{ŷy}(F)^* = ∑_{y'} P'^{(u)}_{y'y} F F^* P'^{(u)}_{y'y}`. -/
theorem sum_kap_mul_adj (hu' : (pw C u').IsHadamard) (y : ι) (F : Matrix ι ι ℂ) :
    ∑ yh, kap C u u' yh y F * (kap C u u' yh y F)ᴴ = ∑ a, Pp C u u a y * (F * Fᴴ) * Pp C u u a y := by
  have e : ∀ yh, kap C u u' yh y F * (kap C u u' yh y F)ᴴ =
      ∑ a, ∑ b, Pp C u u a y * F * (Pp C u' u' a yh * Pp C u' u' b yh) * Fᴴ * Pp C u u b y := by
    intro yh
    simp only [kap, conjTranspose_sum, conjTranspose_mul, Pp_herm, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
    exact Finset.sum_comm
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_Pp_mul_Pp hu']
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [Matrix.mul_assoc]

theorem sqd_card_inv_sq [Nonempty ι] : star ((sqd (Fintype.card ι))⁻¹) * (sqd (Fintype.card ι))⁻¹ = nn⁻¹ := by
  rw [star_inv₀, show star (sqd (Fintype.card ι)) = sqd (Fintype.card ι) from conj_sqd, ← mul_inv, sqd_sq]

theorem WE_adj_sum : ∑ g, (M.W * A.E g)ᴴ * (M.W * A.E g) = 1 := by
  have WW : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary
  have e : ∀ g, (M.W * A.E g)ᴴ * (M.W * A.E g) = A.E g := fun g => by
    rw [conjTranspose_mul, E_herm, Matrix.mul_assoc, ← Matrix.mul_assoc M.Wᴴ, WW, Matrix.one_mul, A.orth,
      if_pos rfl]
  simp only [e, A.sum_one]

theorem WE_sum_adj : ∑ g, (M.W * A.E g) * (M.W * A.E g)ᴴ = 1 := by
  have e : ∀ g, (M.W * A.E g) * (M.W * A.E g)ᴴ = M.W * A.E g * M.Wᴴ := fun g => by
    rw [conjTranspose_mul, E_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (A.E g), A.orth, if_pos rfl,
      Matrix.mul_assoc]
  simp only [e, ← Finset.sum_mul, ← Finset.mul_sum, A.sum_one, Matrix.mul_one, M.unitary]

/-- **`Ψ` preserves the trace.** -/
theorem kapFamilyW_tp [Nonempty ι] (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard) :
    ∑ p, (kapFamilyW M C u u' p)ᴴ * kapFamilyW M C u u' p = 1 := by
  simp only [kapFamilyW, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fintype.sum_prod_type]
  simp only [← Finset.smul_sum]
  rw [show (∑ yh, ∑ y, ∑ g, (kap C u u' yh y (M.W * A.E g))ᴴ * kap C u u' yh y (M.W * A.E g)) =
      ∑ yh, ∑ g, ∑ y, (kap C u u' yh y (M.W * A.E g))ᴴ * kap C u u' yh y (M.W * A.E g) from
    Finset.sum_congr rfl fun yh _ => Finset.sum_comm]
  simp only [sum_kap_adj_mul hu]
  have e : ∀ yh, ∑ g, ∑ a, Pp C u' u' a yh * ((M.W * A.E g)ᴴ * (M.W * A.E g)) * Pp C u' u' a yh = 1 := by
    intro yh
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, WE_adj_sum, Matrix.mul_one]
    simp only [Pp_mul_col hu' hu', if_pos rfl]
    exact Pp_sum_col hu' hu' yh
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, sqd_card_inv_sq]
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_one, show ((Fintype.card ι : Matrix ι ι ℂ)) = nn • (1 : Matrix ι ι ℂ) from
    ((Nat.cast_smul_eq_nsmul ℂ _ _).trans (nsmul_one _)).symm, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- **`Ψ` is unital.** -/
theorem kapFamilyW_unital [Nonempty ι] (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard) :
    ∑ p, kapFamilyW M C u u' p * (kapFamilyW M C u u' p)ᴴ = 1 := by
  simp only [kapFamilyW, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fintype.sum_prod_type]
  simp only [← Finset.smul_sum]
  rw [Finset.sum_comm]
  rw [show (∑ y, ∑ yh, ∑ g, kap C u u' yh y (M.W * A.E g) * (kap C u u' yh y (M.W * A.E g))ᴴ) =
      ∑ y, ∑ g, ∑ yh, kap C u u' yh y (M.W * A.E g) * (kap C u u' yh y (M.W * A.E g))ᴴ from
    Finset.sum_congr rfl fun y _ => Finset.sum_comm]
  simp only [sum_kap_mul_adj hu']
  have e : ∀ y, ∑ g, ∑ a, Pp C u u a y * ((M.W * A.E g) * (M.W * A.E g)ᴴ) * Pp C u u a y = 1 := by
    intro y
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, WE_sum_adj, Matrix.mul_one]
    simp only [Pp_mul_col hu hu, if_pos rfl]
    exact Pp_sum_col hu hu y
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sqd_card_inv_sq]
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_one, show ((Fintype.card ι : Matrix ι ι ℂ)) = nn • (1 : Matrix ι ι ℂ) from
    ((Nat.cast_smul_eq_nsmul ℂ _ _).trans (nsmul_one _)).symm, smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem kap_mulVec_one (hu' : (pw C u').IsHadamard) (yh y : ι) (F : Matrix ι ι ℂ) :
    kap C u u' yh y F *ᵥ (fun _ : ι => (1 : ℂ)) = Pp C u u yh y *ᵥ (F *ᵥ fun _ : ι => (1 : ℂ)) := by
  simp only [kap, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, Pp_mulVec_one hu']
  rw [Finset.sum_eq_single yh (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem mul_ones_mul_adj (K : Matrix ι ι ℂ) :
    K * ones * Kᴴ = Matrix.of fun i j => (K *ᵥ fun _ => (1 : ℂ)) i * star ((K *ᵥ fun _ => (1 : ℂ)) j) := by
  ext i j
  simp only [Matrix.mul_apply, ones, Matrix.of_apply, mul_one, conjTranspose_apply, mulVec, dotProduct,
    star_sum, Finset.sum_mul, Finset.mul_sum]

/-- **`Ψ` fixes `𝟙𝟙^*`.** -/
theorem kapFamilyW_ones [Nonempty ι] (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard) :
    kraus (kapFamilyW M C u u') ones = ones := by
  have v : ∀ p : ι × ι × Fin r, kapFamilyW M C u u' p *ᵥ (fun _ => (1 : ℂ)) =
      if p.1 = p.2.1 ∧ p.2.2 = 0 then (sqd (Fintype.card ι))⁻¹ • (fun _ => (1 : ℂ)) else 0 := by
    rintro ⟨yh, y, g⟩
    simp only [kapFamilyW, smul_mulVec, kap_mulVec_one hu', ← Matrix.mulVec_mulVec, E_mulVec_one]
    by_cases hg : g = 0
    · simp only [hg, if_true, M.fixOne, Pp_mulVec_one hu]
      by_cases hy : yh = y <;> simp [hy]
    · simp [hg]
  simp only [kraus, mul_ones_mul_adj, v]
  ext i j
  simp only [Matrix.sum_apply, Matrix.of_apply, Fintype.sum_prod_type, ones]
  rw [Finset.sum_comm]
  simp only [apply_ite (fun w : ι → ℂ => w i), apply_ite (fun w : ι → ℂ => star (w j)), Pi.smul_apply, smul_eq_mul,
    mul_one, Pi.zero_apply, star_zero, ite_and]
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc _ = ∑ _x : ι, star (sqd (Fintype.card ι))⁻¹ * (sqd (Fintype.card ι))⁻¹ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
        rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
        simp only [if_true]
        ring
    _ = 1 := by
        rw [sqd_card_inv_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]

theorem sqd_ne_zero' {k : ℕ} (hk : k ≠ 0) : sqd k ≠ 0 := by
  intro h
  have := sqd_sq (d := k)
  rw [h, zero_mul] at this
  exact hk (by exact_mod_cast this.symm)

/-- **`κ_{ŷy}` carries `𝕄` into itself**, when `Ψ` (the family `kapFamilyW`) has a normal form. -/
theorem kap_mem_of_normal [Nonempty ι] (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi (kapFamilyW M C u u')))
    (hleast : ∀ Y ∈ comm {X | psi (kapFamilyW M C u u') X = X}, ∃ c, Y = comb A c) (yh y : ι) (g : Fin r) :
    kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)) := by
  obtain ⟨W₁, _, _, hform⟩ := normal_form A (kapFamilyW M C u u') (kapFamilyW_tp M hu hu')
    (kapFamilyW_unital M hu hu') finite (kapFamilyW_ones M hu hu') hleast
  set B := {X | psi (kapFamilyW M C u u') X = X}
  have hspan : Submodule.span ℂ (Set.range (kapFamilyW M C u u')) =
      Submodule.span ℂ (Set.range fun k : Cls A B => W₁ * Ep A B k) :=
    kraus_span_eq _ _ fun X => by
      rw [hform]; simp only [kraus, conjTranspose_mul, Ep_herm, Matrix.mul_assoc]
  have dn : d ≠ 0 := by
    intro h0
    have c := card_eq A
    rw [h0, mul_zero] at c
    exact Fintype.card_ne_zero c
  have hn : sqd (Fintype.card ι) ≠ 0 := sqd_ne_zero' Fintype.card_ne_zero
  have hd : sqd d ≠ 0 := sqd_ne_zero' dn
  have nn0 : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have le : Submodule.span ℂ (Set.range (basis M)) ≤ Submodule.span ℂ (Set.range (kapFamilyW M C u u')) := by
    rw [Submodule.span_le]
    rintro _ ⟨g', rfl⟩
    have e : basis M g' = ((sqd d)⁻¹ * (sqd (Fintype.card ι))⁻¹) •
        ∑ yh, ∑ y, kapFamilyW M C u u' (yh, y, g') := by
      simp only [kapFamilyW, ← Finset.smul_sum, smul_smul, sum_kap hu hu', basis]
      congr 1
      have s2 := sqd_sq (d := Fintype.card ι)
      field_simp
      linear_combination s2
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun yh _ => Submodule.sum_mem _ fun y _ =>
      Submodule.subset_span ⟨_, rfl⟩)
  have eq : Submodule.span ℂ (Set.range (basis M)) = Submodule.span ℂ (Set.range (kapFamilyW M C u u')) := by
    refine Submodule.eq_of_le_of_finrank_le le ?_
    rw [finrank_span_eq_card (basis_linearIndependent M), Fintype.card_fin, hspan]
    refine (finrank_range_le_card _).trans ?_
    exact (Fintype.card_le_of_surjective (Quotient.mk (rel A B)) Quotient.mk_surjective).trans
      (by rw [Fintype.card_fin])
  rw [eq]
  have : kap C u u' yh y (basis M g) = ((sqd d)⁻¹ * sqd (Fintype.card ι)) • kapFamilyW M C u u' (yh, y, g) := by
    simp only [kapFamilyW, basis, StepsDisplacementRuns.kap_smul, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end SymPlGH.Paper.StepsOtherPassageChannel
