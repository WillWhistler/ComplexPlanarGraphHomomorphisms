module

public import SymPlGH.Evaluation.Symmetric.LabelStates

/-!
# Isometries from split monomorphisms over labels

See Lemma 17.16.
In a dagger category whose objects resolve through labels by isometries, an arrow with zero square is zero
(`PointedLabels.eq_zero_of_comp_adjoint`). Over a finite-dimensional endomorphism algebra a right inverse is a two-sided
inverse (`comp_eq_id_comm`). So a split monomorphism `u` whose square `u ≫ u†` is a square `k ≫ k†` has `k`
invertible, and `k⁻¹ ≫ u` is an isometry with the range of `u` (`PointedLabels.exists_isometry_of_splitMono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q]

/-- **A right inverse is a two-sided inverse over a finite-dimensional endomorphism algebra.** -/
theorem comp_eq_id_comm {X : Q} [FiniteDimensional ℂ (X ⟶ X)] {a b : X ⟶ X} (h : a ≫ b = 𝟙 X) :
    b ≫ a = 𝟙 X := by
  let ψ : (X ⟶ X) →ₗ[ℂ] (X ⟶ X) :=
    { toFun := fun y => y ≫ a
      map_add' := fun y y' => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c y => Linear.smul_comp _ _ _ _ _ _ }
  have hinj : Function.Injective ψ := fun y y' hyy => by
    have e : (y ≫ a) ≫ b = (y' ≫ a) ≫ b := congrArg (· ≫ b) hyy
    simpa only [Category.assoc, h, Category.comp_id] using e
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hinj) (𝟙 X)
  have hz' : z ≫ a = 𝟙 X := hz
  have hzb : z = b := by
    calc z = z ≫ a ≫ b := by rw [h, Category.comp_id]
      _ = b := by rw [← Category.assoc, hz', Category.id_comp]
  rw [← hzb, hz']

variable [MonoidalCategory Q] {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)

namespace PointedLabels

include P in
/-- **An arrow with zero square is zero** (Lemma 17.16): every object resolves through labels by isometries, and the
square of an arrow from a label is a nonnegative combination of identities, zero only for the zero arrow. -/
theorem eq_zero_of_comp_adjoint {X Y : Q} (f : X ⟶ Y) (h : f ≫ d.adjoint f = 0) : f = 0 := by
  obtain ⟨n, l, v, _, total⟩ := P.resolve X
  have hv : ∀ i, v i ≫ f = 0 := fun i => by
    obtain ⟨m, r, rnn, rsq, rzero⟩ := P.square_resolved (l i) (v i ≫ f)
    apply rzero
    have h0 : (∑ j, (r j : ℂ)) • 𝟙 (P.obj (l i)) = 0 := by
      rw [← rsq, d.adjoint_comp]
      simp only [Category.assoc]
      rw [reassoc_of% h, Limits.zero_comp, Limits.comp_zero]
    have hs : (∑ j, (r j : ℂ)) = 0 := by
      rcases smul_eq_zero.mp h0 with hs | hs
      · exact hs
      · exact absurd hs (P.id_ne (l i))
    have hs' : ∑ j, r j = 0 := by
      rw [← Complex.ofReal_sum] at hs
      exact_mod_cast hs
    exact fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => rnn j)).mp hs' j (Finset.mem_univ j)
  calc f = 𝟙 X ≫ f := (Category.id_comp f).symm
    _ = ∑ i, d.adjoint (v i) ≫ (v i ≫ f) := by
        rw [← total, Preadditive.sum_comp]
        simp only [Category.assoc]
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hv i, Limits.comp_zero]

include P in
/-- **An isometry with the range of a split monomorphism** (Lemma 17.16): over a finite-dimensional
endomorphism algebra, when the square of a split monomorphism `u` is a square `k ≫ k†`, the arrow `k` has an inverse
`h`, `h ≫ u` is an isometry, and `h† ≫ h` inverts the square of `u`. -/
theorem exists_isometry_of_splitMono {X Y : Q} [FiniteDimensional ℂ (X ⟶ X)] {u : X ⟶ Y} {θ : Y ⟶ X}
    (hθ : u ≫ θ = 𝟙 X) {k : X ⟶ X} (hk : u ≫ d.adjoint u = k ≫ d.adjoint k) :
    ∃ h : X ⟶ X, h ≫ k = 𝟙 X ∧ k ≫ h = 𝟙 X ∧ (h ≫ u) ≫ d.adjoint (h ≫ u) = 𝟙 X ∧
      (u ≫ d.adjoint u) ≫ d.adjoint h ≫ h = 𝟙 X := by
  let ψ : (X ⟶ X) →ₗ[ℂ] (X ⟶ X) :=
    { toFun := fun y => y ≫ u ≫ d.adjoint u
      map_add' := fun y y' => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c y => Linear.smul_comp _ _ _ _ _ _ }
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hy' : y ≫ u ≫ d.adjoint u = 0 := hy
    have hyu : y ≫ u = 0 := by
      apply P.eq_zero_of_comp_adjoint
      calc (y ≫ u) ≫ d.adjoint (y ≫ u) = (y ≫ u ≫ d.adjoint u) ≫ d.adjoint y := by
            rw [d.adjoint_comp]; simp only [Category.assoc]
        _ = 0 := by rw [hy', Limits.zero_comp]
    calc y = y ≫ u ≫ θ := by rw [hθ, Category.comp_id]
      _ = 0 := by rw [← Category.assoc, hyu, Limits.zero_comp]
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hinj) (𝟙 X)
  have hz' : z ≫ u ≫ d.adjoint u = 𝟙 X := hz
  have hxz : (u ≫ d.adjoint u) ≫ z = 𝟙 X := comp_eq_id_comm hz'
  have hkh : k ≫ (d.adjoint k ≫ z) = 𝟙 X := by
    rw [← Category.assoc, ← hk, hxz]
  have hhk : (d.adjoint k ≫ z) ≫ k = 𝟙 X := comp_eq_id_comm hkh
  generalize d.adjoint k ≫ z = h at hkh hhk
  refine ⟨h, hhk, hkh, ?_, ?_⟩
  · calc (h ≫ u) ≫ d.adjoint (h ≫ u) = h ≫ (u ≫ d.adjoint u) ≫ d.adjoint h := by
          rw [d.adjoint_comp]; simp only [Category.assoc]
      _ = (h ≫ k) ≫ d.adjoint (h ≫ k) := by rw [hk, d.adjoint_comp]; simp only [Category.assoc]
      _ = 𝟙 X := by rw [hhk, d.adjoint_id, Category.id_comp]
  · calc (u ≫ d.adjoint u) ≫ d.adjoint h ≫ h = k ≫ d.adjoint (h ≫ k) ≫ h := by
          rw [hk, d.adjoint_comp]; simp only [Category.assoc]
      _ = 𝟙 X := by rw [hhk, d.adjoint_id, Category.id_comp, hkh]

include P in
/-- **A scalar square normalizes to an isometry** (Lemma 17.16): when `e† ≫ e` is a nonzero scalar `c` on an object with
nonzero identity, `c` is a positive real and a nonzero multiple of `e` has `e† ≫ e = 𝟙`. -/
theorem exists_smul_coisometry {W Y : Q} (h1 : 𝟙 W ≠ 0) (e : Y ⟶ W) {c : ℂ} (hc : d.adjoint e ≫ e = c • 𝟙 W)
    (hc0 : c ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧ d.adjoint (s • e) ≫ (s • e) = 𝟙 W := by
  obtain ⟨n, l, v, iso, total⟩ := P.resolve W
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact absurd (by rw [← total, Finset.univ_eq_empty, Finset.sum_empty]) h1
    · exact h0
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨m, r, rnn, rsq, -⟩ := P.square_resolved (l i) (v i ≫ d.adjoint e)
  have key : (v i ≫ d.adjoint e) ≫ d.adjoint (v i ≫ d.adjoint e) = c • 𝟙 _ := by
    rw [d.adjoint_comp, d.adjoint_adjoint]
    simp only [Category.assoc]
    rw [reassoc_of% hc, Linear.smul_comp, Category.id_comp, Linear.comp_smul, iso i]
  rw [key] at rsq
  have hcr : c = ((∑ j, r j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact P.smul_id_injective (l i) rsq
  have hpos : 0 < ∑ j, r j := by
    rcases (Finset.sum_nonneg (fun j _ => rnn j)).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [hcr, ← h, Complex.ofReal_zero]) hc0
  refine ⟨((Real.sqrt (∑ j, r j))⁻¹ : ℝ), ?_, ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr hpos))
  · rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, hc, smul_smul, smul_smul, hcr]
    have hs : (Real.sqrt (∑ j, r j))⁻¹ * (Real.sqrt (∑ j, r j))⁻¹ * (∑ j, r j) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hs' : (starRingEnd ℂ) (((Real.sqrt (∑ j, r j))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (∑ j, r j))⁻¹ : ℝ) : ℂ) *
        ((∑ j, r j : ℝ) : ℂ) = 1 := by
      rw [Complex.conj_ofReal]
      exact_mod_cast hs
    rw [hs', one_smul]

end PointedLabels

end SymPlGH.Evaluation.Symmetric
