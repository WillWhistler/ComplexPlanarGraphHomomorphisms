module

public import SymPlGH.Algebra.SuperStar.GeneratedAction
public import SymPlGH.Algebra.Super.MinimalProjections

/-!
# The graded blocks of a finite `*`-superalgebra (Lemma 15.17)

Lemmas 15.17 and 15.21 (graded-simple blocks).

For a finite `*`-superalgebra `A`:
* `exists_blocks`: there are even central self-adjoint projections `z_l`, nonzero, pairwise
  orthogonal, summing to the unit and spanning the even centre. They are the minimal projections of
  the even centre, read through the left regular representation (`exists_minimalProjections`).
* `evenCentral_of_supercentral`: the supercentre is the even centre. The odd part `t₁` of a
  supercentral element supercommutes with everything, so `w = t₁^* t₁` is even, central,
  self-adjoint and of square zero; hence `w = 0` and `‖t₁‖² = τ(w) = 0`.
* `gradedIdeal_eq_blocks`: every graded two-sided ideal is the range of the multiplication by the
  sum of a set of the `z_l`. Its trace-orthogonal complement is a graded two-sided ideal
  annihilating it, the unit splits as `p + q` along the two, and `p` is an even central projection,
  a sum of blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix
open scoped BigOperators ComplexOrder

variable {A : FinSuperStarAlgebra}

/-- The left regular representation is injective. -/
theorem leftMat_injective : Function.Injective A.leftMat := fun x y h => by
  have := congrArg (· *ᵥ A.u) h
  simpa only [leftMat_mulVec, mul_one'] using this

/-- The left regular representation is multiplicative. -/
theorem leftMat_mul (x y : Fin A.N → ℂ) : A.leftMat (A.mul x y) = A.leftMat x * A.leftMat y :=
  (regular A).left_mul x y

/-- The left regular representation sends the unit to the identity matrix. -/
theorem leftMat_u : A.leftMat A.u = 1 := (regular A).left_one

variable (A) in
/-- An element is even and central. -/
def EvenCentral (t : Fin A.N → ℂ) : Prop :=
  A.γ *ᵥ t = t ∧ ∀ y, A.mul y t = A.mul t y

/-- The product of two even central elements is even central. -/
theorem evenCentral_mul {s t : Fin A.N → ℂ} (hs : A.EvenCentral s) (ht : A.EvenCentral t) :
    A.EvenCentral (A.mul s t) :=
  ⟨by rw [γ_mul, hs.1, ht.1], fun y => by
    rw [← mul_assoc', hs.2 y, mul_assoc', ht.2 y, ← mul_assoc']⟩

/-- The super star of an even central element is even central. -/
theorem evenCentral_sstar {t : Fin A.N → ℂ} (ht : A.EvenCentral t) : A.EvenCentral (A.sstar t) :=
  ⟨by rw [γ_sstar, ht.1], fun y => by
    rw [← sstar_sstar (A := A) y, ← sstar_mul, ← sstar_mul, ← ht.2]⟩

variable (A) in
/-- The left multiplications by the even central elements, a commutative star subalgebra. -/
def evenCentreMat : StarSubalgebra ℂ (Matrix (Fin A.N) (Fin A.N) ℂ) where
  carrier := {M | ∃ t, A.EvenCentral t ∧ M = A.leftMat t}
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨A.mul s t, evenCentral_mul hs ht, (leftMat_mul s t).symm⟩
  one_mem' := ⟨A.u, ⟨γ_u, fun y => by rw [one_mul', mul_one']⟩, leftMat_u.symm⟩
  add_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s + t, ⟨by rw [mulVec_add, hs.1, ht.1], fun y => by
      rw [mul_add, add_mul, hs.2, ht.2]⟩, (map_add A.leftMat s t).symm⟩
  zero_mem' := ⟨0, ⟨by rw [mulVec_zero], fun y => by rw [mul_zero, zero_mul]⟩, (map_zero _).symm⟩
  algebraMap_mem' c := ⟨c • A.u, ⟨by rw [mulVec_smul, γ_u], fun y => by
      rw [mul_smul, smul_mul, one_mul', mul_one']⟩, by
    rw [map_smul, leftMat_u, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨A.sstar t, evenCentral_sstar ht, by rw [leftMat_star]; rfl⟩

/-- **The blocks of a finite `*`-superalgebra**: even central self-adjoint projections, nonzero,
pairwise orthogonal, summing to the unit and spanning the even centre. -/
theorem exists_blocks (A : FinSuperStarAlgebra) :
    ∃ (r : ℕ) (z : Fin r → Fin A.N → ℂ), (∀ l, A.EvenCentral (z l)) ∧ (∀ l, A.sstar (z l) = z l) ∧
      (∀ l l', A.mul (z l) (z l') = if l = l' then z l else 0) ∧ (∀ l, z l ≠ 0) ∧
      ∑ l, z l = A.u ∧ ∀ t, A.EvenCentral t → ∃ c : Fin r → ℂ, t = ∑ l, c l • z l := by
  have comm : ∀ x ∈ A.evenCentreMat, ∀ y ∈ A.evenCentreMat, x * y = y * x := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [← leftMat_mul, ← leftMat_mul, ht.2]
  obtain ⟨r, P, Pmem, Pherm, Pmul, Pne, Psum, Pspan⟩ := SymPlGH.Algebra.Super.exists_minimalProjections _ comm
  choose z hz hPz using Pmem
  refine ⟨r, z, hz, fun l => leftMat_injective ?_, fun l l' => leftMat_injective ?_,
    fun l h => Pne l ?_, leftMat_injective ?_, fun t ht => ?_⟩
  · rw [leftMat_star, ← hPz, Pherm]
  · rw [leftMat_mul, ← hPz, ← hPz, Pmul]
    split_ifs
    · exact hPz l
    · exact (map_zero _).symm
  · rw [hPz, h, map_zero]
  · rw [map_sum, leftMat_u, ← Psum]
    exact Finset.sum_congr rfl fun l _ => (hPz l).symm
  · obtain ⟨c, hc⟩ := Pspan (A.leftMat t) ⟨t, ht, rfl⟩
    refine ⟨c, leftMat_injective ?_⟩
    rw [hc, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, hPz]

/-- A vector whose inner square vanishes is zero. -/
theorem inner_self_eq_zero' {n : ℕ} {x : Fin n → ℂ} (h : inner x x = 0) : x = 0 :=
  dotProduct_star_self_eq_zero.mp h

/-- **The supercentre is the even centre.** -/
theorem evenCentral_of_supercentral {t : Fin A.N → ℂ}
    (even : ∀ y, A.γ *ᵥ y = y → A.mul y t = A.mul t y)
    (odd : ∀ y, A.γ *ᵥ y = -y → A.mul y t = A.mul (A.γ *ᵥ t) y) : A.EvenCentral t := by
  have evenγ (y : Fin A.N → ℂ) (hy : A.γ *ᵥ y = y) : A.mul y (A.γ *ᵥ t) = A.mul (A.γ *ᵥ t) y := by
    have := congrArg (A.γ *ᵥ ·) (even y hy)
    simp only [γ_mul, hy] at this
    exact this
  have oddγ (y : Fin A.N → ℂ) (hy : A.γ *ᵥ y = -y) : A.mul y (A.γ *ᵥ t) = A.mul t y := by
    have := congrArg (A.γ *ᵥ ·) (odd y hy)
    simp only [γ_mul, hy, γ_γ] at this
    rw [neg_mul, mul_neg] at this
    exact neg_injective this
  set t₀ := A.ev t with ht₀
  set t₁ := A.od t with ht₁
  have tsplit : t = t₀ + t₁ := (ev_add_od t).symm
  have gt₀ : A.γ *ᵥ t₀ = t₀ := γ_ev t
  have gt₁ : A.γ *ᵥ t₁ = -t₁ := γ_od t
  have t₀central (y : Fin A.N → ℂ) : A.mul y t₀ = A.mul t₀ y := by
    rw [← ev_add_od y, add_mul, mul_add]
    have h1 : A.mul (A.ev y) t₀ = A.mul t₀ (A.ev y) := by
      rw [ht₀, show A.ev t = (1 / 2 : ℂ) • (t + A.γ *ᵥ t) from rfl, mul_smul, smul_mul, mul_add, add_mul,
        even _ (γ_ev y), evenγ _ (γ_ev y)]
    have h2 : A.mul (A.od y) t₀ = A.mul t₀ (A.od y) := by
      rw [ht₀, show A.ev t = (1 / 2 : ℂ) • (t + A.γ *ᵥ t) from rfl, mul_smul, smul_mul, mul_add, add_mul,
        odd _ (γ_od y), oddγ _ (γ_od y), add_comm]
    rw [h1, h2]
  have t₁super (y : Fin A.N → ℂ) : A.mul y t₁ = A.mul t₁ (A.γ *ᵥ y) := by
    rw [← ev_add_od y, mulVec_add, γ_ev, γ_od, add_mul, mul_add, mul_neg]
    have h1 : A.mul (A.ev y) t₁ = A.mul t₁ (A.ev y) := by
      rw [ht₁, show A.od t = (1 / 2 : ℂ) • (t - A.γ *ᵥ t) from rfl, mul_smul, smul_mul, mul_sub, sub_mul,
        even _ (γ_ev y), evenγ _ (γ_ev y)]
    have h2 : A.mul (A.od y) t₁ = -A.mul t₁ (A.od y) := by
      rw [ht₁, show A.od t = (1 / 2 : ℂ) • (t - A.γ *ᵥ t) from rfl, mul_smul, smul_mul, mul_sub, sub_mul,
        odd _ (γ_od y), oddγ _ (γ_od y), ← smul_neg, neg_sub]
    rw [h1, h2]
  have t₁sq : A.mul t₁ t₁ = 0 := by
    have h := t₁super t₁
    rw [gt₁, mul_neg] at h
    have : (2 : ℂ) • A.mul t₁ t₁ = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  set s := A.sstar t₁ with hs
  have ssuper (y : Fin A.N → ℂ) : A.mul y s = A.mul s (A.γ *ᵥ y) := by
    have h := t₁super (A.γ *ᵥ A.sstar y)
    rw [γ_γ] at h
    have h' := congrArg A.sstar h
    rw [sstar_mul, sstar_mul, sstar_sstar, γ_sstar, sstar_sstar] at h'
    exact h'.symm
  have t₁s : A.mul t₁ s = -A.mul s t₁ := by
    rw [ssuper t₁, gt₁, mul_neg]
  set w := A.mul s t₁ with hw
  have wsq : A.mul w w = 0 := by
    rw [hw, mul_assoc', ← mul_assoc' t₁, t₁s, neg_mul, mul_assoc', t₁sq, mul_zero, neg_zero,
      mul_zero]
  have wstar : A.sstar w = w := by rw [hw, sstar_mul, hs, sstar_sstar]
  have w0 : w = 0 := by
    apply inner_self_eq_zero'
    rw [inner_eq_τ, wstar, wsq]
    simp [τ]
  have t₁0 : t₁ = 0 := by
    apply inner_self_eq_zero'
    rw [inner_eq_τ, ← hs, ← hw, w0]
    simp [τ]
  rw [tsplit, t₁0, add_zero]
  exact ⟨gt₀, t₀central⟩

/-- **A graded two-sided ideal is the range of an even central idempotent**: the multiplication by
the component `p` of the unit in the ideal, along the trace-orthogonal complement. -/
theorem gradedIdeal_eq_range (I : Submodule ℂ (Fin A.N → ℂ)) (hl : ∀ x ∈ I, ∀ y, A.mul y x ∈ I)
    (hr : ∀ x ∈ I, ∀ y, A.mul x y ∈ I) (hγ : ∀ x ∈ I, A.γ *ᵥ x ∈ I) :
    ∃ p, A.EvenCentral p ∧ A.mul p p = p ∧ ∀ x, x ∈ I ↔ A.mul p x = x := by
  let Iperp : Submodule ℂ (Fin A.N → ℂ) :=
    { carrier := {x | ∀ i ∈ I, inner i x = 0}
      add_mem' := fun {a b} ha hb i hi => by
        simp only [inner, dotProduct_add] at *; rw [ha i hi, hb i hi, add_zero]
      zero_mem' := fun i _ => by simp [inner]
      smul_mem' := fun c a ha i hi => by
        simp only [inner, dotProduct_smul, smul_eq_mul] at *; rw [ha i hi]; simp }
  have perp_l : ∀ x ∈ Iperp, ∀ y, A.mul y x ∈ Iperp := fun x hx y i hi => by
    rw [inner_mul_left]; exact hx _ (hl i hi _)
  have perp_r : ∀ x ∈ Iperp, ∀ y, A.mul x y ∈ Iperp := fun x hx y i hi => by
    rw [inner_mul_right]; exact hx _ (hr i hi _)
  have perp_γ : ∀ x ∈ Iperp, A.γ *ᵥ x ∈ Iperp := fun x hx i hi => by
    rw [← γ_inner]; exact hx _ (hγ i hi)
  have inter : ∀ x, x ∈ I → x ∈ Iperp → x = 0 := fun x h1 h2 =>
    inner_self_eq_zero' (h2 x h1)
  have hsup : I ⊔ Iperp = ⊤ := eq_top_of_orthogonal _ fun j hj => by
    have hjp : j ∈ Iperp := fun i hi => hj i (Submodule.mem_sup_left hi)
    exact inner_self_eq_zero' (hj j (Submodule.mem_sup_right hjp))
  have split : ∀ x : Fin A.N → ℂ, ∃ a ∈ I, ∃ b ∈ Iperp, a + b = x := fun x => by
    have : x ∈ I ⊔ Iperp := hsup ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp this
    exact ⟨a, ha, b, hb, hab⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := split A.u
  -- the two ideals annihilate each other
  have zero_ab : ∀ a ∈ I, ∀ b ∈ Iperp, A.mul b a = 0 ∧ A.mul a b = 0 := fun a ha b hb =>
    mul_eq_zero_of_orthogonal I hl hr ha hb
  have pa : ∀ a ∈ I, A.mul p a = a := fun a ha => by
    have h := A.one_mul' a
    rw [← hpq, add_mul, (zero_ab a ha q hq).1, add_zero] at h
    exact h
  have ap : ∀ a ∈ I, A.mul a p = a := fun a ha => by
    have h := A.mul_one' a
    rw [← hpq, mul_add, (zero_ab a ha q hq).2, add_zero] at h
    exact h
  have central : ∀ y, A.mul y p = A.mul p y := fun y => by
    obtain ⟨a, ha, b, hb, rfl⟩ := split y
    rw [add_mul, mul_add, ap a ha, pa a ha, (zero_ab p hp b hb).1, (zero_ab p hp b hb).2]
  have even : A.γ *ᵥ p = p := by
    have h1 : A.γ *ᵥ p - p = q - A.γ *ᵥ q := by
      have := congrArg (A.γ *ᵥ ·) hpq
      simp only [mulVec_add, γ_u] at this
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm, hpq]
    have hI : A.γ *ᵥ p - p ∈ I := I.sub_mem (hγ p hp) hp
    have hP : A.γ *ᵥ p - p ∈ Iperp := h1 ▸ Iperp.sub_mem hq (perp_γ q hq)
    exact sub_eq_zero.mp (inter _ hI hP)
  refine ⟨p, ⟨even, central⟩, pa p hp, fun x => ⟨pa x, fun h => h ▸ hr p hp x⟩⟩

/-- **Every graded two-sided ideal is a sum of blocks.** -/
theorem gradedIdeal_eq_blocks {r : ℕ} {z : Fin r → Fin A.N → ℂ}
    (hmul : ∀ l l', A.mul (z l) (z l') = if l = l' then z l else 0) (hne : ∀ l, z l ≠ 0)
    (hspan : ∀ t, A.EvenCentral t → ∃ c : Fin r → ℂ, t = ∑ l, c l • z l)
    (I : Submodule ℂ (Fin A.N → ℂ)) (hl : ∀ x ∈ I, ∀ y, A.mul y x ∈ I)
    (hr : ∀ x ∈ I, ∀ y, A.mul x y ∈ I) (hγ : ∀ x ∈ I, A.γ *ᵥ x ∈ I) :
    ∃ S : Finset (Fin r), ∀ x, x ∈ I ↔ A.mul (∑ l ∈ S, z l) x = x := by
  obtain ⟨p, hpc, hpp, hpI⟩ := gradedIdeal_eq_range I hl hr hγ
  obtain ⟨c, rfl⟩ := hspan p hpc
  have pz : ∀ l, A.mul (∑ l', c l' • z l') (z l) = c l • z l := fun l => by
    rw [sum_mul, Finset.sum_eq_single l]
    · rw [smul_mul, hmul]; simp
    · intro l' _ hl'; rw [smul_mul, hmul]; simp [hl']
    · simp
  have hc : ∀ l, c l = 0 ∨ c l = 1 := fun l => by
    have h := congrArg (fun w => A.mul w (z l)) hpp
    rw [mul_assoc', pz, mul_smul, pz, smul_smul] at h
    have h2 : (c l * c l - c l) • z l = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have : c l * (c l - 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp this with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (sub_eq_zero.mp h4)
    · exact absurd h3 (hne l)
  refine ⟨Finset.univ.filter fun l => c l = 1, fun x => ?_⟩
  rw [hpI]
  have : ∑ l, c l • z l = ∑ l ∈ Finset.univ.filter (fun l => c l = 1), z l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hc l with h | h <;> simp [h]
  rw [this]

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
