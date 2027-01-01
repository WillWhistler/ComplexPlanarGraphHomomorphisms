module

public import SymPlGH.Paper.Section14StepsChannelAlgebra

/-!
# The criterion on parts (Section 14.6, Step 4)

Let a channel `Φ(X) = ∑_l G_l X G_l^*` have the normal form `Φ(X) = ∑_k W E'_k X E'_k W^*`, with
`W E_0 W^* = E_0`, and let `G_l 𝟙 = v_l 𝟙`, `G_l^* 𝟙 = conj(v_l) 𝟙`. Suppose that the matrix
`A = ∑_l conj(v_l) G_l` (`critMat`) has nonnegative entries and vanishes only where every `G_l` does.

* `critMat_eq` : `A = W E'_0`, where `E'_0` is the minimal projection of the class of the label `0`.
* `exists_perm_of_orthonormal` : a nonnegative real matrix with orthonormal columns vanishes off the graph
  of a permutation.
* `criterion_on_parts` (**the criterion on parts**): there is a permutation `τ` of the parts such that `W`
  vanishes from a part `S` to every part other than `τ(S)`; that is, `W` maps the span of the colours of each
  part onto that of a part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCommutant

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
open scoped ComplexConjugate ComplexOrder

/-- **A nonnegative real matrix with orthonormal columns vanishes off the graph of a permutation.** -/
theorem exists_perm_of_orthonormal {d : ℕ} (m : Fin d → Fin d → ℝ) (nn : ∀ q p, 0 ≤ m q p)
    (on : ∀ p p', ∑ q, m q p * m q p' = if p = p' then 1 else 0) :
    ∃ τ : Equiv.Perm (Fin d), ∀ q p, q ≠ τ p → m q p = 0 := by
  have ex : ∀ p, ∃ q, m q p ≠ 0 := fun p => by
    by_contra h
    push_neg at h
    have := on p p
    simp [h] at this
  choose τ hτ using ex
  have disj : ∀ p p' q, p ≠ p' → m q p * m q p' = 0 := fun p p' q hne => by
    have := on p p'
    rw [if_neg hne] at this
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_nonneg (nn q p) (nn q p')).mp this q
      (Finset.mem_univ _)
  have inj : Function.Injective τ := fun p p' e => by
    by_contra hne
    have := disj p p' (τ p) hne
    rw [e] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hτ p (e ▸ h)
    · exact hτ p' h
  have bij : Function.Bijective τ := Finite.injective_iff_bijective.mp inj
  refine ⟨Equiv.ofBijective τ bij, fun q p hq => ?_⟩
  obtain ⟨p', rfl⟩ := bij.2 q
  have hne : p ≠ p' := fun e => hq (by rw [e]; rfl)
  have := disj p p' (τ p') hne
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h (hτ p')

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]
variable (A : SideAlgebra ι r d) (B : Set (Matrix ι ι ℂ))
variable {L : Type} [Fintype L] (G : L → Matrix ι ι ℂ) (v : L → ℂ)

/-- **The matrix of the criterion on parts**, `A = ∑_l conj(v_l) G_l`. -/
def critMat : Matrix ι ι ℂ := ∑ l, conj (v l) • G l

local notation "𝟙" => (fun _ : ι => (1 : ℂ))

theorem single_mulVec_one (z j : ι) : (Matrix.single z j (1 : ℂ)) *ᵥ 𝟙 = Pi.single z 1 := by
  funext x
  simp only [mulVec, dotProduct, mul_one, Matrix.single_apply]
  by_cases hx : z = x
  · subst hx; simp
  · simp [hx, Pi.single_apply, Ne.symm hx]

theorem mulVec_single_apply (M : Matrix ι ι ℂ) (x z : ι) : (M *ᵥ Pi.single z 1) x = M x z := by
  simp [mulVec, dotProduct, Pi.single_apply]

variable {W : Matrix ι ι ℂ}

/-- **`A = W E'_0`.** -/
theorem critMat_eq (hU : W * Wᴴ = 1) (h1 : W *ᵥ 𝟙 = 𝟙)
    (hform : ∀ X, kraus G X = ∑ k : Cls A B, W * Ep A B k * X * Ep A B k * Wᴴ)
    (hv' : ∀ l, (G l)ᴴ *ᵥ 𝟙 = conj (v l) • 𝟙) :
    critMat G v = W * Ep A B (Quotient.mk _ 0) := by
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  have h1' : Wᴴ *ᵥ 𝟙 = 𝟙 := by
    conv_lhs => rw [← h1]
    rw [mulVec_mulVec, WW, one_mulVec]
  have key : ∀ X : Matrix ι ι ℂ, critMat G v *ᵥ (X *ᵥ 𝟙) = (W * Ep A B (Quotient.mk _ 0)) *ᵥ (X *ᵥ 𝟙) := by
    intro X
    have lhs : kraus G X *ᵥ 𝟙 = critMat G v *ᵥ (X *ᵥ 𝟙) := by
      simp only [kraus, Matrix.sum_mulVec, critMat]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mulVec_mulVec, hv', mulVec_smul, mulVec_mulVec]
      rw [Matrix.smul_mul]; exact (Matrix.smul_mulVec (conj (v l)) (G l * X) _).symm
    have rhs : (∑ k : Cls A B, W * Ep A B k * X * Ep A B k * Wᴴ) *ᵥ 𝟙 =
        (W * Ep A B (Quotient.mk _ 0)) *ᵥ (X *ᵥ 𝟙) := by
      simp only [Matrix.sum_mulVec]
      rw [Finset.sum_eq_single (Quotient.mk _ 0)]
      · rw [← mulVec_mulVec, h1', ← mulVec_mulVec, Ep_mulVec_one, if_pos rfl, mulVec_mulVec]
      · intro k _ hk
        rw [← mulVec_mulVec, h1', ← mulVec_mulVec, Ep_mulVec_one, if_neg (Ne.symm hk), mulVec_zero]
      · simp
    rw [← lhs, ← rhs, hform]
  ext x z
  have := congrFun (key (Matrix.single z z 1)) x
  rwa [single_mulVec_one, mulVec_single_apply, mulVec_single_apply] at this

/-- **The criterion on parts**: `W` vanishes from each part to every part other than its image. -/
theorem criterion_on_parts (hU : W * Wᴴ = 1) (h1 : W *ᵥ 𝟙 = 𝟙) (hE0 : W * A.E 0 * Wᴴ = A.E 0)
    (hform : ∀ X, kraus G X = ∑ k : Cls A B, W * Ep A B k * X * Ep A B k * Wᴴ)
    (hv' : ∀ l, (G l)ᴴ *ᵥ 𝟙 = conj (v l) • 𝟙)
    (hnn : ∀ x z, 0 ≤ critMat G v x z) (hvan : ∀ x z, critMat G v x z = 0 → ∀ l, G l x z = 0) :
    ∃ τ : Equiv.Perm (Fin d), ∀ x a, A.part x ≠ τ (A.part a) → W x a = 0 := by
  classical
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  -- `A E_0 = W E_0` and `W E_0 = E_0 W`
  have AE0 : critMat G v * A.E 0 = W * A.E 0 := by
    rw [critMat_eq A B G v hU h1 hform hv', Matrix.mul_assoc, Ep_mul_E, if_pos rfl]
  have comm0 : W * A.E 0 = A.E 0 * W := by
    conv_rhs => rw [← hE0]
    rw [Matrix.mul_assoc, WW, Matrix.mul_one]
  -- the sums over the parts
  set w : ι → Fin d → ℂ := fun x p => ∑ b ∈ Finset.univ.filter (fun b => A.part b = p), W x b with hw
  have rep : ∀ p : Fin d, ∃ a, A.part a = p := fun p => by
    have := A.part_card p
    have hpos : 0 < (Finset.univ.filter fun x => A.part x = p).card := by
      rw [this]; exact Nat.pos_of_ne_zero (NeZero.ne r)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  have WE0 : ∀ (M : Matrix ι ι ℂ) x a,
      (M * A.E 0) x a = (r : ℂ)⁻¹ * ∑ b ∈ Finset.univ.filter (fun b => A.part b = A.part a), M x b := by
    intro M x a
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [A.E_zero]
    split_ifs <;> ring
  have E0W : ∀ x a,
      (A.E 0 * W) x a = (r : ℂ)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y => A.part y = A.part x), W y a := by
    intro x a
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [A.E_zero]
    by_cases h : A.part x = A.part y
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  have wA : ∀ x p, w x p = ∑ b ∈ Finset.univ.filter (fun b => A.part b = p), critMat G v x b := by
    intro x p
    obtain ⟨a, rfl⟩ := rep p
    have := congrFun (congrFun AE0 x) a
    rw [WE0, WE0] at this
    exact (mul_left_cancel₀ (inv_ne_zero hr) this).symm
  have wnn : ∀ x p, 0 ≤ w x p := fun x p => by
    rw [wA]; exact Finset.sum_nonneg fun b _ => hnn x b
  have wpart : ∀ x x' p, A.part x = A.part x' → w x p = w x' p := by
    intro x x' p hxx
    obtain ⟨a, rfl⟩ := rep p
    have e1 := congrFun (congrFun comm0 x) a
    have e2 := congrFun (congrFun comm0 x') a
    rw [WE0, E0W] at e1 e2
    have : w x (A.part a) = ∑ y ∈ Finset.univ.filter (fun y => A.part y = A.part x), W y a :=
      mul_left_cancel₀ (inv_ne_zero hr) e1
    rw [this, hxx]
    exact (mul_left_cancel₀ (inv_ne_zero hr) e2).symm
  have wreal : ∀ x p, w x p = ((w x p).re : ℂ) := fun x p => by
    have := Complex.nonneg_iff.mp (wnn x p)
    apply Complex.ext <;> simp [this.2.symm]
  -- the real matrix of `W` on the range of `E_0`
  choose rp hrp using rep
  set m : Fin d → Fin d → ℝ := fun q p => (w (rp q) p).re with hm
  have wm : ∀ x p, w x p = (m (A.part x) p : ℂ) := fun x p => by
    rw [hm]; simp only
    rw [← wreal, wpart x (rp (A.part x)) p (hrp _).symm]
  have mnn : ∀ q p, 0 ≤ m q p := fun q p => (Complex.nonneg_iff.mp (wnn (rp q) p)).1
  have inner : ∀ p p', ∑ x, conj (w x p) * w x p' = if p = p' then (r : ℂ) else 0 := by
    intro p p'
    have : ∀ x, conj (w x p) * w x p' = ∑ a ∈ Finset.univ.filter (fun b => A.part b = p),
        ∑ b ∈ Finset.univ.filter (fun b => A.part b = p'), star (W x a) * W x b := fun x => by
      simp only [hw, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; rfl
    simp only [this]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun b => A.part b = p')]
    have u : ∀ a b, ∑ x, star (W x a) * W x b = if a = b then 1 else 0 := fun a b => by
      have := congrFun (congrFun WW a) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp only [u]
    by_cases hpp : p = p'
    · subst hpp
      rw [if_pos rfl]
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_ite_eq _ _ _]
      simp only [Finset.mem_filter] at *
      rw [Finset.sum_congr rfl fun a (ha : a ∈ Finset.univ.filter fun b => A.part b = p) => by
        rw [if_pos (Finset.mem_filter.mp ha)]]
      rw [Finset.sum_const, A.part_card, nsmul_eq_mul, mul_one]
    · rw [if_neg hpp]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      rw [if_neg]
      rintro rfl
      exact hpp ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have on : ∀ p p', ∑ q, m q p * m q p' = if p = p' then 1 else 0 := by
    intro p p'
    have e := inner p p'
    simp only [wm, Complex.conj_ofReal] at e
    rw [← Finset.sum_fiberwise_of_maps_to (g := A.part) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)] at e
    have e' : ∀ q, ∑ x ∈ Finset.univ.filter (fun x => A.part x = q),
        (m (A.part x) p : ℂ) * (m (A.part x) p' : ℂ) = (r : ℂ) * ((m q p : ℂ) * (m q p' : ℂ)) := fun q => by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, A.part_card,
        nsmul_eq_mul]
    simp only [e', ← Finset.mul_sum] at e
    have e2 : ((∑ q, m q p * m q p' : ℝ) : ℂ) = ((if p = p' then 1 else 0 : ℝ) : ℂ) := by
      push_cast
      apply mul_left_cancel₀ hr
      rw [e]; split_ifs <;> simp
    exact_mod_cast e2
  obtain ⟨τ, hτ⟩ := exists_perm_of_orthonormal m mnn on
  -- `W` lies in the span of the `G_l`
  have span : W ∈ Submodule.span ℂ (Set.range G) := by
    rw [kraus_span_eq G (fun k : Cls A B => W * Ep A B k) fun X => by
      rw [hform]; simp only [kraus, conjTranspose_mul, Ep_herm, Matrix.mul_assoc]]
    have hmem : ∑ k : Cls A B, W * Ep A B k ∈ Submodule.span ℂ (Set.range fun k : Cls A B => W * Ep A B k) :=
      Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨k, rfl⟩
    rwa [← Matrix.mul_sum, sum_Ep, Matrix.mul_one] at hmem
  refine ⟨τ, fun x a hxa => ?_⟩
  have m0 : m (A.part x) (A.part a) = 0 := hτ _ _ hxa
  have w0 : w x (A.part a) = 0 := by rw [wm, m0]; simp
  rw [wA] at w0
  have Az : critMat G v x a = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn x b).mp w0 a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have Gz := hvan x a Az
  refine Submodule.span_induction (p := fun X _ => X x a = 0) ?_ ?_ ?_ ?_ span
  · rintro _ ⟨l, rfl⟩; exact Gz l
  · simp
  · intro X Y _ _ hX hY; simp [hX, hY]
  · intro c X _ hX; simp [hX]

end SymPlGH.Paper.StepsCommutant
