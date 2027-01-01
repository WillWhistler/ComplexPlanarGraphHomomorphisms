module

public import SymPlGH.Paper.Section13Renumberings

/-!
# Lemma 13.27(e): a comparison is the sum of the components of the renumberings that it allows

For numbers `i, j` the comparison `D_{ji}` of the number `j` on the first side of an edge with the
number `i` on the second is the operator `η ⊗ η' ↦ ∑_a η γ_j(e_a) ⊗ γ_i(e_a) η'` on the edge
`𝒩 ⊗ 𝒩` (`comparison`). With as many numbers of each sort as labels, it is the sum of the
projections `Q_g = π_g^* π_g` over the renumberings `g` with `g(i) = j`
(`comparison_eq_sum_resolution`).

The proof: `π_g D_{ji} = [g(i) = j] π_g`, since `α_g` is an automorphism (`α_g L_w = L_{α_g w} α_g`),
the product is associative (`m (R_u ⊗ L_w) = m (1 ⊗ L_{uw})`), `α_g γ_i = γ_{g(i)}`, and
`∑_a γ_j(e_a) γ_{j'}(e_a) = [j = j'] 1`; then `D_{ji} = ∑_g π_g^* π_g D_{ji}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Renumberings

open Matrix
open scoped Matrix Kronecker

section Abstract

variable {K : Type} [Fintype K] [DecidableEq K] (m : Matrix K (K × K) ℂ)

/-- Left multiplication `η' ↦ w η'`. -/
def lmul (w : K → ℂ) : Matrix K K ℂ := Matrix.of fun t b => ∑ s, m t (s, b) * w s

/-- Right multiplication `η ↦ η u`. -/
def rmul (u : K → ℂ) : Matrix K K ℂ := Matrix.of fun t a => ∑ s, m t (a, s) * u s

/-- The product `u w`. -/
def prod (u w : K → ℂ) : K → ℂ := fun i => ∑ s, ∑ t, m i (s, t) * u s * w t

variable {m}

theorem alpha_mul_lmul {α : Matrix K K ℂ}
    (hom : ∀ i a b, ∑ t, α i t * m t (a, b) = ∑ s, ∑ s', m i (s, s') * α s a * α s' b)
    (w : K → ℂ) : α * lmul m w = lmul m (α *ᵥ w) * α := by
  ext i b
  simp only [Matrix.mul_apply, lmul, Matrix.of_apply, Matrix.mulVec, dotProduct]
  calc ∑ t, α i t * ∑ s, m t (s, b) * w s
        = ∑ s, w s * ∑ t, α i t * m t (s, b) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, w s * ∑ s₁, ∑ s₂, m i (s₁, s₂) * α s₁ s * α s₂ b := by simp only [hom]
    _ = ∑ s₁, ∑ s₂, ∑ s, m i (s₁, s₂) * (α s₁ s * w s) * α s₂ b := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s₂, (∑ s₁, m i (s₁, s₂) * ∑ s, α s₁ s * w s) * α s₂ b := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]

theorem mul_rmul_lmul
    (assoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
    (u w : K → ℂ) :
    m * (rmul m u ⊗ₖ lmul m w) = m * ((1 : Matrix K K ℂ) ⊗ₖ lmul m (prod m u w)) := by
  ext i ⟨a, b⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have inner : ∀ x s, ∑ b', m x (s, b') * lmul m w b' b =
      ∑ r, w r * ∑ y, m x (y, b) * m y (s, r) := by
    intro x s
    simp only [lmul, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, assoc x s r b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  calc ∑ a', ∑ b', m i (a', b') * (rmul m u a' a * lmul m w b' b)
        = ∑ b', ∑ s, (∑ a', m i (a', b') * m a' (a, s)) * (u s * lmul m w b' b) := by
          simp only [rmul, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ b', ∑ s, (∑ x, m i (a, x) * m x (s, b')) * (u s * lmul m w b' b) := by
          simp only [assoc i a]
    _ = ∑ x, m i (a, x) * ∑ s, u s * ∑ b', m x (s, b') * lmul m w b' b := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, s]; rw [Finset.sum_comm]
          conv_lhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x, m i (a, x) * lmul m (prod m u w) x b := by
          simp only [inner]
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          simp only [lmul, prod, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
          conv_lhs => enter [2, s]; rw [Finset.sum_comm]
          conv_lhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring

theorem lmul_add_sum {ι : Type} (t : Finset ι) (w : ι → K → ℂ) :
    lmul m (∑ c ∈ t, w c) = ∑ c ∈ t, lmul m (w c) := by
  ext a b
  simp only [lmul, Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq K] in
theorem one_kronecker_sum [DecidableEq K] {ι : Type} (t : Finset ι) (A : ι → Matrix K K ℂ) :
    (1 : Matrix K K ℂ) ⊗ₖ (∑ c ∈ t, A c) = ∑ c ∈ t, (1 : Matrix K K ℂ) ⊗ₖ A c := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem lmul_zero : lmul m (0 : K → ℂ) = 0 := by
  ext a b
  simp [lmul]

end Abstract

section SlotResolution

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- The image `γ_j(e_c)` of the label `c` at the number `j`, as a vector of the algebra of
numberings. -/
def slotVec (j : Fin (n + 2)) (c : F.Pt) : Fin k → ℂ := fun t => F.compSlotImage sort R c j t ()

/-- **The comparison** `D_{ji}` of the number `j` on the first side of an edge with the number `i`
on the second: `η ⊗ η' ↦ ∑_a η γ_j(e_a) ⊗ γ_i(e_a) η'`. -/
def comparison (j i : Fin (n + 2)) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  ∑ c : F.Pt, rmul (F.compMulOf sort R.ι) (slotVec R j c) ⊗ₖ lmul (F.compMulOf sort R.ι) (slotVec R i c)

theorem sum_slotVec (j : Fin (n + 2)) : ∑ c : F.Pt, slotVec R j c = R.ιᴴ *ᵥ F.frameUnit sort := by
  have h := R.sum_compSlotImage_sort (s := sort j) (i := j) rfl
  have all : ∑ c : F.Pt, F.compSlotImage sort R c j =
      Matrix.of fun t (_ : Unit) => (R.ιᴴ *ᵥ F.frameUnit sort) t := by
    rw [← h, Fintype.sum_sigma, Finset.sum_eq_single (sort j)]
    · intro t _ ht
      exact Finset.sum_eq_zero fun x _ => R.compSlotImage_eq_zero ht
    · simp
  funext t
  have := congrFun (congrFun all t) ()
  simp only [Matrix.sum_apply, Matrix.of_apply] at this
  simp only [Finset.sum_apply, slotVec]
  exact this

theorem sum_prod_slotVec (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (j j' : Fin (n + 2)) :
    ∑ c : F.Pt, prod (F.compMulOf sort R.ι) (slotVec R j c) (slotVec R j' c) =
      if j = j' then R.ιᴴ *ᵥ F.frameUnit sort else 0 := by
  have per : ∀ c, prod (F.compMulOf sort R.ι) (slotVec R j c) (slotVec R j' c) =
      if j = j' then slotVec R j c else 0 := by
    intro c
    funext t
    have := congrFun (congrFun (R.compSlotImage_mul_point (F.card_pt_of_full sort full) c j j') t) ()
    simp only [Matrix.mul_apply, columnTensor_apply, Fintype.sum_prod_type] at this
    simp only [prod]
    rw [show (∑ s, ∑ t', F.compMulOf sort R.ι t (s, t') * slotVec R j c s * slotVec R j' c t') =
      ∑ s, ∑ t', F.compMulOf sort R.ι t (s, t') *
        (F.compSlotImage sort R c j s () * F.compSlotImage sort R c j' t' ()) from
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [slotVec]; ring,
      this]
    split_ifs <;> rfl
  simp only [per]
  split_ifs with h
  · subst h; exact sum_slotVec R _
  · simp

theorem lmul_unit : lmul (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) = 1 := by
  ext t b
  simp only [lmul, Matrix.of_apply, Matrix.one_apply]
  rw [← R.compMulOf_unit_mul t b]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem slotVec_moves (g : SlotPerm (F.slotCount sort)) (i : Fin (n + 2)) (c : F.Pt) :
    R.α g *ᵥ slotVec R i c = slotVec R (slotPerm sort g i) c := by
  funext t
  have := congrFun (congrFun (R.compSlotImage_moves g c i) t) ()
  simp only [Matrix.mul_apply, Fintype.sum_unique] at this
  simp only [Matrix.mulVec, dotProduct, slotVec]
  exact this

/-- `π_g D_{ji} = [g(i) = j] π_g`. -/
theorem compPi_mul_comparison (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (g : SlotPerm (F.slotCount sort)) (j i : Fin (n + 2)) :
    F.compPi sort R.ι R.α g * comparison R j i =
      if slotPerm sort g i = j then F.compPi sort R.ι R.α g else 0 := by
  have hpi : F.compPi sort R.ι R.α g = (F.compMulOf sort R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) := by
    rw [compPi_eq, pi_eq_mul]
  have step : ∀ c, (F.compMulOf sort R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) *
      (rmul (F.compMulOf sort R.ι) (slotVec R j c) ⊗ₖ lmul (F.compMulOf sort R.ι) (slotVec R i c)) =
      (F.compMulOf sort R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
        lmul (F.compMulOf sort R.ι) (prod (F.compMulOf sort R.ι) (slotVec R j c) (slotVec R (slotPerm sort g i) c))) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) := by
    intro c
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      alpha_mul_lmul (resolution_hom R g), slotVec_moves,
      show rmul (F.compMulOf sort R.ι) (slotVec R j c) ⊗ₖ (lmul (F.compMulOf sort R.ι) (slotVec R (slotPerm sort g i) c) * R.α g) =
        (rmul (F.compMulOf sort R.ι) (slotVec R j c) ⊗ₖ lmul (F.compMulOf sort R.ι) (slotVec R (slotPerm sort g i) c)) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, mul_rmul_lmul R.compMulOf_assoc]
  rw [hpi, comparison, Matrix.mul_sum]
  simp only [step]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← one_kronecker_sum, ← lmul_add_sum,
    sum_prod_slotVec R full]
  split_ifs with h1 h2 h2
  · rw [lmul_unit, one_kronecker_one, Matrix.mul_one]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [lmul_zero, kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- **Lemma 13.27(e), first half.** With as many numbers of each sort as labels, the comparison
`D_{ji}` is the sum of the projections `Q_g = π_g^* π_g` over the renumberings `g` with
`g(i) = j`. -/
theorem comparison_eq_sum_resolution (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (j i : Fin (n + 2)) :
    comparison R j i = ∑ g ∈ Finset.univ.filter (fun g : SlotPerm (F.slotCount sort) =>
      slotPerm sort g i = j), (F.compPi sort R.ι R.α g)ᴴ * F.compPi sort R.ι R.α g := by
  conv_lhs => rw [← Matrix.one_mul (comparison R j i), ← R.pi_complete]
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mul_assoc, compPi_mul_comparison R full]
  split_ifs <;> simp

end SlotResolution

end SymPlGH.Paper.Renumberings
