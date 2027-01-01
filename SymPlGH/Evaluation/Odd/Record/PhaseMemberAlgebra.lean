module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar

/-!
# The algebra of the phase identities at a moved member

See Section 15.

The tree state `u : R → T` of a record input is twisted by its top label `g` and the cup system
`c = v^* : T → R` by `g⁻¹` (`RecordDatum.term_twistedLeft`, the gate `g' g = 1`). At the unit their
matrices satisfy `u (L_x ⊗ 1) = (L_{α_g x} ⊗ 1) u` and `c (L_y ⊗ 1) = (L_{α_g⁻¹ y} ⊗ 1) c`, and the closed
composite `c u` is `L_γ ⊗ 1` with `γ = v^* u`. For a central self-adjoint idempotent `e` (the component at
which the two densities are formed) put `e' = α_g⁻¹ e`. Then:

* `stateDensity_unit_eq`: `Π (e u u^*) Π = (e u)(e u)^*` when `Π` is self-adjoint and fixes `e u`;
* `costateDensity_unit_eq`: `Π (e c^* c) Π = (c e Π)^* (c e Π)`;
* `densities_mul_eq`: **the product of the two densities is `L_{α_g(e' (e' γ)^*)} u c e Π`** (Lemma 15.24,
  with the twist);
* `BlockIdems`: the central idempotents of the simple blocks of `e R` with coordinates over the record field
  (Lemma 15.24: the central idempotents `1_α` of the simple blocks of `e R`);
* `blockCoord`: the block coordinates `γ_α` of `e α_g(γ)`; `twistedCoeff_eq`: `α_g(e' (e' γ)^*)` is
  `∑ conj(γ_α) 1_α`; `reading_eq_blockCoord`: when `ζ_α(α_g⁻¹ e) = 1`,
  `ζ_α(γ) = ∑ γ_α ζ_α(α_g⁻¹ 1_α)` (the reading carried to the moved member).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

namespace PhaseMember

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ## The involution and the slot permutations on `R` -/

omit laws in
/-- The star of the record is additive. -/
theorem star_add (x y : R.Reg → L.K) : R.star (x + y) = R.star x + R.star y := by
  funext i
  simp only [RecordDatum.star, leftMul_add, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib,
    Pi.add_apply]

omit laws in
/-- The star of the record is conjugate-linear. -/
theorem star_smul (k : L.K) (x : R.Reg → L.K) : R.star (k • x) = R.conj k • R.star x := by
  funext i
  simp only [RecordDatum.star, leftMul_smul, Matrix.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit laws in
/-- The star of zero is zero. -/
theorem star_zero : R.star (0 : R.Reg → L.K) = 0 := by
  have h := star_smul (R := R) 0 0
  simpa using h

omit laws in
/-- The star of the record commutes with finite sums. -/
theorem star_sum {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) :
    R.star (∑ i ∈ s, f i) = ∑ i ∈ s, R.star (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [star_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, star_add, ih]

include laws in
/-- The slot action of `g` undoes that of `g⁻¹`. -/
theorem slotAction_inv_cancel (g : R.Perms) (x : R.Reg → L.K) :
    R.slotAction g *ᵥ (R.slotAction g⁻¹ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one, Matrix.one_mulVec]

include laws in
/-- The slot action of `g⁻¹` undoes that of `g`. -/
theorem slotAction_cancel_inv (g : R.Perms) (x : R.Reg → L.K) :
    R.slotAction g⁻¹ *ᵥ (R.slotAction g *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← laws.slotAction_mul, inv_mul_cancel, laws.slotAction_one, Matrix.one_mulVec]

omit laws in
/-- An element is central exactly when it commutes with every element under the record product. -/
theorem isCentral_iff_prod' (z : R.Reg → L.K) : R.IsCentral z ↔ ∀ b, R.prod z b = R.prod b z := by
  constructor
  · intro h b
    rw [prod_eq_leftMul_mulVec, h, ← prod_eq_rightMul_mulVec]
  · intro h
    unfold IsCentral
    ext i j
    have h1 := congrFun (h (Pi.single j 1)) i
    rw [prod_eq_leftMul_mulVec, prod_eq_rightMul_mulVec] at h1
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1

include laws in
/-- The slot action of a permutation preserves central elements. -/
theorem isCentral_slotAction (g : R.Perms) {x : R.Reg → L.K} (hx : R.IsCentral x) :
    R.IsCentral (R.slotAction g *ᵥ x) := by
  rw [isCentral_iff_prod'] at hx ⊢
  intro b
  rw [← slotAction_inv_cancel laws g b, ← R.slotAction_prod laws, ← R.slotAction_prod laws, hx]

omit laws in
/-- The reading is linear in the vector. -/
theorem reading_sum {ι : Type} (s : Finset ι) (k : ι → L.K) (f : ι → R.Reg → L.K) :
    ∑ i, R.reading i * (∑ a ∈ s, k a • f a) i = ∑ a ∈ s, k a * ∑ i, R.reading i * f a i := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ## The central idempotents of the blocks -/

/-- **The central idempotents of the simple blocks of `e R`** (Section 15), with coordinates over the
record field: central, self-adjoint, nonzero, orthogonal idempotents with sum `e`, the field splitting the
centre of `e R` (every `e z`, `z` central, is a combination of the `1_α`). -/
structure BlockIdems {n : ℕ} (e : R.Reg → L.K) (b : Fin n → R.Reg → L.K) : Prop where
  central : ∀ α, R.IsCentral (b α)
  star_eq : ∀ α, R.star (b α) = b α
  orth : ∀ α β, R.prod (b α) (b β) = if α = β then b α else 0
  sum_eq : ∑ α, b α = e
  ne_zero : ∀ α, b α ≠ 0
  split : ∀ z, R.IsCentral z → ∃ γ : Fin n → L.K, R.prod e z = ∑ α, γ α • b α

variable {laws}

omit laws in
/-- The record product commutes with finite sums on the left. -/
theorem prod_sum_left {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) (y : R.Reg → L.K) :
    R.prod (∑ i ∈ s, f i) y = ∑ i ∈ s, R.prod (f i) y := by
  funext j
  simp only [RecordDatum.prod, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

omit laws in
/-- The record product commutes with finite sums on the right. -/
theorem prod_sum_right {ι : Type} (s : Finset ι) (x : R.Reg → L.K) (f : ι → R.Reg → L.K) :
    R.prod x (∑ i ∈ s, f i) = ∑ i ∈ s, R.prod x (f i) := by
  funext j
  simp only [RecordDatum.prod, Finset.sum_apply, Finset.mul_sum]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

omit laws in
/-- The record product is linear on the left under scalars. -/
theorem prod_smul_left (k : L.K) (x y : R.Reg → L.K) : R.prod (k • x) y = k • R.prod x y := by
  funext j
  simp only [RecordDatum.prod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit laws in
/-- The record product is linear on the right under scalars. -/
theorem prod_smul_right (k : L.K) (x y : R.Reg → L.K) : R.prod x (k • y) = k • R.prod x y := by
  funext j
  simp only [RecordDatum.prod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit laws in
/-- The record product with zero on the left is zero. -/
theorem prod_zero_left (y : R.Reg → L.K) : R.prod 0 y = 0 := by
  funext j; simp [RecordDatum.prod]

namespace BlockIdems

variable {n : ℕ} {e : R.Reg → L.K} {b : Fin n → R.Reg → L.K}

/-- The product of a combination of the blocks with one block. -/
theorem prod_comb (h : BlockIdems e b) (γ : Fin n → L.K) (β : Fin n) :
    R.prod (∑ α, γ α • b α) (b β) = γ β • b β := by
  rw [prod_sum_left, Finset.sum_eq_single β]
  · rw [prod_smul_left, h.orth]; simp
  · intro α _ hα
    rw [prod_smul_left, h.orth]; simp [hα]
  · intro h'
    exact absurd (Finset.mem_univ β) h'

/-- **The blocks are independent.** -/
theorem coeff_eq_zero (h : BlockIdems e b) {γ : Fin n → L.K} (hγ : ∑ α, γ α • b α = 0) : γ = 0 := by
  funext β
  have h1 := h.prod_comb γ β
  rw [hγ, prod_zero_left] at h1
  by_contra hne
  exact h.ne_zero β (by
    have := congrArg (fun v => (γ β)⁻¹ • v) h1
    simpa [smul_smul, inv_mul_cancel₀ hne] using this.symm)

/-- **The block coordinates are unique.** -/
theorem coeff_unique (h : BlockIdems e b) {γ δ : Fin n → L.K}
    (hγ : ∑ α, γ α • b α = ∑ α, δ α • b α) : γ = δ := by
  have h0 : ∑ α, (γ - δ) α • b α = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hγ, sub_self]
  exact sub_eq_zero.mp (h.coeff_eq_zero h0)

/-- The central idempotent `e` fixes every block idempotent. -/
theorem prod_e_block (h : BlockIdems e b) (β : Fin n) : R.prod e (b β) = b β := by
  have := h.prod_comb (fun _ => 1) β
  simpa [h.sum_eq] using this

/-- The central idempotent `e` is self-adjoint. -/
theorem star_e (h : BlockIdems e b) : R.star e = e := by
  rw [← h.sum_eq, star_sum]
  exact Finset.sum_congr rfl fun α _ => h.star_eq α

/-- The central idempotent `e` is idempotent. -/
theorem prod_e_e (h : BlockIdems e b) : R.prod e e = e := by
  nth_rewrite 2 [← h.sum_eq]
  rw [prod_sum_right]
  simp only [h.prod_e_block]
  exact h.sum_eq

/-- The idempotent `e` of block idempotents is central. -/
theorem e_central (h : BlockIdems e b) : R.IsCentral e := by
  rw [isCentral_iff_prod']
  intro z
  rw [← h.sum_eq, prod_sum_left, prod_sum_right]
  refine Finset.sum_congr rfl fun α _ => ?_
  exact ((isCentral_iff_prod' _).mp (h.central α) z)

/-- The product of two combinations of the blocks is the combination of the products of coordinates. -/
theorem prod_combs (h : BlockIdems e b) (γ δ : Fin n → L.K) :
    R.prod (∑ α, γ α • b α) (∑ α, δ α • b α) = ∑ α, (γ α * δ α) • b α := by
  rw [prod_sum_right]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [prod_smul_right, h.prod_comb, smul_smul, mul_comm]

/-- The involution on a combination of the blocks conjugates the coordinates. -/
theorem star_comb (h : BlockIdems e b) (γ : Fin n → L.K) :
    R.star (∑ α, γ α • b α) = ∑ α, R.conj (γ α) • b α := by
  rw [star_sum]
  simp only [star_smul, h.star_eq]

end BlockIdems

/-! ## The block coordinates of the coefficient at the moved member -/

variable (laws)

/-- **The block coordinates `γ_α` of `e α_g(γ)`** over the blocks of `e R` (Section 15). -/
def blockCoord {n : ℕ} {e : R.Reg → L.K} {b : Fin n → R.Reg → L.K} (h : BlockIdems e b) (g : R.Perms)
    {γ : R.Reg → L.K} (hγ : R.IsCentral γ) : Fin n → L.K :=
  Classical.choose (h.split _ (isCentral_slotAction laws g hγ))

/-- The cut of a slot-moved central element by `e` is the combination of the block idempotents with
the block coordinates. -/
theorem blockCoord_spec {n : ℕ} {e : R.Reg → L.K} {b : Fin n → R.Reg → L.K} (h : BlockIdems e b)
    (g : R.Perms) {γ : R.Reg → L.K} (hγ : R.IsCentral γ) :
    R.prod e (R.slotAction g *ᵥ γ) = ∑ α, blockCoord laws h g hγ α • b α :=
  Classical.choose_spec (h.split _ (isCentral_slotAction laws g hγ))

/-- **The twisted coefficient of the product of the densities** is `∑ conj(γ_α) 1_α`: with
`e' = α_g⁻¹ e`, `α_g(e' (e' γ)^*) = (e α_g γ)^* e = ∑ conj(γ_α) 1_α`. -/
theorem twistedCoeff_eq {n : ℕ} {e : R.Reg → L.K} {b : Fin n → R.Reg → L.K} (h : BlockIdems e b)
    (g : R.Perms) {γ : R.Reg → L.K} (hγ : R.IsCentral γ) :
    R.slotAction g *ᵥ R.prod (R.slotAction g⁻¹ *ᵥ e) (R.star (R.prod (R.slotAction g⁻¹ *ᵥ e) γ)) =
      ∑ α, R.conj (blockCoord laws h g hγ α) • b α := by
  have he := h.e_central
  rw [R.slotAction_prod laws, slotAction_inv_cancel laws, R.slotAction_star laws, R.slotAction_prod laws,
    slotAction_inv_cancel laws, blockCoord_spec laws h g hγ, star_sum]
  simp only [star_smul, h.star_eq]
  rw [prod_sum_right]
  simp only [prod_smul_right, h.prod_e_block]

/-- **The reading carried to the moved member** (Section 15): if
`ζ_α(α_g⁻¹ e) = 1` then `ζ_α(γ) = ∑ γ_α ζ_α(α_g⁻¹ 1_α)` for central `γ`. -/
theorem reading_eq_blockCoord {n : ℕ} {e : R.Reg → L.K} {b : Fin n → R.Reg → L.K} (h : BlockIdems e b)
    (g : R.Perms) {γ : R.Reg → L.K} (hγ : R.IsCentral γ)
    (hread : ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ e) i = 1) :
    ∑ i, R.reading i * γ i =
      ∑ α, blockCoord laws h g hγ α * ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ b α) i := by
  have he := h.e_central
  have he' : R.IsCentral (R.slotAction g⁻¹ *ᵥ e) := isCentral_slotAction laws _ he
  have hm := laws.reading_mul _ _ he' hγ
  rw [hread, one_mul] at hm
  rw [← hm]
  have : R.prod (R.slotAction g⁻¹ *ᵥ e) γ = ∑ α, blockCoord laws h g hγ α • (R.slotAction g⁻¹ *ᵥ b α) := by
    have key : R.slotAction g⁻¹ *ᵥ R.prod e (R.slotAction g *ᵥ γ) = R.prod (R.slotAction g⁻¹ *ᵥ e) γ := by
      rw [R.slotAction_prod laws, slotAction_cancel_inv laws]
    rw [← key, blockCoord_spec laws h g hγ, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  rw [this, reading_sum]

/-- **The block coordinates vanish with `e' γ`.** -/
theorem blockCoord_eq_zero {n : ℕ} {e : R.Reg → L.K} {b : Fin n → R.Reg → L.K} (h : BlockIdems e b)
    (g : R.Perms) {γ : R.Reg → L.K} (hγ : R.IsCentral γ) (hs : R.prod (R.slotAction g⁻¹ *ᵥ e) γ = 0) :
    blockCoord laws h g hγ = 0 := by
  apply h.coeff_eq_zero
  rw [← blockCoord_spec laws h g hγ]
  have : R.slotAction g *ᵥ R.prod (R.slotAction g⁻¹ *ᵥ e) γ = R.prod e (R.slotAction g *ᵥ γ) := by
    rw [R.slotAction_prod laws, slotAction_inv_cancel laws]
  rw [← this, hs, Matrix.mulVec_zero]

/-- **The block coordinates vanish with `s s^* s`, `s = e' γ`** (Lemma 15.24, the zero case). -/
theorem blockCoord_eq_zero_of_cube {n : ℕ} {e : R.Reg → L.K} {b : Fin n → R.Reg → L.K} (h : BlockIdems e b)
    (g : R.Perms) {γ : R.Reg → L.K} (hγ : R.IsCentral γ)
    (hs : R.prod (R.prod (R.prod (R.slotAction g⁻¹ *ᵥ e) γ) (R.star (R.prod (R.slotAction g⁻¹ *ᵥ e) γ)))
      (R.prod (R.slotAction g⁻¹ *ᵥ e) γ) = 0) :
    blockCoord laws h g hγ = 0 := by
  set k := blockCoord laws h g hγ
  have hσ : R.slotAction g *ᵥ R.prod (R.slotAction g⁻¹ *ᵥ e) γ = ∑ α, k α • b α := by
    rw [R.slotAction_prod laws, slotAction_inv_cancel laws]
    exact blockCoord_spec laws h g hγ
  have h3 : ∑ α, (k α * R.conj (k α) * k α) • b α = 0 := by
    have := congrArg (fun v => R.slotAction g *ᵥ v) hs
    simp only [Matrix.mulVec_zero] at this
    rw [R.slotAction_prod laws, R.slotAction_prod laws, R.slotAction_star laws, hσ, h.star_comb,
      h.prod_combs, h.prod_combs] at this
    exact this
  have h0 := h.coeff_eq_zero h3
  funext α
  have hα := congrFun h0 α
  simp only [Pi.zero_apply] at hα ⊢
  rcases mul_eq_zero.mp hα with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exact (map_eq_zero R.conj).mp h2
  · exact h1

end PhaseMember

end SymPlGH.Evaluation.Odd.Record
