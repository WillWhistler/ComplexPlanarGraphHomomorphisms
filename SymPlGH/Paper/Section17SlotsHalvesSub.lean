module

public import SymPlGH.Paper.Section17SlotsHalves

/-!
# Lemma 17.21 (i) on a part of the coordinates: the inner product of a summand, and the halves of a Clifford summand

The statements of `Section17SlotsHalves` for actions of matrix units on a subspace `W` of a space of coordinates
`ι → ℂ`, with the inner product of the coordinates (as for the part of a grade of the colour wire, the range of its
grade reader):

* `slotVecSub_inner`, `slotSummandMapSub`, `slotSummandMapSub_inner`, `summandSub_inner`: **when the multiplicity space
  `Q_{jj'}` has dimension one, the inner product on the summand `(j, j')` is `c tr(x* y)` for a number `c > 0`**;
* `finrank_cornerSub_halves`, `permSub_halves`, `permSub_halves_ne`, `permSub_halves_eq`: **a parity exchanging the
  units of the halves carries the halves of a Clifford summand to the halves of one summand**, on any space with two
  actions of matrix units.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix
open scoped ComplexOrder

/-- **An action of matrix units on a subspace of coordinates respects adjoints** for the inner product of the
coordinates. -/
def Units.RespectsAdjointsSub {ι I J : Type} [Fintype ι] [Fintype I] [DecidableEq I] [DecidableEq J] {blk : I → J}
    {W : Submodule ℂ (ι → ℂ)} (S : Units W blk) : Prop :=
  ∀ (a b : I) (v w : W), star ((S.E a b v : W) : ι → ℂ) ⬝ᵥ (w : ι → ℂ) = star (v : ι → ℂ) ⬝ᵥ ((S.E b a w : W) : ι → ℂ)

section Inner

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Submodule ℂ (ι → ℂ)}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {Blk' : Type} [Fintype Blk'] [DecidableEq Blk'] {B' : ℕ} [NeZero B']
  {S : Units W (Prod.fst : Blk × Fin B → Blk)} {T : Units W (Prod.fst : Blk' × Fin B' → Blk')}
  (hS : S.RespectsAdjointsSub) (hT : T.RespectsAdjointsSub)
  (comm : ∀ a b c d (v : W), S.E a b (T.E c d v) = T.E c d (S.E a b v))

include hS hT comm in
/-- **The slot vectors are orthogonal, with the inner products of the multiplicity space.** -/
theorem slotVecSub_inner {j : Blk} {j' : Blk'} {q q' : W} (hq' : q' ∈ corner S T blkBase blkBase j j')
    (p r : Fin B) (p' r' : Fin B') :
    star ((S.E (j, p) (blkBase j) (T.E (j', p') (blkBase j') q) : W) : ι → ℂ) ⬝ᵥ
        ((S.E (j, r) (blkBase j) (T.E (j', r') (blkBase j') q') : W) : ι → ℂ) =
      if p = r ∧ p' = r' then star (q : ι → ℂ) ⬝ᵥ (q' : ι → ℂ) else 0 := by
  rw [hS, S.mul]
  by_cases hpr : p = r
  · subst hpr
    rw [ite_eq_left ⟨rfl, rfl⟩, hT, ← comm, T.mul]
    by_cases hpr' : p' = r'
    · subst hpr'
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
      rw [mem_corner] at hq'
      rw [hq']
    · rw [ite_eq_right (fun h => hpr' (congrArg Prod.snd h.1)), map_zero, Submodule.coe_zero, dotProduct_zero,
        ite_eq_right (fun h => hpr' h.2)]
  · rw [ite_eq_right (fun h => hpr (congrArg Prod.snd h.1)), Submodule.coe_zero, dotProduct_zero,
      ite_eq_right (fun h => hpr h.1)]

variable (S T) in
/-- **The matrices of a summand in the coordinates of the subspace.** -/
def slotSummandMapSub (j : Blk) (j' : Blk') (q : W) : Matrix (Fin B) (Fin B') ℂ →ₗ[ℂ] W where
  toFun x := ∑ p, ∑ p', x p p' • S.E (j, p) (blkBase j) (T.E (j', p') (blkBase j') q)
  map_add' x y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

include hS hT comm in
/-- **The inner product of a summand is `⟨q, q⟩ tr(x* y)`.** -/
theorem slotSummandMapSub_inner {j : Blk} {j' : Blk'} {q : W} (hq : q ∈ corner S T blkBase blkBase j j')
    (x y : Matrix (Fin B) (Fin B') ℂ) :
    star ((slotSummandMapSub S T j j' q x : W) : ι → ℂ) ⬝ᵥ ((slotSummandMapSub S T j j' q y : W) : ι → ℂ) =
      (star (q : ι → ℂ) ⬝ᵥ (q : ι → ℂ)) * trace (xᴴ * y) := by
  simp only [slotSummandMapSub, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul, star_sum,
    star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  simp only [slotVecSub_inner hS hT comm hq, mul_ite, mul_zero]
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_eq_single p (fun r hr => Finset.sum_eq_zero fun r' _ => by
    rw [ite_eq_right (fun h => hr h.1), mul_zero])]
  rw [Fintype.sum_eq_single p' (fun r' hr' => by rw [ite_eq_right (fun h => hr' h.2), mul_zero])]
  rw [ite_eq_left ⟨rfl, rfl⟩]
  ring

include comm in
/-- **The left units act on a summand by the matrix units on the left.** -/
theorem slotSummandMapSub_left (j : Blk) (j' : Blk') (q : W) (p r : Fin B) (x : Matrix (Fin B) (Fin B') ℂ) :
    S.E (j, p) (j, r) (slotSummandMapSub S T j j' q x) =
      slotSummandMapSub S T j j' q (Matrix.of fun s s' => if s = p then x r s' else 0) := by
  simp only [slotSummandMapSub, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, S.mul, Matrix.of_apply]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single p]
  · simp only [ite_true, and_true]
  · intro s _ hs
    simp only [ite_eq_right hs, zero_smul, Finset.sum_const_zero]
  · simp
  · intro s _ hs
    refine Finset.sum_eq_zero fun p' _ => ?_
    rw [ite_eq_right fun h => hs (congrArg Prod.snd h.1).symm, smul_zero]
  · simp

include comm in
/-- **The right units act on a summand by the matrix units on the right.** -/
theorem slotSummandMapSub_right (j : Blk) (j' : Blk') (q : W) (p' r' : Fin B') (x : Matrix (Fin B) (Fin B') ℂ) :
    T.E (j', p') (j', r') (slotSummandMapSub S T j j' q x) =
      slotSummandMapSub S T j j' q (Matrix.of fun s s' => if s' = p' then x s r' else 0) := by
  simp only [slotSummandMapSub, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Matrix.of_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [← comm, T.mul]
  rw [Finset.sum_eq_single r', Finset.sum_eq_single p']
  · simp only [ite_true, and_true]
  · intro s' _ hs'
    simp only [ite_eq_right hs', zero_smul]
  · simp
  · intro s' _ hs'
    rw [ite_eq_right fun h => hs' (congrArg Prod.snd h.1).symm, map_zero, smul_zero]
  · simp

include hS hT comm in
/-- **Lemma 17.21 (i), the inner product of a summand, on a subspace**: when the multiplicity space `Q_{jj'}` has
dimension one, there are `q ∈ Q_{jj'}` and `c > 0` such that `Φ = slotSummandMapSub j j' q` is injective, has as range
the part on which the units of the blocks `j` and `j'` act as the identity, and `⟨Φ x, Φ y⟩ = c tr(x* y)`. -/
theorem summandSub_inner {j : Blk} {j' : Blk'} (h1 : finrank ℂ (corner S T blkBase blkBase j j') = 1) :
    ∃ (q : W) (c : ℝ), q ∈ corner S T blkBase blkBase j j' ∧ 0 < c ∧
      Function.Injective (slotSummandMapSub S T j j' q) ∧
      (∀ v : W, (∑ p, S.E (j, p) (j, p) (∑ p', T.E (j', p') (j', p') v) = v) ↔
        ∃ x, slotSummandMapSub S T j j' q x = v) ∧
      (∀ x y, star ((slotSummandMapSub S T j j' q x : W) : ι → ℂ) ⬝ᵥ ((slotSummandMapSub S T j j' q y : W) : ι → ℂ) =
        (c : ℂ) * trace (xᴴ * y)) := by
  obtain ⟨⟨q, hq⟩, hq0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := corner S T blkBase blkBase j j')).mp (by rw [h1]; exact one_pos)
  have hq0' : q ≠ 0 := fun h => hq0 (Subtype.ext h)
  have hq0c : (q : ι → ℂ) ≠ 0 := fun h => hq0' (Subtype.ext h)
  have hspan := (finrank_eq_one_iff_of_nonzero' (⟨q, hq⟩ : corner S T blkBase blkBase j j') hq0).mp h1
  have hinner := slotSummandMapSub_inner hS hT comm hq
  refine ⟨q, ∑ i, Complex.normSq ((q : ι → ℂ) i), hq, sum_normSq_pos hq0c, ?_, ?_, ?_⟩
  · intro x y hxy
    have hd : slotSummandMapSub S T j j' q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 := hinner (x - y) (x - y)
    rw [hd, Submodule.coe_zero, star_zero, zero_dotProduct, star_dotProduct_self_eq_normSq] at h0
    have hc : ((∑ i, Complex.normSq ((q : ι → ℂ) i) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sum_normSq_pos hq0c).ne'
    have ht : trace ((x - y)ᴴ * (x - y)) = 0 := by
      rcases mul_eq_zero.mp h0.symm with h | h
      · exact absurd h hc
      · exact h
    exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht)
  · intro v
    constructor
    · intro hv
      have hc : ∀ (p : Fin B) (p' : Fin B'), ∃ c : ℂ, c • q =
          S.E (blkBase j) (j, p) (T.E (blkBase j') (j', p') v) := by
        intro p p'
        obtain ⟨c, hc⟩ := hspan ⟨_, slot_mem (base := blkBase) (base' := blkBase) comm (j, p) (j', p') v⟩
        exact ⟨c, congrArg Subtype.val hc⟩
      choose x hx using hc
      refine ⟨Matrix.of x, ?_⟩
      conv_rhs => rw [← hv]
      simp only [slotSummandMapSub, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
      rw [← map_smul, ← map_smul, hx, ← comm, T.mul_same (j', p') (blkBase j') (j', p') rfl,
        S.mul_same (j, p) (blkBase j) (j, p) rfl]
    · rintro ⟨x, rfl⟩
      have hR : (∑ p', T.E (j', p') (j', p') (slotSummandMapSub S T j j' q x)) = slotSummandMapSub S T j j' q x := by
        simp only [slotSummandMapSub_right comm, ← map_sum]
        congr 1
        ext s s'
        simp [Matrix.sum_apply]
      have hL : (∑ p, S.E (j, p) (j, p) (slotSummandMapSub S T j j' q x)) = slotSummandMapSub S T j j' q x := by
        simp only [slotSummandMapSub_left comm, ← map_sum]
        congr 1
        ext s s'
        simp [Matrix.sum_apply]
      rw [hR, hL]
  · intro x y
    rw [hinner, star_dotProduct_self_eq_normSq]

end Inner

/-! ## The two halves of a Clifford summand, on any space -/

section Halves

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {Blk' : Type} [Fintype Blk'] [DecidableEq Blk'] {B' : ℕ} [NeZero B']
  {S : Units V (Prod.fst : Blk × Fin B → Blk)} {T : Units V (Prod.fst : Blk' × Fin B' → Blk')}
  {P : V →ₗ[ℂ] V} {θ : Blk → Blk} {θ' : Blk' → Blk'}
  (hPP : ∀ v, P (P v) = v) (hθ : ∀ j, θ (θ j) = j) (hθ' : ∀ j', θ' (θ' j') = j')
  (hPS : ∀ a b v, P (S.E a b v) = S.E (θ a.1, a.2) (θ b.1, b.2) (P v))
  (hPT : ∀ a b v, P (T.E a b v) = T.E (θ' a.1, a.2) (θ' b.1, b.2) (P v))

include hPS hPT in
theorem parity_mem_cornerSub {j : Blk} {j' : Blk'} {v : V} (hv : v ∈ corner S T blkBase blkBase j j') :
    P v ∈ corner S T blkBase blkBase (θ j) (θ' j') := by
  rw [mem_corner] at hv ⊢
  conv_rhs => rw [← hv]
  rw [hPS, hPT]
  rfl

include hPP hθ hθ' hPS hPT in
/-- **The parity exchanges the multiplicity spaces of the halves.** -/
theorem finrank_cornerSub_halves (j : Blk) (j' : Blk') :
    finrank ℂ (corner S T blkBase blkBase (θ j) (θ' j')) = finrank ℂ (corner S T blkBase blkBase j j') := by
  let e : corner S T blkBase blkBase j j' ≃ₗ[ℂ] corner S T blkBase blkBase (θ j) (θ' j') :=
    { toFun := fun v => ⟨P v, parity_mem_cornerSub hPS hPT v.2⟩
      map_add' := fun v w => Subtype.ext (by simp)
      map_smul' := fun c v => Subtype.ext (by simp)
      invFun := fun v => ⟨P v, by
        have h := parity_mem_cornerSub hPS hPT v.2
        rwa [hθ, hθ'] at h⟩
      left_inv := fun v => Subtype.ext (hPP v)
      right_inv := fun v => Subtype.ext (hPP v) }
  exact e.finrank_eq.symm

include hPP hθ hθ' hPS hPT in
/-- **The halves of a Clifford summand**: `ρ (θ j) = θ' (ρ j)`. -/
theorem permSub_halves {ρ : Blk → Blk'}
    (hρ : ∀ j j', finrank ℂ (corner S T blkBase blkBase j j') = if ρ j = j' then 1 else 0) (j : Blk) :
    ρ (θ j) = θ' (ρ j) := by
  have h := finrank_cornerSub_halves hPP hθ hθ' hPS hPT j (ρ j)
  rw [hρ, hρ, ite_eq_left rfl] at h
  by_contra hne
  rw [ite_eq_right hne] at h
  exact zero_ne_one h

include hPP hθ hθ' hPS hPT in
theorem permSub_halves_ne {ρ : Blk → Blk'} (hinj : Function.Injective ρ)
    (hρ : ∀ j j', finrank ℂ (corner S T blkBase blkBase j j') = if ρ j = j' then 1 else 0) {j : Blk}
    (hj : θ j ≠ j) : θ' (ρ j) ≠ ρ j := by
  intro h
  apply hj
  apply hinj
  rw [permSub_halves hPP hθ hθ' hPS hPT hρ, h]

include hPP hθ hθ' hPS hPT in
theorem permSub_halves_eq {ρ : Blk → Blk'}
    (hρ : ∀ j j', finrank ℂ (corner S T blkBase blkBase j j') = if ρ j = j' then 1 else 0) {j : Blk}
    (hj : θ j = j) : θ' (ρ j) = ρ j := by
  rw [← permSub_halves hPP hθ hθ' hPS hPT hρ, hj]

end Halves

end SymPlGH.Paper.Section17
