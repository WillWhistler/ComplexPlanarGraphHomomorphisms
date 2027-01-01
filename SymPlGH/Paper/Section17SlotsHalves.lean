module

public import SymPlGH.Paper.Section17CutSlots

/-!
# Lemma 17.21 (i): the inner product of a summand of a colour wire, and the two halves of a Clifford summand

Let a space of coordinates `V = (ι → ℂ)`, with the inner product `⟨v, w⟩ = v* w`, carry an action `S` of the matrix
units of `⊕_j M_B` (indices `Blk × Fin B`, blocks `Prod.fst`) and a commuting action `T` of the matrix units of
`⊕_{j'} M_{B'}`, `T.E a b` standing for the right multiplication by `e_{ba}`. The actions **respect adjoints** when the
adjoint of `E a b` is `E b a` (`Units.RespectsAdjoints`). The multiplicity spaces are the corners
`Q_{jj'} = e_{(j,0),(j,0)} V e'_{(j',0),(j',0)}` of Lemma 17.21 (`corner`, with the base points `blkBase`).

* `slotVec_inner`: for actions respecting adjoints, the slot vectors `e_{(j,p),(j,0)} q e'_{(j',0),(j',p')}` of two
  vectors `q`, `q'` of `Q_{jj'}` have the inner products `[p = r] [p' = r'] ⟨q, q'⟩`;
* `slotSummandMap`: the map from the matrices `x` of order `B × B'` (the matrices from `S_{b,j'}` to `S_{a,j}`) to `V`,
  `x ↦ ∑ x_{pp'} e_{(j,p),(j,0)} q e'_{(j',0),(j',p')}`; the left units act on it by the matrix units on the left
  (`slotSummandMap_left`), the right units by the matrix units on the right (`slotSummandMap_right`);
* `summand_inner`: **when `Q_{jj'}` has dimension one, the inner product on the summand `(j, j')` of `V` is
  `c tr(x* y)` for a number `c > 0`**: there is `q ∈ Q_{jj'}` whose `slotSummandMap` is a bijection from the matrices onto
  the part of `V` on which the units of the blocks `j` and `j'` act as the identity, with
  `⟨Φ x, Φ y⟩ = c tr(x* y)`;
* `finrank_corner_halves`: a parity `P` of `V` (`P² = 1`) that carries the units of the block `j` to the units of the
  block `θ j` on both sides (`θ`, `θ'` involutions of the blocks) gives `dim Q_{θ j, θ' j'} = dim Q_{jj'}`;
* `perm_halves`, `perm_halves_ne`, `perm_halves_eq`: **so the bijection `ρ` of the multiplicity spaces commutes with
  the exchanges of the halves**, `ρ (θ j) = θ' (ρ j)`: it carries the two halves `j ≠ θ j` of a Clifford summand to the
  two halves of one summand, and a summand fixed by `θ` to a summand fixed by `θ'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix
open scoped ComplexOrder

/-- **An action of matrix units on a space of coordinates respects adjoints**: the adjoint of `E a b`, for the inner
product `⟨v, w⟩ = v* w`, is `E b a`. -/
def Units.RespectsAdjoints {ι I J : Type} [Fintype ι] [Fintype I] [DecidableEq I] [DecidableEq J] {blk : I → J}
    (S : Units (ι → ℂ) blk) : Prop :=
  ∀ (a b : I) (v w : ι → ℂ), star (S.E a b v) ⬝ᵥ w = star v ⬝ᵥ S.E b a w

section Inner

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {Blk' : Type} [Fintype Blk'] [DecidableEq Blk'] {B' : ℕ} [NeZero B']
  {S : Units (ι → ℂ) (Prod.fst : Blk × Fin B → Blk)} {T : Units (ι → ℂ) (Prod.fst : Blk' × Fin B' → Blk')}
  (hS : S.RespectsAdjoints) (hT : T.RespectsAdjoints)
  (comm : ∀ a b c d (v : ι → ℂ), S.E a b (T.E c d v) = T.E c d (S.E a b v))

include hS hT comm in
/-- **The slot vectors are orthogonal, with the inner products of the multiplicity space**: for `q`, `q'` in
`Q_{jj'}`, `⟨e_{(j,p),(j,0)} q e'_{(j',0),(j',p')}, e_{(j,r),(j,0)} q' e'_{(j',0),(j',r')}⟩ = [p = r] [p' = r'] ⟨q, q'⟩`. -/
theorem slotVec_inner {j : Blk} {j' : Blk'} {q q' : ι → ℂ} (hq' : q' ∈ corner S T blkBase blkBase j j')
    (p r : Fin B) (p' r' : Fin B') :
    star (S.E (j, p) (blkBase j) (T.E (j', p') (blkBase j') q)) ⬝ᵥ
        S.E (j, r) (blkBase j) (T.E (j', r') (blkBase j') q') =
      if p = r ∧ p' = r' then star q ⬝ᵥ q' else 0 := by
  rw [hS, S.mul]
  by_cases hpr : p = r
  · subst hpr
    rw [ite_eq_left ⟨rfl, rfl⟩, hT, ← comm, T.mul]
    by_cases hpr' : p' = r'
    · subst hpr'
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
      rw [mem_corner] at hq'
      rw [hq']
    · rw [ite_eq_right (fun h => hpr' (congrArg Prod.snd h.1)), map_zero, dotProduct_zero,
        ite_eq_right (fun h => hpr' h.2)]
  · rw [ite_eq_right (fun h => hpr (congrArg Prod.snd h.1)), dotProduct_zero, ite_eq_right (fun h => hpr h.1)]

variable (S T) in
/-- **The matrices of a summand in the coordinates**: `x ↦ ∑_{p,p'} x_{pp'} e_{(j,p),(j,0)} q e'_{(j',0),(j',p')}`, from
the matrices of order `B × B'` to `V`. -/
def slotSummandMap (j : Blk) (j' : Blk') (q : ι → ℂ) : Matrix (Fin B) (Fin B') ℂ →ₗ[ℂ] (ι → ℂ) where
  toFun x := ∑ p, ∑ p', x p p' • S.E (j, p) (blkBase j) (T.E (j', p') (blkBase j') q)
  map_add' x y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

include hS hT comm in
/-- **The inner product of a summand is `⟨q, q⟩ tr(x* y)`.** -/
theorem slotSummandMap_inner {j : Blk} {j' : Blk'} {q : ι → ℂ} (hq : q ∈ corner S T blkBase blkBase j j')
    (x y : Matrix (Fin B) (Fin B') ℂ) :
    star (slotSummandMap S T j j' q x) ⬝ᵥ slotSummandMap S T j j' q y = (star q ⬝ᵥ q) * trace (xᴴ * y) := by
  simp only [slotSummandMap, LinearMap.coe_mk, AddHom.coe_mk, star_sum, star_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  simp only [slotVec_inner hS hT comm hq, mul_ite, mul_zero]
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
/-- **The left units act on a summand by the matrix units on the left**: `e_{(j,p),(j,r)} Φ(x) = Φ(e_{pr} x)`. -/
theorem slotSummandMap_left (j : Blk) (j' : Blk') (q : ι → ℂ) (p r : Fin B) (x : Matrix (Fin B) (Fin B') ℂ) :
    S.E (j, p) (j, r) (slotSummandMap S T j j' q x) =
      slotSummandMap S T j j' q (Matrix.of fun s s' => if s = p then x r s' else 0) := by
  simp only [slotSummandMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, S.mul, Matrix.of_apply]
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
/-- **The right units act on a summand by the matrix units on the right**: the right multiplication
`T.E (j',p') (j',r')` by `e_{r'p'}` gives `Φ(x) e_{r'p'} = Φ(x e_{r'p'})`. -/
theorem slotSummandMap_right (j : Blk) (j' : Blk') (q : ι → ℂ) (p' r' : Fin B') (x : Matrix (Fin B) (Fin B') ℂ) :
    T.E (j', p') (j', r') (slotSummandMap S T j j' q x) =
      slotSummandMap S T j j' q (Matrix.of fun s s' => if s' = p' then x s r' else 0) := by
  simp only [slotSummandMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Matrix.of_apply]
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

/-- The squared norm of a coordinate vector is real and positive when the vector is not zero. -/
theorem star_dotProduct_self_eq_normSq {ι : Type} [Fintype ι] (q : ι → ℂ) :
    star q ⬝ᵥ q = ((∑ i, Complex.normSq (q i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

theorem sum_normSq_pos {ι : Type} [Fintype ι] {q : ι → ℂ} (hq : q ≠ 0) : 0 < ∑ i, Complex.normSq (q i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
  exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg (q k)) ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

include hS hT comm in
/-- **Lemma 17.21 (i), the inner product of a summand**: when the multiplicity space `Q_{jj'}` has dimension one,
there are a vector `q` of it and a number `c > 0` such that the map `Φ = slotSummandMap j j' q` from the matrices of order
`B × B'` to `V` is injective, has as range the part of `V` on which the units of the block `j` on the left and of the
block `j'` on the right act as the identity, carries the left and the right units to the matrix units on the left and
on the right, and `⟨Φ x, Φ y⟩ = c tr(x* y)`. -/
theorem summand_inner {j : Blk} {j' : Blk'} (h1 : finrank ℂ (corner S T blkBase blkBase j j') = 1) :
    ∃ (q : ι → ℂ) (c : ℝ), q ∈ corner S T blkBase blkBase j j' ∧ 0 < c ∧
      Function.Injective (slotSummandMap S T j j' q) ∧
      (∀ v : ι → ℂ, (∑ p, S.E (j, p) (j, p) (∑ p', T.E (j', p') (j', p') v) = v) ↔
        ∃ x, slotSummandMap S T j j' q x = v) ∧
      (∀ x y, star (slotSummandMap S T j j' q x) ⬝ᵥ slotSummandMap S T j j' q y = (c : ℂ) * trace (xᴴ * y)) := by
  obtain ⟨⟨q, hq⟩, hq0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := corner S T blkBase blkBase j j')).mp (by rw [h1]; exact one_pos)
  have hq0' : q ≠ 0 := fun h => hq0 (Subtype.ext h)
  have hspan := (finrank_eq_one_iff_of_nonzero' (⟨q, hq⟩ : corner S T blkBase blkBase j j') hq0).mp h1
  have hinner := slotSummandMap_inner hS hT comm hq
  refine ⟨q, ∑ i, Complex.normSq (q i), hq, sum_normSq_pos hq0', ?_, ?_, ?_⟩
  · intro x y hxy
    have hd : slotSummandMap S T j j' q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 := hinner (x - y) (x - y)
    rw [hd, star_zero, zero_dotProduct, star_dotProduct_self_eq_normSq] at h0
    have hc : ((∑ i, Complex.normSq (q i) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sum_normSq_pos hq0').ne'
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
      simp only [slotSummandMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
      rw [← map_smul, ← map_smul, hx, ← comm, T.mul_same (j', p') (blkBase j') (j', p') rfl,
        S.mul_same (j, p) (blkBase j) (j, p) rfl]
    · rintro ⟨x, rfl⟩
      have hR : (∑ p', T.E (j', p') (j', p') (slotSummandMap S T j j' q x)) = slotSummandMap S T j j' q x := by
        simp only [slotSummandMap_right comm, ← map_sum]
        congr 1
        ext s s'
        simp [Matrix.sum_apply]
      have hL : (∑ p, S.E (j, p) (j, p) (slotSummandMap S T j j' q x)) = slotSummandMap S T j j' q x := by
        simp only [slotSummandMap_left comm, ← map_sum]
        congr 1
        ext s s'
        simp [Matrix.sum_apply]
      rw [hR, hL]
  · intro x y
    rw [hinner, star_dotProduct_self_eq_normSq]

end Inner

/-! ## The two halves of a Clifford summand -/

section Halves

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {Blk' : Type} [Fintype Blk'] [DecidableEq Blk'] {B' : ℕ} [NeZero B']
  {S : Units (ι → ℂ) (Prod.fst : Blk × Fin B → Blk)} {T : Units (ι → ℂ) (Prod.fst : Blk' × Fin B' → Blk')}
  {P : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {θ : Blk → Blk} {θ' : Blk' → Blk'}
  (hPP : ∀ v, P (P v) = v) (hθ : ∀ j, θ (θ j) = j) (hθ' : ∀ j', θ' (θ' j') = j')
  (hPS : ∀ a b v, P (S.E a b v) = S.E (θ a.1, a.2) (θ b.1, b.2) (P v))
  (hPT : ∀ a b v, P (T.E a b v) = T.E (θ' a.1, a.2) (θ' b.1, b.2) (P v))

include hPS hPT in
theorem parity_mem_corner {j : Blk} {j' : Blk'} {v : ι → ℂ} (hv : v ∈ corner S T blkBase blkBase j j') :
    P v ∈ corner S T blkBase blkBase (θ j) (θ' j') := by
  rw [mem_corner] at hv ⊢
  conv_rhs => rw [← hv]
  rw [hPS, hPT]
  rfl

include hPP hθ hθ' hPS hPT in
/-- **The parity exchanges the multiplicity spaces of the halves**: `dim Q_{θ j, θ' j'} = dim Q_{jj'}`. -/
theorem finrank_corner_halves (j : Blk) (j' : Blk') :
    finrank ℂ (corner S T blkBase blkBase (θ j) (θ' j')) = finrank ℂ (corner S T blkBase blkBase j j') := by
  let e : corner S T blkBase blkBase j j' ≃ₗ[ℂ] corner S T blkBase blkBase (θ j) (θ' j') :=
    { toFun := fun v => ⟨P v, parity_mem_corner hPS hPT v.2⟩
      map_add' := fun v w => Subtype.ext (by simp)
      map_smul' := fun c v => Subtype.ext (by simp)
      invFun := fun v => ⟨P v, by
        have h := parity_mem_corner hPS hPT v.2
        rwa [hθ, hθ'] at h⟩
      left_inv := fun v => Subtype.ext (hPP v)
      right_inv := fun v => Subtype.ext (hPP v) }
  exact e.finrank_eq.symm

include hPP hθ hθ' hPS hPT in
/-- **Lemma 17.21 (i), the halves of a Clifford summand**: if the multiplicity spaces have the dimensions
`dim Q_{jj'} = [ρ j = j']`, then `ρ (θ j) = θ' (ρ j)`. -/
theorem perm_halves {ρ : Blk → Blk'}
    (hρ : ∀ j j', finrank ℂ (corner S T blkBase blkBase j j') = if ρ j = j' then 1 else 0) (j : Blk) :
    ρ (θ j) = θ' (ρ j) := by
  have h := finrank_corner_halves hPP hθ hθ' hPS hPT j (ρ j)
  rw [hρ, hρ, ite_eq_left rfl] at h
  by_contra hne
  rw [ite_eq_right hne] at h
  exact zero_ne_one h

include hPP hθ hθ' hPS hPT in
/-- **The two halves of a Clifford summand go to the two halves of one summand**: if `θ j ≠ j` then
`θ' (ρ j) ≠ ρ j`, for an injective `ρ`. -/
theorem perm_halves_ne {ρ : Blk → Blk'} (hinj : Function.Injective ρ)
    (hρ : ∀ j j', finrank ℂ (corner S T blkBase blkBase j j') = if ρ j = j' then 1 else 0) {j : Blk}
    (hj : θ j ≠ j) : θ' (ρ j) ≠ ρ j := by
  intro h
  apply hj
  apply hinj
  rw [perm_halves hPP hθ hθ' hPS hPT hρ, h]

include hPP hθ hθ' hPS hPT in
/-- **A summand fixed by the exchange goes to a summand fixed by the exchange.** -/
theorem perm_halves_eq {ρ : Blk → Blk'}
    (hρ : ∀ j j', finrank ℂ (corner S T blkBase blkBase j j') = if ρ j = j' then 1 else 0) {j : Blk}
    (hj : θ j = j) : θ' (ρ j) = ρ j := by
  rw [← perm_halves hPP hθ hθ' hPS hPT hρ, hj]

end Halves

end SymPlGH.Paper.Section17
