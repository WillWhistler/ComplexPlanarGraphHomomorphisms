module

public import SymPlGH.Evaluation.Odd.Record.AvailableTransport
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReachLive
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerGrams
public import SymPlGH.Evaluation.Odd.Record.GramZero
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful
public import SymPlGH.Evaluation.Odd.Record.DensityPowersPass

@[expose] public section

attribute [local simp] Function.swap

/-!
# Minimal available projections from actual Grams over the coefficient field

Lemma 15.17 (available projections; finite rays; the scalar assertion at a minimal available
projection), Lemma 15.17 (the support of the partial trace of `V`), Theorem 15.1 (the position of a
pair of copied points).

* Below a nonzero available projection lies a minimal one (`exists_minimalAvail_under`); below the support of an actual
  bent Gram `δ p` of a nonzero reader `V` lies a minimal available `e` below which no nonzero central idempotent kills
  `V` (`minimalAvail_of_bend`; from a global support, `minimalAvail_in_uncut_support`).
* The Gram of a bimodule state has a positive semidefinite complex left multiplication (`psd_unit_gram`); an actual
  element of the field has its left multiplication on finitely many rays (`powers_of_actual_unit`), so an actual Gram
  is a nonzero multiple of an available projection (`unit_gram_available_of_pow`), and at a minimal available `k` its
  left multiplication is a multiple of `L_k` (`scalar_leftMul_of_avail_gram`).
* Minimality is carried by the slot automorphisms (`minimalAvail_slot_translate`); one nonzero overlap with an available
  projection puts a minimal available projection below it (`minimalAvail_fixed_of_overlap`); a minimal available
  projection under a sum of available projections lies under one of them (`minimalAvail_under_sum`).
-/

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Every nonzero available projection lies above a minimal available projection. -/
theorem exists_minimalAvail_under (hL : R.Laws) {Av : (R.Reg → L.K) → Prop}
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z) {p : R.Reg → L.K} (hp : Av p) (hp0 : p ≠ 0) :
    ∃ e, R.MinimalAvail Av e ∧ R.prod e p = e := by
  classical
  let S := (finite_centralIdem (R := R) hL).toFinset
  let D := fun x => S.filter (fun y => R.prod y x = y)
  let T := S.filter (fun y => Av y ∧ y ≠ 0 ∧ R.prod y p = y)
  have hS : ∀ x, Av x → x ∈ S := by
    intro x hx
    simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using (show R.IsCentralIdem x from hAv x hx)
  have hm : p ∈ T := Finset.mem_filter.mpr ⟨hS _ hp, hp, hp0, (hAv _ hp).2⟩
  obtain ⟨e, hem, hle⟩ := Finset.exists_min_image T (fun x => (D x).card) ⟨p, hm⟩
  obtain ⟨heS, he, he0, hep⟩ := Finset.mem_filter.mp hem
  refine ⟨e, ⟨he, he0, ?_⟩, hep⟩
  intro q hq hqe
  by_cases h0 : q = 0
  · exact Or.inl h0
  right
  have hsub : ∀ x, R.prod x q = x → R.prod x e = x := by
    intro x hx
    rw [← hx, R.prod_assoc hL, hqe]
  have hqp : R.prod q p = q := by rw [← hqe, R.prod_assoc hL, hep]
  have ht : q ∈ T := Finset.mem_filter.mpr ⟨hS _ hq, hq, h0, hqp⟩
  have hde : D q = D e := Finset.eq_of_subset_of_card_le (by
    intro x hx
    obtain ⟨hxS, hxq⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxS, hsub x hxq⟩) (hle q ht)
  have hem' : e ∈ D q := hde.symm ▸ (show e ∈ D e from Finset.mem_filter.mpr ⟨heS, (hAv _ he).2⟩)
  have heq : R.prod e q = e := (Finset.mem_filter.mp hem').2
  rw [R.prod_comm_of_central (hAv _ he).1, hqe] at heq
  exact heq

/-- A minimal available projection from the bend of a bimodule map, for a record datum with the snake identities. -/
theorem minimalAvail_of_bend {Av : (R.Reg → L.K) → Prop}
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    {b : Fin R.letters} {V : R.OMap [b] [b]} (hs : R.Snake)
    (hv : R.OBimod laws V) (hx : V ≠ 0) {p : R.Reg → L.K} (hp : Av p)
    {δ : L.K} (hg : R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws b V)) = δ • p) :
    ∃ e, R.MinimalAvail Av e ∧ R.prod e p = e ∧
      ∀ y, R.IsCentral y → R.prod y y = y → R.prod y e = y → ocut R y V = 0 → y = 0 := by
  have hB : R.OBimod laws (letterBend laws b V) := obimod_bent hv
  have hn : δ • p ≠ 0 := by
    intro h0
    apply hx
    apply eq_zero_of_letterBend_eq_zero hs hv
    apply eq_zero_of_oadj_ocomp_eq_zero hB.1
    rw [(oadj_ocomp_eq_ocut_gramValue hB).2, hg, h0, ocut_zero_left]
  have hδ : δ ≠ 0 := fun h => hn (by rw [h, zero_smul])
  have hp0 : p ≠ 0 := fun h => hn (by rw [h, smul_zero])
  obtain ⟨e, he, hep⟩ := exists_minimalAvail_under laws hAv hp hp0
  refine ⟨e, he, hep, ?_⟩
  intro y hy hyy hye h0
  have hyp : R.prod y p = y := by rw [← hye, R.prod_assoc laws, hep]
  have hcut := gramValue_ocut hy (star_eq_of_centralIdem laws hy hyy) hyy hB
  rw [hg, R.prod_smul_right, hyp, ← letterBend_ocut hy, h0] at hcut
  have hz : letterBend laws b (0 : R.OMap [b] [b]) = 0 := by
    unfold letterBend
    rw [otensor_zero_left, ocomp_zero_left]
  have hz' : atUnit (R.regAlgebra laws) (0 : R.OMap [] [b, R.dual b]) = 0 := by ext i j; simp [atUnit]
  rw [hz, hz'] at hcut
  have heq : δ • y = 0 := hcut.symm.trans (by ext i; simp [gramValue])
  exact (smul_eq_zero.mp heq).resolve_left hδ

end SymPlGH.Evaluation.Odd.Record.RecordDatum
end

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open Matrix
open scoped ComplexOrder
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Left multiplication by the Gram value at the unit of a bimodule map out of the empty word is positive
semidefinite. -/
theorem psd_unit_gram {w : List (Fin R.letters)} {f : R.OMap [] w} (hf : R.OBimod laws f) :
    ((R.leftMul (R.gramValue (atUnit (R.regAlgebra laws) f))).map L.complexEmbedding).PosSemidef := by
  let B := atUnit (R.regAlgebra laws) f
  have hmap : (R.adj B * B).map L.complexEmbedding =
      (B.map L.complexEmbedding)ᴴ * (B.map L.complexEmbedding) := by
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp [RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding]
  have h : (R.leftMul (R.gramValue B)).map L.complexEmbedding =
      ((R.adj B * B).map L.complexEmbedding).submatrix (fun i => (i, ())) (fun j => (j, ())) := by
    ext i j
    exact congrArg L.complexEmbedding (R.adj_mul_eq_leftMul_gramValue laws hf.2.2 i j).symm
  rw [show atUnit (R.regAlgebra laws) f = B from rfl, h, hmap]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).submatrix _

/-- **The Gram value at the unit is a nonzero multiple of an available projection**: if the Gram
    value `z` at the unit of a bimodule map out of the empty word satisfies `L_z ^ m = a • L_z ^ n`
    with `n < m`, and every nonzero multiple of `z` that is a central idempotent is available, then
    `z = δ • p` for an available `p` and some `δ ≠ 0`. -/
theorem unit_gram_available_of_pow {w : List (Fin R.letters)} {f : R.OMap [] w} (hf : R.OBimod laws f)
    {z : R.Reg → L.K} (hz : R.gramValue (atUnit (R.regAlgebra laws) f) = z)
    {Av : (R.Reg → L.K) → Prop}
    (hact : ∀ d : L.K, d ≠ 0 → R.IsCentral (d • z) → R.prod (d • z) (d • z) = d • z → Av (d • z))
    {n m : ℕ} (hnm : n < m) {a : L.K} (hpow : R.leftMul z ^ m = a • R.leftMul z ^ n) :
    ∃ p, Av p ∧ ∃ δ : L.K, δ ≠ 0 ∧ z = δ • p := by
  have hpsd := psd_unit_gram hf
  have hzc := (oadj_ocomp_eq_ocut_gramValue hf).1
  rw [hz] at hpsd hzc
  obtain ⟨μ, hμ, h0⟩ := exists_mul_self_eq_smul_of_psd_pow (L := L) hpsd hnm hpow
  have hz2 : R.prod z z = μ • z := by
    apply R.leftMul_injective laws
    rw [← leftMul_mul_leftMul laws, leftMul_smul, hμ]
  by_cases h : μ = 0
  · have hz0 : z = 0 := by
      rw [← R.leftMul_mulVec_unit laws z, h0 h, Matrix.zero_mulVec]
    exact ⟨_, hact 1 one_ne_zero (by rw [one_smul]; exact hzc)
      (by rw [one_smul, hz0, R.prod_zero_left']), 1, one_ne_zero, by rw [one_smul, one_smul]⟩
  refine ⟨_, hact μ⁻¹ (inv_ne_zero h) (R.isCentral_smul _ hzc) ?_, μ, h, ?_⟩
  · rw [R.prod_smul_left, R.prod_smul_right, hz2, smul_smul μ⁻¹ μ, inv_mul_cancel₀ h, one_smul]
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

/-- Left multiplication by a nonzero multiple of an available projection acts as a scalar on a
    minimal available projection. -/
theorem scalar_leftMul_of_avail_gram (hl : R.Laws) {Av : (R.Reg → L.K) → Prop}
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hmul : ∀ x y, Av x → Av y → Av (R.prod x y))
    {k : R.Reg → L.K} (hk : R.MinimalAvail Av k) {z : R.Reg → L.K}
    (hz : ∃ p, Av p ∧ ∃ δ : L.K, δ ≠ 0 ∧ z = δ • p) :
    ∃ μ : L.K, R.leftMul k * R.leftMul z = μ • R.leftMul k := by
  obtain ⟨p, hp, δ, -, rfl⟩ := hz
  obtain ⟨hkc, hkk⟩ := hAv _ hk.1
  have hpk : R.prod (R.prod k p) k = R.prod k p := by
    rw [R.prod_assoc hl, ← R.prod_comm_of_central hkc p, ← R.prod_assoc hl, hkk]
  rw [leftMul_smul, Matrix.mul_smul, leftMul_mul_leftMul hl]
  rcases hk.2.2 _ (hmul _ _ hk.1 hp) hpk with h0 | h1
  · refine ⟨0, ?_⟩
    have hzero : R.leftMul 0 = 0 := by rw [← zero_smul L.K (0 : R.Reg → L.K), leftMul_smul, zero_smul]
    rw [h0, hzero, smul_zero, zero_smul]
  · exact ⟨δ, by rw [h1]⟩

end SymPlGH.Evaluation.Odd.Record.RecordDatum
end

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- If the actual elements fill finitely many projective rays and a product of actual elements is
    zero or actual, then for every `z` that is zero or actual, left multiplication by `z` satisfies
    `L_z ^ m = a • L_z ^ n` for some `n < m` and scalar `a`. -/
theorem powers_of_actual_unit (hl : R.Laws) {Act : (R.Reg → ℂ) → Prop}
    (hfin : (projectiveRay ℂ '' {z | Act z}).Finite)
    (hprod : ∀ x y : R.Reg → L.K, Act (fun i => L.complexEmbedding (x i)) →
      Act (fun i => L.complexEmbedding (y i)) →
      R.prod x y = 0 ∨ Act (fun i => L.complexEmbedding (R.prod x y i)))
    {z : R.Reg → L.K} (hz : z = 0 ∨ Act (fun i => L.complexEmbedding (z i))) :
    ∃ n m : ℕ, n < m ∧ ∃ a : L.K, R.leftMul z ^ m = a • R.leftMul z ^ n := by
  classical
  let v := fun n : ℕ => (R.leftMul z ^ (n + 1)) *ᵥ R.unit
  have hm : ∀ n, R.leftMul (v n) = R.leftMul z ^ (n + 1) ∧
      (v n = 0 ∨ Act (fun i => L.complexEmbedding (v n i))) := by
    intro n
    induction n with
    | zero =>
      have h : v 0 = z := by unfold v; rw [pow_one, R.leftMul_mulVec_unit hl]
      rw [h, pow_one]
      exact ⟨rfl, hz⟩
    | succ n ih =>
      have h : v (n + 1) = R.prod (v n) z := by
        change (R.leftMul z ^ (n + 1 + 1)) *ᵥ R.unit = _
        rw [pow_succ, ← ih.1, R.leftMul_mul_leftMul hl, R.leftMul_mulVec_unit hl]
      rw [h]
      refine ⟨by rw [← R.leftMul_mul_leftMul hl, ih.1, pow_succ _ (n+1)], ?_⟩
      rcases ih.2 with h0 | h1
      · exact Or.inl (by rw [h0, R.prod_zero_left'])
      rcases hz with h0 | h2
      · exact Or.inl (by rw [h0, R.prod_zero_right'])
      exact hprod _ _ h1 h2
  let u := fun n : ℕ => fun i => L.complexEmbedding (v n i)
  have hmem : ∀ n, projectiveRay ℂ (u n) ∈ insert (projectiveRay ℂ (0 : R.Reg → ℂ))
      (projectiveRay ℂ '' {x | Act x}) := by
    intro n
    rcases (hm n).2 with h | h
    · have h0 : u n = 0 := by funext i; simp [u, h]
      exact Set.mem_insert_iff.mpr (Or.inl (by rw [h0]))
    exact Set.mem_insert_iff.mpr (Or.inr ⟨_, h, rfl⟩)
  obtain ⟨n, m, hnm, he⟩ := (hfin.insert _).exists_lt_map_eq_of_forall_mem hmem
  obtain ⟨a, ha⟩ := (projectiveRay_eq_iff ℂ _ _).mp he
  have hi : ∀ i, L.complexEmbedding (v m i) = (a : ℂ) * L.complexEmbedding (v n i) :=
    fun i => by simpa [u, Units.smul_def] using (congrFun ha i).symm
  obtain ⟨t, ht⟩ : ∃ t : L.K, v m = t • v n := by
    by_cases h : v n = 0
    · refine ⟨0, ?_⟩
      funext i
      apply L.complexEmbedding.injective
      simp [hi, h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have hne : L.complexEmbedding (v n j) ≠ 0 := by rw [map_ne_zero]; exact hj
    refine ⟨v m j / v n j, ?_⟩
    funext i
    apply L.complexEmbedding.injective
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, hi, mul_div_cancel_right₀ _ hne]
  exact ⟨n+1, m+1, by omega, t, by rw [← (hm m).1, ← (hm n).1, ht, leftMul_smul]⟩


variable {Av : (R.Reg → L.K) → Prop}

/-- A minimal available projection under a sum of available projections lies under one of the summands. -/
theorem minimalAvail_under_sum (hl : R.Laws)
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hmul : ∀ x y, Av x → Av y → Av (R.prod x y))
    {e : R.Reg → L.K} (he : R.MinimalAvail Av e) {ι : Type}
    (S : Finset ι) (z : ι → R.Reg → L.K) (hz : ∀ i ∈ S, Av (z i))
    (hsum : R.prod e (∑ i ∈ S, z i) = e) : ∃ i ∈ S, R.prod e (z i) = e := by
  classical
  obtain ⟨hc, hi⟩ := hAv e he.1
  by_contra hn
  push Not at hn
  have h : ∀ i ∈ S, R.prod e (z i) = 0 := by
    intro i hsi
    have hle : R.prod (R.prod e (z i)) e = R.prod e (z i) := by
      rw [R.prod_assoc hl, ← R.prod_comm_of_central hc (z i), ← R.prod_assoc hl, hi]
    exact (he.2.2 _ (hmul _ _ he.1 (hz i hsi)) hle).resolve_right (hn i hsi)
  rw [R.prod_sum_right, Finset.sum_eq_zero h] at hsum
  exact he.2.1 hsum.symm

end SymPlGH.Evaluation.Odd.Record.RecordDatum
