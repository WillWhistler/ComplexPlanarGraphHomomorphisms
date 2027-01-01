module

public import SymPlGH.Hardness.Sorted.PumpCubeBlocks
public import SymPlGH.Hardness.Sorted.PumpClasses

/-!
# The fixed pump is a weighted cube

Section 28, the cube form of the fixed pump, with Lemma 19.1: a pump
`R` with constant positive diagonal `δ` and constant row sums that is
diagonal in every ratio basis of a complex Hadamard matrix `K`, and whose
support blocks are in the nonnegative class (the classification of Lemma 21.5
for its nonhard edge), is `δ (I_k ⊗ D ⊗ J_a)` with `D = ⊗ W(ρ_t)`,
`0 < ρ_t < 1` and `e ≥ 1`.

The equal-parameters argument of the text compares spectra; here the
diagonal of each power `R^n`, constant by ratio-diagonality, is computed
blockwise: on a block `δ J_m ⊗ ⊗ W(σ_s)` it is
`(s^n / (m 2^e)) ∏_s (1 + τ_s^n)` with `τ_s = (1 - σ_s)/(1 + σ_s)` and `s`
the common row sum. Expanding the product into subset products and
comparing power sums (`count_eq_of_powerSums`) gives equal block sizes and
equal multisets of subset products, hence equal parameters
(`eq_of_subsetProducts_eq`). A cube with `e = 0` satisfies `R R = δ a R`,
which is no pump.

* `exists_cube_of_nonnegativeClass`: the weighted cube.
* `exists_ratioCube_of_nonnegativeClass`: with the factorization of
  Section 28 (`exists_ratioCube`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset PlanarHom.Boolean
open scoped BigOperators

/-- The number of coordinates with value `v` is the multiplicity of `v`. -/
theorem card_fibre_eq_count {e : ℕ} (σ : Fin e → ℝ) (v : ℝ) :
    Fintype.card {s // σ s = v} = (Finset.univ.val.map σ).count v := by
  classical
  rw [Multiset.count_map, Fintype.card_subtype]
  simp only [eq_comm]
  rfl

/-- The frame table is invariant under a common permutation of coordinates and parameters. -/
theorem frameTable_comp {e e' : ℕ} (π : Fin e ≃ Fin e') (σ : Fin e' → ℝ) (x y : Fin e' → Bool) :
    frameTable σ x y = frameTable (σ ∘ π) (x ∘ π) (y ∘ π) := by
  unfold frameTable
  exact (π.prod_comp (fun s => if x s = y s then (1 : ℝ) else σ s)).symm

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

set_option maxHeartbeats 1000000 in
/-- **The weighted cube**: the fixed pump is a weighted cube. -/
theorem exists_cube_of_nonnegativeClass [Nonempty ι] (hK : K.IsHadamard) (R : Matrix ι ι ℝ)
    (pump : SymPlGH.FiniteType.IsPump R) {δ s : ℝ} (hδ : 0 < δ) (diag : ∀ i, R i i = δ)
    (rows : ∀ i, ∑ j, R i j = s) (fixed : RatioDiagonal (R.map ((↑) : ℝ → ℂ)) K)
    (cls : PlanarHom.Structures.NonnegativeClass R) :
    ∃ (k e a : ℕ) (lab : ι ≃ Lab k e × Fin a) (ρ : Fin e → ℝ), 1 ≤ e ∧
      (∀ t, 0 < ρ t ∧ ρ t < 1) ∧ R.map ((↑) : ℝ → ℂ) = (δ : ℂ) • cubeR lab ρ := by
  classical
  obtain ⟨psd, -⟩ := pump.2
  obtain ⟨t, block, onto, cross, blocks⟩ :=
    (SymPlGH.TwoSorted.nonnegativeClass_uniformPositiveTensor_of_constantDiagonal R δ hδ diag
      cls).bounded_of_posSemidef R δ hδ diag psd
  choose k d hk ρ bounded eqv read using blocks
  have strict := fun r => exists_strictBlock (blockOf block R r) δ (hk r) (ρ r) (bounded r)
    (eqv r) (fun i j => read r i j)
  choose m e σ E mpos σrange Eread using strict
  -- the diagonal of every power is constant
  have diagConst (n : ℕ) (i i' : ι) : (R ^ n) i i = (R ^ n) i' i' := by
    have h := diag_pow_eq_of_ratioDiagonal hK fixed n i i'
    have hmap : (R.map ((↑) : ℝ → ℂ)) ^ n = (R ^ n).map ((↑) : ℝ → ℂ) :=
      (map_pow (Complex.ofRealHom.mapMatrix) R n).symm
    rw [hmap] at h
    simp only [Matrix.map_apply] at h
    exact_mod_cast h
  -- row sums and diagonals of powers on each block
  have rowBlock (r : Fin t) (i : {v // block v = r}) :
      s = δ * m r * ∏ u, (1 + σ r u) := by
    rw [← rows i.1, ← rowSum_of_frame (blockOf block R r) δ (σ r) (E r) (Eread r) i,
      ← Fintype.sum_subtype_add_sum_subtype (fun l => block l = r)]
    have outside : ∑ l : {l // ¬ block l = r}, R i.1 l.1 = 0 :=
      Finset.sum_eq_zero fun l _ => cross i.1 l.1 (by rw [i.2]; exact Ne.symm l.2)
    rw [outside, add_zero]
    rfl
  have powBlock (r : Fin t) (i : {v // block v = r}) (n : ℕ) :
      (R ^ (n + 1)) i.1 i.1 = δ ^ (n + 1) * m r ^ n *
        ∏ u, ((1 + σ r u) ^ (n + 1) + (1 - σ r u) ^ (n + 1)) / 2 := by
    rw [pow_apply_of_block block R cross r (n + 1) i i,
      pow_apply_of_frame (blockOf block R r) δ (σ r) (E r) (Eread r) n i i, framePow_diag]
  let τ (r : Fin t) (u : Fin (e r)) : ℝ := (1 - σ r u) / (1 + σ r u)
  have τrange (r : Fin t) (u : Fin (e r)) : 0 < τ r u ∧ τ r u < 1 := by
    obtain ⟨h0, h1⟩ := σrange r u
    constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  let N (r : Fin t) : ℝ := m r * 2 ^ e r
  have Npos (r : Fin t) : 0 < N r := mul_pos (by exact_mod_cast mpos r) (by positivity)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let c (n : ℕ) : ℝ := (R ^ n) i₀ i₀
  have spos : 0 < s := by
    rw [rowBlock (block i₀) ⟨i₀, rfl⟩]
    exact mul_pos (mul_pos hδ (by exact_mod_cast mpos _))
      (Finset.prod_pos fun u _ => by linarith [(σrange (block i₀) u).1])
  -- the key identity `c(n) N_r = s^n ∏ (1 + τ^n)`
  let P (r : Fin t) (n : ℕ) : ℝ := ∏ u, (1 + τ r u ^ n)
  have key (r : Fin t) (n : ℕ) : c (n + 1) * N r = s ^ (n + 1) * P r (n + 1) := by
    obtain ⟨v, hv⟩ := onto r
    have hc : c (n + 1) = (R ^ (n + 1)) v v := diagConst _ _ _
    have half : (∏ u, ((1 + σ r u) ^ (n + 1) + (1 - σ r u) ^ (n + 1)) / 2) =
        (∏ u, ((1 + σ r u) ^ (n + 1) + (1 - σ r u) ^ (n + 1))) / 2 ^ e r := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have prodRatio : (∏ u, (1 + σ r u)) ^ (n + 1) * P r (n + 1) =
        ∏ u, ((1 + σ r u) ^ (n + 1) + (1 - σ r u) ^ (n + 1)) := by
      simp only [P]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      have : (1 + σ r u) ≠ 0 := by linarith [(σrange r u).1]
      simp only [τ, div_pow]
      field_simp
    rw [hc, powBlock r ⟨v, hv⟩ n, rowBlock r ⟨v, hv⟩, half, ← prodRatio]
    simp only [N]
    field_simp
    ring
  -- comparison of two blocks
  let X (r : Fin t) : Multiset ℝ := Finset.univ.val.map (τ r)
  have Xrange (r : Fin t) : ∀ x ∈ X r, 0 < x ∧ x < 1 := by
    intro x hx
    obtain ⟨u, -, rfl⟩ := Multiset.mem_map.mp hx
    exact τrange r u
  have power (r : Fin t) (n : ℕ) :
      ((subsetProducts (X r)).map fun p : ℝ => (p : ℂ) ^ n).sum = ((P r n : ℝ) : ℂ) := by
    rw [sum_subsetProducts_pow, Complex.ofReal_prod]
    push_cast
    simp only [X, Multiset.map_map]
    rfl
  have compare (r r' : Fin t) : N r = N r' ∧ subsetProducts (X r) = subsetProducts (X r') := by
    have eqn : ∀ j : ℕ, 0 < j →
        ((N r)⁻¹ : ℂ) * ((subsetProducts (X r)).map fun p : ℝ => (p : ℂ) ^ j).sum =
          ((N r')⁻¹ : ℂ) * ((subsetProducts (X r')).map fun p : ℝ => (p : ℂ) ^ j).sum := by
      intro j hj
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      rw [power, power]
      have h1 := key r n
      have h2 := key r' n
      have : P r (n + 1) / N r = P r' (n + 1) / N r' := by
        rw [div_eq_div_iff (Npos r).ne' (Npos r').ne']
        have hs : s ^ (n + 1) ≠ 0 := pow_ne_zero _ spos.ne'
        apply mul_left_cancel₀ hs
        calc s ^ (n + 1) * (P r (n + 1) * N r') = (s ^ (n + 1) * P r (n + 1)) * N r' := by ring
          _ = (c (n + 1) * N r) * N r' := by rw [h1]
          _ = (c (n + 1) * N r') * N r := by ring
          _ = (s ^ (n + 1) * P r' (n + 1)) * N r := by rw [h2]
          _ = s ^ (n + 1) * (P r' (n + 1) * N r) := by ring
      have := congrArg (fun x : ℝ => (x : ℂ)) this
      push_cast at this
      rw [inv_mul_eq_div, inv_mul_eq_div]
      exact this
    have counts := count_eq_of_powerSums _ _
      (fun p hp => ((count_one_subsetProducts _ (Xrange r)).2 p hp).1)
      (fun p hp => ((count_one_subsetProducts _ (Xrange r')).2 p hp).1) _ _ eqn
    have at1 := counts 1
    rw [(count_one_subsetProducts _ (Xrange r)).1, (count_one_subsetProducts _ (Xrange r')).1]
      at at1
    simp only [Nat.cast_one, mul_one] at at1
    have NN : N r = N r' := by
      have := congrArg (fun x : ℂ => x⁻¹) at1
      simp only [inv_inv] at this
      exact_mod_cast this
    refine ⟨NN, Multiset.ext.mpr fun x => ?_⟩
    have := counts x
    rw [at1] at this
    exact_mod_cast mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast (Npos r').ne')) this
  have Xeq (r r' : Fin t) : X r = X r' :=
    eq_of_subsetProducts_eq _ _ _ rfl (Xrange r) (Xrange r') (compare r r').2
  let g (x : ℝ) : ℝ := (1 - x) / (1 + x)
  have gτ (r : Fin t) (u : Fin (e r)) : g (τ r u) = σ r u := by
    have : (1 + σ r u) ≠ 0 := by linarith [(σrange r u).1]
    simp only [g, τ]
    field_simp
    ring
  have Yeq (r r' : Fin t) : Finset.univ.val.map (σ r) = Finset.univ.val.map (σ r') := by
    have h := congrArg (Multiset.map g) (Xeq r r')
    simp only [X, Multiset.map_map, Function.comp_def, gτ] at h
    exact h
  have eeq (r r' : Fin t) : e r = e r' := by
    have := congrArg Multiset.card (Yeq r r')
    simpa using this
  have meq (r r' : Fin t) : m r = m r' := by
    have h := (compare r r').1
    simp only [N, eeq r r'] at h
    exact_mod_cast mul_right_cancel₀ (by positivity) h
  -- the common parameters
  let r₀ := block i₀
  let π (r : Fin t) : Fin (e r₀) ≃ Fin (e r) :=
    Equiv.ofFiberEquiv (f := σ r₀) (g := σ r) fun v =>
      Fintype.equivOfCardEq (by rw [card_fibre_eq_count, card_fibre_eq_count, Yeq r₀ r])
  have πread (r : Fin t) (u : Fin (e r₀)) : σ r (π r u) = σ r₀ u := Equiv.ofFiberEquiv_map _ u
  let G (r : Fin t) : {v // block v = r} ≃ Fin (m r₀) × (Fin (e r₀) → Bool) :=
    (E r).trans (Equiv.prodCongr (finCongr (meq r r₀))
      (Equiv.arrowCongr (π r).symm (Equiv.refl Bool)))
  have Gread (r : Fin t) (i j : {v // block v = r}) :
      R i.1 j.1 = δ * frameTable (σ r₀) (G r i).2 (G r j).2 := by
    rw [show R i.1 j.1 = blockOf block R r i j from rfl, Eread r i j,
      frameTable_comp (π r) (σ r) (E r i).2 (E r j).2]
    congr 2
    funext u
    exact πread r u
  let lab : ι ≃ Lab t (e r₀) × Fin (m r₀) :=
    ((Equiv.sigmaFiberEquiv block).symm.trans (Equiv.sigmaCongrRight G)).trans
      ((Equiv.sigmaEquivProd _ _).trans
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  have labApply (i : ι) : (lab i).1 = (block i, (G (block i) ⟨i, rfl⟩).2) := rfl
  refine ⟨t, e r₀, m r₀, lab, σ r₀, ?_, σrange r₀, ?_⟩
  · -- `e ≥ 1`: otherwise `R R = δ a R`
    by_contra small
    have zero : e r₀ = 0 := by omega
    have ones (i j : ι) : R i j = if block i = block j then δ else 0 := by
      by_cases h : block i = block j
      · simp only [h, ite_true]
        have := Gread (block j) ⟨i, h⟩ ⟨j, rfl⟩
        simp only at this
        rw [this]
        have : IsEmpty (Fin (e r₀)) := by rw [zero]; infer_instance
        simp [frameTable]
      · simp only [h, ite_false]
        exact cross i j h
    have card (r : Fin t) : Fintype.card {v // block v = r} = m r₀ := by
      rw [Fintype.card_congr (G r)]
      have : IsEmpty (Fin (e r₀)) := by rw [zero]; infer_instance
      simp
    apply not_isPump_of_mul_self R (δ * m r₀) _ pump
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      ← Fintype.sum_subtype_add_sum_subtype (fun l => block l = block i)]
    have outside : ∑ l : {l // ¬ block l = block i}, R i l.1 * R l.1 j = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [cross i l.1 (Ne.symm l.2), zero_mul]
    rw [outside, add_zero]
    have inside : ∑ l : {l // block l = block i}, R i l.1 * R l.1 j =
        ∑ _l : {l // block l = block i}, δ * R i j := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ones i l.1, ones l.1 j, ones i j]
      simp only [l.2, ite_true]
    rw [inside, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, cubeR, Matrix.of_apply, cubeT,
      labApply]
    by_cases h : block i = block j
    · have hG : ∀ (r : Fin t) (hr : block i = r),
          (G (block i) ⟨i, rfl⟩).2 = (G r ⟨i, hr⟩).2 := by
        rintro r rfl
        rfl
      have := Gread (block j) ⟨i, h⟩ ⟨j, rfl⟩
      simp only at this
      rw [this, hG (block j) h]
      simp only [h, ite_true]
      push_cast
      ring
    · simp only [h, ite_false, cross i j h]
      simp

/-- The cube form of the fixed pump with the factorization of Lemma 28.8. -/
theorem exists_ratioCube_of_nonnegativeClass [Nonempty ι] (hK : K.IsHadamard)
    (R : Matrix ι ι ℝ) (pump : SymPlGH.FiniteType.IsPump R) {δ s : ℝ} (hδ : 0 < δ)
    (diag : ∀ i, R i i = δ) (rows : ∀ i, ∑ j, R i j = s)
    (fixed : RatioDiagonal (R.map ((↑) : ℝ → ℂ)) K)
    (cls : PlanarHom.Structures.NonnegativeClass R) :
    ∃ (k e a : ℕ) (lab : ι ≃ Lab k e × Fin a) (ρ : Fin e → ℝ), 1 ≤ e ∧
      (∀ t, 0 < ρ t ∧ ρ t < 1) ∧ R.map ((↑) : ℝ → ℂ) = (δ : ℂ) • cubeR lab ρ ∧
      Nonempty (RatioCube lab ρ K) := by
  obtain ⟨k, e, a, lab, ρ, he, hρ, hR⟩ :=
    exists_cube_of_nonnegativeClass hK R pump hδ diag rows fixed cls
  refine ⟨k, e, a, lab, ρ, he, hρ, hR, exists_ratioCube hK hρ ?_⟩
  intro c d
  obtain ⟨μ, hμ⟩ := fixed c d
  refine ⟨μ / δ, ?_⟩
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  rw [hR, Matrix.smul_mulVec] at hμ
  ext r
  have := congrFun hμ r
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  field_simp
  rw [← this]
  ring

end SymPlGH.Hardness.Sorted.Channel
