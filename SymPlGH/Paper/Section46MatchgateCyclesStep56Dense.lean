module

public import SymPlGH.Paper.Section46MatchgateCyclesStep56Witness
public import SymPlGH.Paper.Section46MatchgateCyclesStep56Limits
public import SymPlGH.Paper.Section46MatchgateCyclesStep2Products
public import SymPlGH.Paper.Standalone.MatchgateBoolean

/-!
# Lemma 46.7: density of the generic members, and the lemma

Every `A ∈ 𝒢` is `A_Γ` for a function `Γ` of `2l` bits satisfying (27.mgi). If `Γ(U) ≠ 0`, the
chart (46.chart) writes `Γ = Γ(U) · Pf_M(· ∆ U)` with `M` skew. Along the line
`z ↦ Γ(U) · Pf_{M + z(M* - M)}(· ∆ U)` the genericity polynomial `Δ` of
`Section46MatchgateCyclesStep56Poly` is a polynomial in `z`, nonzero at `z = 1` when `M*` is the
chart parameter of a generic member nonzero at `U`; so `A_Γ` is a limit of generic members, which
have the product form by Steps 3 and 4, and the product form passes to the limit.

* `exists_generic_chart`: for every `U` there is a skew `M*` with `A_{Pf_{M*}(· ∆ U)}` generic. It
  comes from a line between the chart parameter of one of the two witnesses and a skew matrix `J`
  all of whose principal Pfaffians of even order are `1` (the chart of `[|S| even]`).
* `productFormSpectrum_of_mem_matchgateClass`: every member of `𝒢` has the product form.
* `lemma_46_7`: Lemma 46.7, for a finite product of factors `A_Γ`, `Rev A_Γ Rev` and transposes.
-/

@[expose] public section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset Polynomial Filter Topology SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian
open scoped symmDiff

variable {l : ℕ}

/-! ## Sets of even size -/

theorem even_card_symmDiff_iff {n : ℕ} (U V : Finset (Fin n)) :
    Even (U ∆ V).card ↔ (Even U.card ↔ Even V.card) := by
  have h1 : U ∆ V = (U \ V) ∪ (V \ U) := rfl
  have hd : Disjoint (U \ V) (V \ U) := disjoint_sdiff_sdiff
  have hA := card_sdiff_add_card_inter U V
  have hB := card_sdiff_add_card_inter V U
  rw [inter_comm V U] at hB
  rw [h1, card_union_of_disjoint hd]
  constructor
  · intro h
    constructor
    · intro hU
      have : Even ((U \ V).card + (V \ U).card + 2 * (U ∩ V).card) := h.add (even_two_mul _)
      have e : (U \ V).card + (V \ U).card + 2 * (U ∩ V).card = U.card + V.card := by omega
      rw [e] at this
      exact (Nat.even_add.1 this).1 hU
    · intro hV
      have : Even ((U \ V).card + (V \ U).card + 2 * (U ∩ V).card) := h.add (even_two_mul _)
      have e : (U \ V).card + (V \ U).card + 2 * (U ∩ V).card = U.card + V.card := by omega
      rw [e] at this
      exact (Nat.even_add.1 this).2 hV
  · intro h
    have hs : Even (U.card + V.card) := Nat.even_add.2 h
    have e : U.card + V.card = (U \ V).card + (V \ U).card + 2 * (U ∩ V).card := by omega
    rw [e] at hs
    exact (Nat.even_add.1 hs).2 (even_two_mul _)

/-! ## A skew matrix with all even principal Pfaffians equal to one -/

theorem exists_pfaffianSet_eq_one (n : ℕ) :
    ∃ J : Matrix (Fin n) (Fin n) ℂ, (∀ i j, J j i = -J i j) ∧
      ∀ S : Finset (Fin n), Even S.card → pfaffianSet J S = 1 := by
  let H : Finset (Fin n) → ℂ := fun S => if Even S.card then 1 else 0
  have hH : CaiFuMatchgateIdentities H :=
    SymPlGH.Paper.Standalone.caiFuMatchgateIdentities_evenParity 1
  obtain ⟨J, hJ, hval⟩ := caiFuMatchgateIdentities_exists_pivotPfaffian H hH ∅ (by simp [H])
  refine ⟨J, hJ, fun S hS => ?_⟩
  have h := hval S
  simp only [H, hS, ite_true, card_empty, Even.zero, one_mul] at h
  rw [show S ∆ ∅ = S by simp] at h
  exact h.symm

/-! ## Lines in a chart -/

/-- The function `c · Pf_{M + z N}(· ∆ U)`. -/
noncomputable def chartLine (M N : Matrix (Fin (2 * l)) (Fin (2 * l)) ℂ) (c : ℂ)
    (U : Finset (Fin (2 * l))) (z : ℂ) : Finset (Fin (2 * l)) → ℂ :=
  fun S => c * pfaffianSet (M + z • N) (S ∆ U)

theorem chartLine_mgi {M N : Matrix (Fin (2 * l)) (Fin (2 * l)) ℂ} (hM : ∀ i j, M j i = -M i j)
    (hN : ∀ i j, N j i = -N i j) (c : ℂ) (U : Finset (Fin (2 * l))) (z : ℂ) :
    CaiFuMatchgateIdentities (chartLine M N c U z) := by
  have hskew : ∀ i j, (M + z • N) j i = -(M + z • N) i j := by
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hM i j, hN i j]
    ring
  exact ((caiFuMatchgateIdentities_pfaffianSet (M + z • N) hskew).translate U).scale c

theorem isPolyMat_chartLine (M N : Matrix (Fin (2 * l)) (Fin (2 * l)) ℂ) (c : ℂ)
    (U : Finset (Fin (2 * l))) : IsPolyMat fun z => gammaMatrix l (chartLine M N c U z) := by
  intro α β
  simp only [gammaMatrix_apply, chartLine]
  refine (IsPolyFun.const c).fun_mul (isPolyFun_pfaffianSet (fun z => M + z • N) ?_ _)
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (IsPolyFun.const _).fun_add (IsPolyFun.fun_id.fun_mul (IsPolyFun.const _))

theorem chartLine_zero (M N : Matrix (Fin (2 * l)) (Fin (2 * l)) ℂ) (c : ℂ)
    (U : Finset (Fin (2 * l))) : chartLine M N c U 0 = fun S => c * pfaffianSet M (S ∆ U) := by
  funext S
  simp [chartLine]

theorem chartLine_one (M M' : Matrix (Fin (2 * l)) (Fin (2 * l)) ℂ) (c : ℂ)
    (U : Finset (Fin (2 * l))) :
    chartLine M (M' - M) c U 1 = fun S => c * pfaffianSet M' (S ∆ U) := by
  funext S
  simp [chartLine]

/-- The genericity polynomial along a chart line. -/
theorem exists_poly_chartLine (M N : Matrix (Fin (2 * l)) (Fin (2 * l)) ℂ) (c : ℂ)
    (U : Finset (Fin (2 * l))) :
    ∃ p : ℂ[X], ∀ z, genericPoly l (gammaMatrix l (chartLine M N c U z)) = p.eval z :=
  isPolyFun_genericPoly (isPolyMat_chartLine M N c U)

/-! ## A generic member in every chart -/

theorem joinSet_empty_empty : joinSet l ∅ ∅ = ∅ := by
  simp [joinSet]

theorem exists_generic_witness (hl : 0 < l) (U : Finset (Fin (2 * l))) :
    ∃ Γ : Finset (Fin (2 * l)) → ℂ, CaiFuMatchgateIdentities Γ ∧
      IsGenericMG l (gammaMatrix l Γ) ∧ ∃ U₀, Γ U₀ ≠ 0 ∧ Even (U ∆ U₀).card := by
  by_cases hU : Even U.card
  · obtain ⟨Γ, hΓ, hW⟩ :=
      exists_of_mem_matchgateClass (diagT_mem_matchgateClass _ tEven_ne_zero (l := l))
    refine ⟨Γ, hΓ, hW ▸ evenWitness_generic, joinSet l ∅ ∅, ?_, ?_⟩
    · have h := congrFun (congrFun hW ∅) ∅
      rw [gammaMatrix_apply] at h
      rw [h]
      simp [diagT]
    · rw [joinSet_empty_empty, show U ∆ ∅ = U by simp]
      exact hU
  · obtain ⟨Γ, hΓ, hW⟩ := exists_of_mem_matchgateClass (oddWitness_mem hl)
    refine ⟨Γ, hΓ, hW ▸ oddWitness_generic hl, joinSet l {modeZero hl} ∅, ?_, ?_⟩
    · have h := congrFun (congrFun hW {modeZero hl}) ∅
      rw [gammaMatrix_apply] at h
      rw [h, oddWitness, diagT, Matrix.mul_diagonal, majorana_zero]
      simp [annihilation_apply, creation_apply, jwSign]
    · rw [even_card_symmDiff_iff, card_joinSet]
      simp only [card_singleton, card_empty, add_zero]
      simp only [hU, false_iff]
      exact Nat.not_even_one

/-- For every set `U` of `2l` bits there is a skew `M*` with `A_{Pf_{M*}(· ∆ U)}` generic. -/
theorem exists_generic_chart (hl : 0 < l) (U : Finset (Fin (2 * l))) :
    ∃ M' : Matrix (Fin (2 * l)) (Fin (2 * l)) ℂ, (∀ i j, M' j i = -M' i j) ∧
      IsGenericMG l (gammaMatrix l fun S => pfaffianSet M' (S ∆ U)) := by
  obtain ⟨ΓW, hΓW, hgen, U₀, hU₀, heven⟩ := exists_generic_witness hl U
  obtain ⟨MW, hMW, hchart⟩ := caiFuMatchgateIdentities_exists_pivotPfaffian ΓW hΓW U₀ hU₀
  obtain ⟨J, hJ, hJ1⟩ := exists_pfaffianSet_eq_one (2 * l)
  have hN : ∀ i j, (J - MW) j i = -(J - MW) i j := by
    intro i j; simp only [Matrix.sub_apply, hJ i j, hMW i j]; ring
  obtain ⟨pg, hpg⟩ := exists_poly_chartLine MW (J - MW) (ΓW U₀) U₀
  obtain ⟨ph, hph⟩ := isPolyFun_pfaffianSet (fun z => MW + z • (J - MW)) (by
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (IsPolyFun.const _).fun_add (IsPolyFun.fun_id.fun_mul (IsPolyFun.const _))) (U ∆ U₀)
  have h0 : chartLine MW (J - MW) (ΓW U₀) U₀ 0 = ΓW := by
    rw [chartLine_zero]; funext S; exact (hchart S).symm
  have hpg0 : pg.eval 0 ≠ 0 := by
    rw [← hpg, h0, genericPoly_ne_zero_iff
      ((matchgateIdentities_iff_mem_matchgateClass ΓW).1 hΓW)]
    exact hgen
  have hph1 : ph.eval 1 ≠ 0 := by
    rw [← hph]
    simp only [one_smul, add_sub_cancel]
    rw [hJ1 _ heven]
    exact one_ne_zero
  have hpg' : pg ≠ 0 := fun h => hpg0 (by rw [h, eval_zero])
  have hph' : ph ≠ 0 := fun h => hph1 (by rw [h, eval_zero])
  obtain ⟨z, hz1, hz2⟩ :=
    ((eventually_eval_ne_zero_cofinite hpg').and (eventually_eval_ne_zero_cofinite hph')).exists
  set Γ' := chartLine MW (J - MW) (ΓW U₀) U₀ z
  have hΓ' : CaiFuMatchgateIdentities Γ' := chartLine_mgi hMW hN _ _ _
  have hmem := (matchgateIdentities_iff_mem_matchgateClass Γ').1 hΓ'
  have hgen' : IsGenericMG l (gammaMatrix l Γ') := by
    rw [← genericPoly_ne_zero_iff hmem, hpg]; exact hz1
  have hΓ'U : Γ' U ≠ 0 := by
    change ΓW U₀ * pfaffianSet (MW + z • (J - MW)) (U ∆ U₀) ≠ 0
    rw [← hph] at hz2
    exact mul_ne_zero hU₀ hz2
  obtain ⟨M', hM', hchart'⟩ := caiFuMatchgateIdentities_exists_pivotPfaffian Γ' hΓ' U hΓ'U
  refine ⟨M', hM', ?_⟩
  have heq : (gammaMatrix l fun S => pfaffianSet M' (S ∆ U)) = (Γ' U)⁻¹ • gammaMatrix l Γ' := by
    ext α β
    simp only [gammaMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hchart' (joinSet l α β), ← mul_assoc, inv_mul_cancel₀ hΓ'U, one_mul]
  rw [heq]
  exact hgen'.smul (inv_ne_zero hΓ'U)

/-! ## Every member of `𝒢` has the product form -/

theorem isClosed_productFormSpectrum {ι : Type} [Fintype ι] [DecidableEq ι] (l : ℕ) :
    IsClosed {B : Matrix ι ι ℂ | ProductFormSpectrum l B} :=
  letI : SequentialSpace (Matrix ι ι ℂ) := inferInstanceAs (SequentialSpace (ι → ι → ℂ))
  IsSeqClosed.isClosed fun _ _ hs ht => productFormSpectrum_of_tendsto ht hs

/-- **Lemma 46.7** for a member of `𝒢`: the nonzero eigenvalues of `A`, with algebraic
multiplicities, are `c ∏_{i ∈ S} t_i`, `S ⊆ {1, …, m}`, for some `m ≤ l` and nonzero `c, t_i`, or
there are none. -/
theorem productFormSpectrum_of_mem_matchgateClass (hl : 1 ≤ l)
    {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ} (hA : A ∈ matchgateClass l) :
    ProductFormSpectrum l A := by
  obtain ⟨Γ, hΓ, rfl⟩ := exists_of_mem_matchgateClass hA
  by_cases h0 : ∀ U, Γ U = 0
  · have : gammaMatrix l Γ = 0 := by
      ext α β; simp [gammaMatrix_apply, h0]
    rw [this]
    exact Or.inl ⟨_, charpoly_zero⟩
  push Not at h0
  obtain ⟨U, hU⟩ := h0
  obtain ⟨M, hM, hchart⟩ := caiFuMatchgateIdentities_exists_pivotPfaffian Γ hΓ U hU
  obtain ⟨M', hM', hgen⟩ := exists_generic_chart hl U
  have hN : ∀ i j, (M' - M) j i = -(M' - M) i j := by
    intro i j; simp only [Matrix.sub_apply, hM i j, hM' i j]; ring
  obtain ⟨p, hp⟩ := exists_poly_chartLine M (M' - M) (Γ U) U
  set A : ℂ → Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
    fun z => gammaMatrix l (chartLine M (M' - M) (Γ U) U z) with hAdef
  have hmem : ∀ z, A z ∈ matchgateClass l := fun z =>
    (matchgateIdentities_iff_mem_matchgateClass _).1 (chartLine_mgi hM hN _ _ _)
  have hA0 : A 0 = gammaMatrix l Γ := by
    simp only [hAdef, chartLine_zero]
    congr 1
    funext S
    exact (hchart S).symm
  have hp1 : p.eval 1 ≠ 0 := by
    rw [← hp, genericPoly_ne_zero_iff (hmem 1)]
    have heq : A 1 = Γ U • gammaMatrix l fun S => pfaffianSet M' (S ∆ U) := by
      simp only [hAdef, chartLine_one]
      ext α β
      simp [gammaMatrix_apply]
    rw [heq]
    exact hgen.smul hU
  have hp' : p ≠ 0 := fun h => hp1 (by rw [h, eval_zero])
  have hgeneric : ∀ z, p.eval z ≠ 0 → ProductFormSpectrum l (A z) := by
    intro z hz
    rw [← hp] at hz
    obtain ⟨hU', Q, hQ, hAQ, hsep⟩ := (genericPoly_ne_zero_iff (hmem z)).1 hz
    exact step4_productForm_of_separable hU' hQ hAQ hsep
  have hcont : Continuous A := (isPolyMat_chartLine M (M' - M) (Γ U) U).continuous
  have hev := (eventually_eval_ne_zero_cofinite hp').filter_mono (nhdsNE_le_cofinite (0 : ℂ))
  rw [← hA0]
  exact (isClosed_productFormSpectrum l).mem_of_tendsto
    ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds) (hev.mono hgeneric)

/-- **Lemma 46.7.** Let `l ≥ 1` and let `B` be a product of finitely many matrices of order `2^l`,
each of which is `A_Γ`, `Rev A_Γ Rev`, or the transpose of one of these, for a function `Γ` of `2l`
bits that satisfies the matchgate identities (27.mgi). Then either `B` has no nonzero eigenvalue,
or there are `0 ≤ s ≤ l` and nonzero `c, t_1, …, t_s` such that the nonzero eigenvalues of `B`, with
their algebraic multiplicities, are the `2^s` numbers `c ∏_{r ∈ S} t_r`, `S ⊆ {1, …, s}`. -/
theorem lemma_46_7 (hl : 1 ≤ l) (L : List (Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ))
    (hL : ∀ M ∈ L, IsMatchgateFactor l M) : ProductFormSpectrum l L.prod :=
  productFormSpectrum_of_mem_matchgateClass hl (list_prod_mem_matchgateClass L hL)

/-- Lemma 46.7 for the two matrices of the cycles, `A_V A_E` and `A_V Rev A_E Rev`. -/
theorem lemma_46_7_cycles (hl : 1 ≤ l) {E V : Finset (Fin (2 * l)) → ℂ}
    (hE : CaiFuMatchgateIdentities E) (hV : CaiFuMatchgateIdentities V) :
    ProductFormSpectrum l (gammaMatrix l V * gammaMatrix l E) ∧
      ProductFormSpectrum l (gammaMatrix l V * revOp l * gammaMatrix l E * revOp l) :=
  ⟨productFormSpectrum_of_mem_matchgateClass hl (gammaMatrix_mul_mem hE hV).1,
    productFormSpectrum_of_mem_matchgateClass hl (gammaMatrix_mul_mem hE hV).2⟩

end SymPlGH.Paper.MatchgateCycles
