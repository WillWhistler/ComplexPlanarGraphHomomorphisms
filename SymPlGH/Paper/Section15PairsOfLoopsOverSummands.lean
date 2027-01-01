module

public import SymPlGH.Paper.Section15BundlesLabelsCentreWithProducts
public import SymPlGH.Paper.Section15BundlesPairProducts
public import SymPlGH.Paper.Section15BundlesJointNumbering
public import SymPlGH.Evaluation.Odd.Record.OddRNatDatum
public import SymPlGH.Evaluation.Odd.Codes.FrobCoordinates
public import SymPlGH.Paper.Section15LoopsLemma
public import SymPlGH.Paper.Section15CellGrades
public import SymPlGH.Paper.Section15CellRefinedTransfer
public import SymPlGH.Paper.Section15PairsOfLoopsLaws
public import SymPlGH.Evaluation.Odd.Fine.CodedRepeat

/-!
# Lemma 15.66: the labels of the pairs of loops over the pairs of summands

At a cut with a vacuum whose copies `c_i` of the centre (the summands of the grade-zero algebra) are natural loops of
the vacuum, orthogonal idempotents with sum `1`, passed literally by the host, and with the Gram `ρ J` of the product
(2) between the range projections `J` of the pairs of loops:

* `pairMulRaw_copies`: `(c_i ⊗ c_j)(c_k ⊗ c_l) = δ_ik δ_jl c_i ⊗ c_j` for the product (2);
* `copyPairs_laws`: **the pairs `u_ij = √ρ (c_i ⊗ c_j)` are orthogonal idempotents of `m_J = ρ^{-1/2}(2)` in `J`
  summing to the unit**, with `u_ij u_kl^* = δ_ik δ_jl ρ (d_B k²)²` and `|Γ_a ∩ Γ_b| = ρ (d_B k²)²`;
* `copy_reading_fibres`, `copyPairs_labels`: **in a COPY reading the labels are the summands of `J`, `|Γ_a|` of
  them over each pair of summands**.

At a fine cut `c` refined by the numbered centre, from the Gram `ρ E_J` of the cut product of pairs on the doubled
wire (`pairsMulCut_gram_of`, `carrier_jGram_of`, `refined_jGram_of`): `refined_copyPairs_laws`,
`refined_copyPairs_labels`, `card_gradesWithLoop_of_gram`, `gradesWithLoop_eq_of_gram`. For the bundles of `J` and
`J′`: `pairLoopsScale_gram`, `pairLoopsScale_false` (the mirror has the scale of `J`) and
`pairLoopsScale_mul_sq_eq_card_gradesWithLoop`: **`ρ (d_B k²)² = |Γ₀|`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Symmetric

section Pairs

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

variable {K : CutStrands R} {Cr : CutCrossingsCore K}

theorem ptensor_smul_smul {A B : C} (a b : ℂ) (p : 𝟙_ C ⟶ A) (q : 𝟙_ C ⟶ B) :
    ptensor (a • p) (b • q) = (a * b) • ptensor p q := by
  unfold ptensor
  rw [CutStrands.smul_tensor_smul, Linear.comp_smul]

/-- **The product (2) on two pairs of states that the host passes literally and that multiply as orthogonal
idempotents**: `(x_i ⊗ x_j)(x_k ⊗ x_l) = δ_ik δ_jl x_i ⊗ x_j`. -/
theorem pairMulRaw_copies {ι : Type} [DecidableEq ι] (x : ι → (𝟙_ C ⟶ K.hostObj))
    (hmul : ∀ i k, ptensor (x i) (x k) ≫ K.hostMul = if i = k then x i else 0)
    (hpass : ∀ i, (λ_ K.hostObj).inv ≫ (x i ▷ K.hostObj) ≫ Cr.hostCable =
      (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ x i)) (i j k l : ι) :
    ptensor (ptensor (x i) (x j)) (ptensor (x k) (x l)) ≫ Cr.pairMulRaw =
      if i = k ∧ j = l then ptensor (x i) (x j) else 0 := by
  have h3 : ptensor (ptensor (x i) (x j)) (x k) ≫ Cr.hostCable3 = ptensor (x k) (ptensor (x i) (x j)) :=
    ptensor_pass_swap _ _ _ (ptensor_pass (x i) (x j) Cr.hostCable Cr.hostCable (hpass i) (hpass j))
  unfold CutCrossingsCore.pairMulRaw
  rw [← Category.assoc, ptensor_assoc_inv, ← Category.assoc, ptensor_whiskerRight, h3, ← Category.assoc,
    ptensor_assoc, ← Category.assoc, ptensor_whiskerLeft, ptensor_assoc, ← Category.assoc, ptensor_assoc_inv,
    ptensor_comp, hmul, hmul]
  by_cases hik : k = i
  · subst hik
    by_cases hjl : j = l
    · subst hjl; simp
    · simp only [hjl, and_false, ite_true, ite_false]
      unfold ptensor; simp
  · have : ¬ (i = k ∧ j = l) := fun h => hik h.1.symm
    simp only [hik, ite_false, Ne.symm hik]
    unfold ptensor; simp

/-- **The Gram of two pairs of states with orthogonal Grams.** -/
theorem ptensor_gram {A B : C} (p p' : 𝟙_ C ⟶ A) (q q' : 𝟙_ C ⟶ B) (a b : ℂ)
    (ha : p ≫ D.adjoint p' = a • 𝟙 _) (hb : q ≫ D.adjoint q' = b • 𝟙 _) :
    ptensor p q ≫ D.adjoint (ptensor p' q') = (a * b) • 𝟙 _ := by
  have hl : D.adjoint (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).hom := by rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
  unfold ptensor
  rw [D.adjoint_comp, adjoint_tensorHom_copies, hl, Category.assoc, tensorHom_comp_tensorHom_assoc, ha, hb,
    CutStrands.smul_tensor_smul, Linear.smul_comp, Linear.comp_smul, MonoidalCategory.id_tensorHom_id,
    Category.id_comp, Iso.inv_hom_id]

end Pairs


/-! ### Orthogonal idempotents in a COPY reading -/

/-- **Orthogonal idempotents of the pointwise product summing to `1` are indicators of a partition**: each point
lies under exactly one of them, and the number of the points under one is its squared norm. -/
theorem copy_reading_fibres {X κ : Type} [Fintype X] [Fintype κ] [DecidableEq κ] (u : κ → X → ℂ)
    (hidem : ∀ a b x, u a x * u b x = if a = b then u a x else 0) (hsum : ∀ x, ∑ a, u a x = 1) :
    ∃ F : X → κ, (∀ a x, u a x = if F x = a then 1 else 0) ∧
      ∀ a, ((Finset.univ.filter fun x => F x = a).card : ℂ) = ∑ x, u a x * star (u a x) := by
  classical
  have h01 : ∀ a x, u a x = 0 ∨ u a x = 1 := fun a x => by
    have h := hidem a a x
    rw [if_pos rfl] at h
    have : u a x * (u a x - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hex : ∀ x, ∃ a, u a x = 1 := fun x => by
    by_contra hno
    push Not at hno
    have : ∑ a, u a x = 0 := Finset.sum_eq_zero fun a _ => (h01 a x).resolve_right (hno a)
    rw [hsum x] at this
    exact one_ne_zero this
  choose F hF using hex
  have hind : ∀ a x, u a x = if F x = a then 1 else 0 := fun a x => by
    split_ifs with h
    · rw [← h]; exact hF x
    · have e := hidem a (F x) x
      rw [if_neg (Ne.symm h), hF x, mul_one] at e
      exact e
  refine ⟨F, hind, fun a => ?_⟩
  simp only [hind]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-! ### The pairs of the copies of the centre at a refined cut -/

section CopyPairs

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Frames SymPlGH.TwoSorted

attribute [local instance] StrandComponent.positionGroup

variable {Kk : Type} [Ring Kk] [Algebra ℂ Kk] [StarRing Kk] {Fr : RefFrobenius Kk} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} (W : CutVacuumCentre Cr) (laws : Ks.host.FrobeniusLaws) (hstd : Ks.host.FlatStandard)
  {nc : ℕ} {c : Fin nc → (𝟙_ (BalObj Aw) ⟶ Ks.hostObj)}
  (hnat : ∀ i, NaturalStateC Cr (c i))
  (hvac : ∀ i, vacF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hloop : ∀ i, loopF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hvv : ∀ i j, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) *
    frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) =
      if i = j then frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) else 0)
  (hv1 : ∑ i, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) = 1)

/-- The host unit state `η_R ⊗ η_L`. -/
abbrev hostUnitState : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj := (λ_ (𝟙_ (BalObj Aw))).inv ≫ (Ks.KR.A.unit ⊗ₘ Ks.KL.A.unit)

include laws hvv in
/-- **The copies multiply as orthogonal idempotents in the host**: `μ (c_i ⊗ c_k) = δ_ik c_i`. -/
theorem copies_host_mul (i k : Fin nc) :
    ptensor (c i) (c k) ≫ Ks.hostMul = if i = k then c i else 0 := by
  have hr : c i ≫ stateRMul Ks.hostMul (c k) = if i = k then c i else 0 := by
    apply hostStateVec_injective Ks.host
    refine (hostStateVec_rmul Ks.host (c i) (c k)).trans ?_
    rw [copy_mul_sumVec laws hvv]
    split_ifs
    · rfl
    · unfold hostStateVec
      exact (Matrix.zero_mul _).symm
  rw [← hr, state_rmul_eq]
  unfold ptensor
  simp only [Category.assoc]

include W laws hv1 in
/-- **The copies sum to the host unit.** -/
theorem copies_sum_hostUnit : ∑ i, c i = hostUnitState (Ks := Ks) := by
  have h := (copies_sum_unit laws hv1 (W := W)).symm.trans W.unit_eq
  have hk' : W.k' ≠ 0 := fun h0 => by
    have e := W.k_mul; rw [h0, mul_zero] at e; exact zero_ne_one e
  have e2 := congrArg (fun f => W.k'⁻¹ • f) h
  simp only [smul_smul, inv_mul_cancel₀ hk', one_smul] at e2
  exact e2


/-- The product (2) between the range projections `J`, before scaling. -/
abbrev rawPairMul : (Ks.hostObj ⊗ Ks.hostObj) ⊗ (Ks.hostObj ⊗ Ks.hostObj) ⟶ Ks.hostObj ⊗ Ks.hostObj :=
  (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange

/-- **The pair `u_ij = √ρ (c_i ⊗ c_j)` of two copies of the centre.** -/
abbrev copyPair (ρ : ℝ) (c : Fin nc → (𝟙_ (BalObj Aw) ⟶ Ks.hostObj)) (i j : Fin nc) :
    𝟙_ (BalObj Aw) ⟶ Ks.hostObj ⊗ Ks.hostObj :=
  ((Real.sqrt ρ : ℝ) : ℂ) • ptensor (c i) (c j)

theorem sqrt_mul_self_C {ρ : ℝ} (hρ : 0 < ρ) :
    ((Real.sqrt ρ : ℝ) : ℂ) * ((Real.sqrt ρ : ℝ) : ℂ) = (ρ : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hρ.le]

theorem sqrt_ne_C {ρ : ℝ} (hρ : 0 < ρ) : ((Real.sqrt ρ : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr hρ).ne'

include hvac hloop in
theorem copies_pair_range (i j : Fin nc) :
    ptensor (c i) (c j) ≫ W.jUncutRange = ptensor (c i) (c j) :=
  pairState₂_jUncutRange (state_piece_zero_of_flat W (hvac i) (hloop i))
    (state_piece_zero_of_flat W (hvac j) (hloop j))

include laws hstd hnat hvac hloop hvv hv1 in
/-- **Lemma 15.66, the labels over the pairs of summands, at a cut refined by the numbered centre**: with the Gram
`ρ J` of the product (2) between the range projections, the product `m_J = ρ^{-1/2} (J ⊗ J)(2)J` and the pairs
`u_ij = √ρ (c_i ⊗ c_j)` of the copies of the centre:
(1) each `u_ij` lies in `J`;
(2) the `u_ij` are orthogonal idempotents for `m_J`: `m_J (u_ij ⊗ u_kl) = δ_ik δ_jl u_ij`;
(3) they sum to the unit `√ρ (η ⊗ η)` of `J`;
(4) their Gram is `u_ij u_kl^* = δ_ik δ_jl ρ (d_B k²)²`;
(5) `ρ (d_B k²)² = |Γ_a ∩ Γ_b|` for all summands `a`, `b`, `Γ_a` the grades with a loop at `a`;
(6) `m_J m_J^* = J`. -/
theorem copyPairs_laws (hscal : ClosedScalarC Cr) (hlines : CentreLinesC W c)
    (hpass : ∀ i, (λ_ Ks.hostObj).inv ≫ (c i ▷ Ks.hostObj) ≫ Cr.hostCable = (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ c i))
    (hk : 0 < Fr.k) (htr : TraceCountC W c) (hne : ∀ i, hostStateVec Ks.host (c i) ≠ 0) (hP : Cr.PairsPass)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hn : (BalObj.monoidalDagger Aw).adjoint W.jMul ≫ W.jMul =
      ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) * ρ) • W.jUncutRange) :
    (∀ i j, copyPair ρ c i j ≫ W.jUncutRange = copyPair ρ c i j) ∧
    (∀ i j k l, ptensor (copyPair ρ c i j) (copyPair ρ c k l) ≫ ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul W) =
      if i = k ∧ j = l then copyPair ρ c i j else 0) ∧
    (∑ i, ∑ j, copyPair ρ c i j = ((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := Ks)) hostUnitState) ∧
    (∀ i j k l, copyPair ρ c i j ≫ (BalObj.monoidalDagger Aw).adjoint (copyPair ρ c k l) =
      (if i = k ∧ j = l then (ρ : ℂ) * ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2 else 0) • 𝟙 _) ∧
    (∀ a b, ((Finset.univ.filter fun g => LoopSystem.loopSpace
        (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines)
        (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥ ∧ LoopSystem.loopSpace
        (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines)
        (hostLoopAlgebra W.hostLoopProj laws hstd) b g ≠ ⊥).card : ℂ) =
      (ρ : ℂ) * ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) ∧
    (BalObj.monoidalDagger Aw).adjoint ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul W) ≫
      ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul W) = W.jUncutRange := by
  set s : ℂ := ((Real.sqrt ρ : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := sqrt_ne_C hρ
  have hss : s * s = (ρ : ℂ) := sqrt_mul_self_C hρ
  have hsc : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hJ := copies_pair_range W hvac hloop
  have hraw : (BalObj.monoidalDagger Aw).adjoint (rawPairMul W) ≫ rawPairMul W = (ρ : ℂ) • W.jUncutRange := by
    set w : ℂ := (W.V.dB : ℂ) * (W.k : ℂ) ^ 2 with hwdef
    have hk0 : (W.k : ℂ) ≠ 0 := fun h0 => by
      have e := W.k_mul; rw [h0, zero_mul] at e; exact zero_ne_one e
    have hw : w ≠ 0 := mul_ne_zero (RangeCentre.dB_ne_zero (B := W.V)) (pow_ne_zero 2 hk0)
    have hwc : (starRingEnd ℂ) w = w := by
      rw [hwdef, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
    have e : (BalObj.monoidalDagger Aw).adjoint W.jMul ≫ W.jMul =
        (w ^ 2) • ((BalObj.monoidalDagger Aw).adjoint (rawPairMul W) ≫ rawPairMul W) := by
      unfold CutVacuumCentre.jMul rawPairMul
      rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, hwc]
      congr 1
      rw [hwdef]
      ring
    rw [e] at hn
    have h2 := congrArg (fun f => (w ^ 2)⁻¹ • f) hn
    simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hw), one_smul] at h2
    rw [h2]
    congr 1
    field_simp
  -- (1)
  have h1 : ∀ i j, copyPair ρ c i j ≫ W.jUncutRange = copyPair ρ c i j := fun i j => by
    rw [copyPair, Linear.smul_comp, hJ]
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2)
    intro i j k l
    rw [copyPair, copyPair, ptensor_smul_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, rawPairMul,
      ← Category.assoc, ptensor_comp, hJ, hJ, ← Category.assoc,
      pairMulRaw_copies c (copies_host_mul laws hvv) hpass]
    have e : ((Real.sqrt ρ : ℝ) : ℂ) * ((Real.sqrt ρ : ℝ) : ℂ) * s⁻¹ = s := by rw [hs]; field_simp
    rw [e]
    split_ifs
    · rw [hJ]
    · rw [Limits.zero_comp, smul_zero]
  · -- (3)
    rw [← copies_sum_hostUnit W laws hv1]
    simp only [copyPair, ← Finset.smul_sum]
    congr 1
    unfold ptensor
    rw [CategoryTheory.sum_tensor, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CategoryTheory.tensor_sum, Preadditive.comp_sum]
  · -- (4)
    intro i j k l
    have hg := copies_gram_dB laws hstd hnat hvac hloop hvv hv1 hk hscal htr hne
    rw [copyPair, copyPair, LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul,
      ptensor_gram _ _ _ _ _ _ (hg i k) (hg j l), smul_smul, hsc, hss]
    congr 1
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      simp only [hik, hjl, ite_true, ite_false, and_true, and_false, mul_zero, zero_mul] <;> ring
  · -- (5)
    intro a b
    obtain ⟨i, hi, -⟩ := summandBlocks_p laws hstd hnat hvac hloop hvv hv1 hscal hlines a
    obtain ⟨j, hj, -⟩ := summandBlocks_p laws hstd hnat hvac hloop hvv hv1 hscal hlines b
    have h := card_inter_eq_of_gram W laws hstd (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines) hP
      hscal (summandBlocks_mem_loop laws hstd hnat hvac hloop hvv hv1 hscal hlines)
      (fun s hs hf hid => summandBlocks_split laws hstd hnat hvac hloop hvv hv1 hscal hlines a s hs hf hid)
      (fun s hs hf hid => summandBlocks_split laws hstd hnat hvac hloop hvv hv1 hscal hlines b s hs hf hid)
      hi hj (hnat i) (hnat j) (state_piece_zero_of_flat W (hvac i) (hloop i))
      (state_piece_zero_of_flat W (hvac j) (hloop j)) (hpass i) (hpass j) hn
    rw [h]
    ring
  · -- (6)
    rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, hraw, smul_smul, map_inv₀, hsc]
    have e : s⁻¹ * s⁻¹ * (ρ : ℂ) = 1 := by rw [← hss]; field_simp
    rw [e, one_smul]

include laws hstd hnat hvac hloop hvv hv1 in
/-- **Lemma 15.66, the labels are the summands, `|Γ₀|` of them over each pair of summands of the grade-zero
algebra**, at a cut refined by the numbered centre: in every COPY reading of `J` (a finite set `X` of labels and a
linear bijection `Φ` of the states of `J` onto the functions on `X` that reads `m_J` as the pointwise product, the
unit `√ρ (η ⊗ η)` as the constant `1` and the inner product as the inner product of `ℂ^X`), the states `e_x` read as
the labels `x` are the summands of `J`: nonzero orthogonal idempotents of `m_J` summing to the unit; each lies
under exactly one pair `u_ij` of copies of the centre (`m_J (e_x ⊗ u_ij) = e_x` or `0`), `u_ij` is the sum of the
`e_x` under it, and over each pair `(i, j)` lie `|Γ_a|` of them, for every summand `a`. -/
theorem copyPairs_labels (hscal : ClosedScalarC Cr) (hlines : CentreLinesC W c)
    (hpass : ∀ i, (λ_ Ks.hostObj).inv ≫ (c i ▷ Ks.hostObj) ≫ Cr.hostCable = (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ c i))
    (hk : 0 < Fr.k) (htr : TraceCountC W c) (hne : ∀ i, hostStateVec Ks.host (c i) ≠ 0) (hP : Cr.PairsPass)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hn : (BalObj.monoidalDagger Aw).adjoint W.jMul ≫ W.jMul =
      ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) * ρ) • W.jUncutRange)
    (X : Type) [Fintype X] [DecidableEq X]
    (Φ : (𝟙_ (BalObj Aw) ⟶ Ks.hostObj ⊗ Ks.hostObj) →ₗ[ℂ] (X → ℂ))
    (hmulΦ : ∀ s t, s ≫ W.jUncutRange = s → t ≫ W.jUncutRange = t →
      Φ (ptensor s t ≫ ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul W)) = Φ s * Φ t)
    (hunitΦ : Φ (((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := Ks)) hostUnitState) = 1)
    (hreadΦ : ∀ s t, s ≫ W.jUncutRange = s → t ≫ W.jUncutRange = t →
      R.read (s ≫ (BalObj.monoidalDagger Aw).adjoint t) = ∑ x, Φ s x * star (Φ t x))
    (hbij : ∀ f : X → ℂ, ∃! s, s ≫ W.jUncutRange = s ∧ Φ s = f) :
    ∃ (e : X → (𝟙_ (BalObj Aw) ⟶ Ks.hostObj ⊗ Ks.hostObj)) (F : X → Fin nc × Fin nc),
      (∀ x, e x ≫ W.jUncutRange = e x ∧ e x ≠ 0 ∧ Φ (e x) = Pi.single x 1) ∧
      (∀ x y, ptensor (e x) (e y) ≫ ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul W) = if x = y then e x else 0) ∧
      (∑ x, e x = ((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := Ks)) hostUnitState) ∧
      (∀ x i j, ptensor (e x) (copyPair ρ c i j) ≫ ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul W) =
        if F x = (i, j) then e x else 0) ∧
      (∀ i j, copyPair ρ c i j = ∑ x ∈ Finset.univ.filter (fun x => F x = (i, j)), e x) ∧
      (∀ i j a, ((Finset.univ.filter fun x => F x = (i, j)).card : ℂ) =
        ((Finset.univ.filter fun g => LoopSystem.loopSpace
          (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines)
          (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥).card : ℂ)) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
    copyPairs_laws W laws hstd hnat hvac hloop hvv hv1 hscal hlines hpass hk htr hne hP hρ hn
  set J := W.jUncutRange with hJdef
  set mJ := (((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • rawPairMul W with hmJ
  set uJ := ((Real.sqrt ρ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := Ks)) hostUnitState with huJ
  have uniq : ∀ s t, s ≫ J = s → t ≫ J = t → Φ s = Φ t → s = t := fun s t hs ht h =>
    (hbij (Φ t)).unique ⟨hs, h⟩ ⟨ht, rfl⟩
  have hmJJ : ∀ s t, (ptensor s t ≫ mJ) ≫ J = ptensor s t ≫ mJ := fun s t => by
    rw [hmJ, Category.assoc, Linear.smul_comp, rawPairMul, Category.assoc, Category.assoc,
      W.jUncutRange_idem]
  have hsumJ : ∀ (S : Finset X) (f : X → (𝟙_ (BalObj Aw) ⟶ Ks.hostObj ⊗ Ks.hostObj)),
      (∀ x, f x ≫ J = f x) → (∑ x ∈ S, f x) ≫ J = ∑ x ∈ S, f x := fun S f hf => by
    rw [Preadditive.sum_comp]; exact Finset.sum_congr rfl fun x _ => hf x
  choose e he using fun x : X => (hbij (Pi.single x 1)).exists
  have heJ : ∀ x, e x ≫ J = e x := fun x => (he x).1
  have heΦ : ∀ x, Φ (e x) = Pi.single x 1 := fun x => (he x).2
  have huJin : uJ ≫ J = uJ := by
    rw [← h3, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Preadditive.sum_comp]; exact Finset.sum_congr rfl fun j _ => h1 i j
  -- the fibres of the pairs
  obtain ⟨F, hF, hcard⟩ := copy_reading_fibres (fun ij : Fin nc × Fin nc => Φ (copyPair ρ c ij.1 ij.2))
    (fun a b x => by
      have e1 := congrFun (hmulΦ _ _ (h1 a.1 a.2) (h1 b.1 b.2)) x
      rw [h2] at e1
      simp only [Pi.mul_apply] at e1
      rw [← e1]
      by_cases hab : a = b
      · subst hab; simp
      · have : ¬ (a.1 = b.1 ∧ a.2 = b.2) := fun h => hab (Prod.ext h.1 h.2)
        simp [hab, this])
    (fun x => by
      have e1 := congrFun hunitΦ x
      rw [← h3, map_sum] at e1
      simp only [map_sum, Finset.sum_apply] at e1
      rw [Fintype.sum_prod_type]
      exact e1)
  refine ⟨e, F, fun x => ⟨heJ x, fun h0 => ?_, heΦ x⟩, fun x y => ?_, ?_, fun x i j => ?_, fun i j => ?_,
    fun i j a => ?_⟩
  · have := congrFun (heΦ x) x
    rw [h0, map_zero] at this
    simp at this
  · apply uniq _ _ (hmJJ _ _) (by split_ifs; exacts [heJ x, Limits.zero_comp])
    rw [hmulΦ _ _ (heJ x) (heJ y), heΦ, heΦ]
    funext z
    split_ifs with hxy
    · subst hxy; rw [heΦ]; simp [Pi.single_apply]
    · rw [map_zero]; simp [Pi.single_apply]; intro h1 h2; exact hxy (h1.symm.trans h2).symm
  · apply uniq _ _ (hsumJ _ _ heJ) huJin
    rw [hunitΦ, map_sum]
    funext z
    simp [heΦ, Pi.single_apply]
  · apply uniq _ _ (hmJJ _ _) (by split_ifs; exacts [heJ x, Limits.zero_comp])
    rw [hmulΦ _ _ (heJ x) (h1 i j), heΦ]
    funext z
    have hz := hF (i, j) z
    simp only at hz
    rw [Pi.mul_apply, hz]
    by_cases hzx : z = x
    · subst hzx
      by_cases hx : F z = (i, j) <;> simp [hx, heΦ]
    · by_cases hx : F x = (i, j) <;> simp [hx, heΦ, Pi.single_apply, hzx]
  · apply uniq _ _ (h1 i j) (hsumJ _ _ heJ)
    rw [map_sum]
    funext z
    have hz := hF (i, j) z
    simp only at hz
    rw [hz, Finset.sum_apply]
    simp only [heΦ, Pi.single_apply]
    rw [Finset.sum_ite_eq]
    simp
  · have hc := hcard (i, j)
    simp only at hc
    rw [hc, ← hreadΦ _ _ (h1 i j) (h1 i j), h4, if_pos ⟨rfl, rfl⟩, map_smul, R.read_id, smul_eq_mul, mul_one,
      ← h5 a a]
    simp only [and_self]

end CopyPairs

end SymPlGH.Paper.Section15

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Gram

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

/-- **The Gram of the cut product of pairs from the Gram of a compression**: if `ι` is an isometry onto the range
of `E_J` and `m₀ = ι^* v (ι ⊗ ι)` has `m₀ m₀^* = ρ`, then `E_J v (E_J ⊗ E_J)` has the Gram `ρ E_J`. -/
theorem pairsMulCut_gram_of {b : Bool} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d (pairWord b)) Xo ℂ} (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) {ρ : ℂ}
    (h : pairsMul₀ d b ι * (pairsMul₀ d b ι)ᴴ = ρ • 1) :
    pairsMulCut d b * (pairsMulCut d b)ᴴ = ρ • pairLoopsProj d b := by
  have hcut : pairsMulCut d b = ι * pairsMul₀ d b ι * (ιᴴ ⊗ₖ ιᴴ) := by
    rw [pairsMulCut, pairsMul₀, ← hp, Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  have hk : (ιᴴ ⊗ₖ ιᴴ) * (ιᴴ ⊗ₖ ιᴴ)ᴴ = (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, hι,
      Matrix.one_kronecker_one]
  rw [hcut, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc ι * pairsMul₀ d b ι * (ιᴴ ⊗ₖ ιᴴ) * ((ιᴴ ⊗ₖ ιᴴ)ᴴ * ((pairsMul₀ d b ι)ᴴ * ιᴴ))
      = ι * (pairsMul₀ d b ι * ((ιᴴ ⊗ₖ ιᴴ) * (ιᴴ ⊗ₖ ιᴴ)ᴴ) * (pairsMul₀ d b ι)ᴴ) * ιᴴ := by
        simp only [Matrix.mul_assoc]
    _ = ρ • pairLoopsProj d b := by
        rw [hk, Matrix.mul_one, h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hp]

theorem gram_of_submatrix {A B A' B' : Type} [Fintype B] [Fintype B'] [DecidableEq A] [DecidableEq A']
    (M : Matrix A B ℂ) (N : Matrix A A ℂ) (e : A' ≃ A) (f : B' ≃ B) {ρ : ℂ}
    (h : M.submatrix e f * (M.submatrix e f)ᴴ = ρ • N.submatrix e e) : M * Mᴴ = ρ • N := by
  have h3 : (ρ • N).submatrix e e = ρ • N.submatrix e e := by ext; simp
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← h3] at h
  have h2 := congrArg (fun K => K.submatrix e.symm e.symm) h
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h2
  exact h2

/-- **The Gram of the product of the comparison code on the carriers** from the Gram `ρ E_J` of the cut product of
pairs. -/
theorem carrier_jGram_of (c : FineCut d) {ρ : ℂ}
    (h : pairsMulCut d true * (pairsMulCut d true)ᴴ = ρ • pairLoopsProj d true) :
    PassedCarrier.adj c.cJMulR ≫ c.cJMulR = ρ • c.cJRange := by
  apply PassedCarrier.hom_ext
  rw [PassedCarrier.mat_comp, PassedCarrier.mat_adj, PassedCarrier.mat_smul]
  rw [pairsMulCut_eq_cJMulR d c, pairLoopsProj_eq_cJRange c] at h
  exact gram_of_submatrix _ _ _ _ h

end Gram


section RefinedCut

open SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

set_option quotPrecheck false

set_option hygiene false in
local notation "AC" => (FineCut.centreCornerAt c).centreRefinedCut
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c)

set_option hygiene false in
local notation "ZC" => centreCutBlocks (FineCut.centreCutCopiesAt c)

/-- **The Gram of the product of the comparison code at the cut refined by the numbered centre** from the Gram
`ρ E_J` of the cut product of pairs: `ν^* ν = (d_B k²)² ρ J`, `d_B` and `k` those of the fine cut. -/
theorem refined_jGram_of {ρ : ℂ} (h : pairsMulCut d true * (pairsMulCut d true)ᴴ = ρ • pairLoopsProj d true) :
    (BalObj.monoidalDagger _).adjoint (AC).W.jMul ≫ (AC).W.jMul =
      ((((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ^ 2) * ρ) • (AC).W.jUncutRange :=
  (FineCut.carriedVacuum_data ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))
    (FineCut.centreCornerAt c).hmin).j_gram (jMul_gram_of_raw c.vacuum (c.jGram_of_carrier (carrier_jGram_of c h)))

/-- The scales `d_B` and `k` of the refined cut are those of the fine cut. -/
theorem refined_scale :
    ((AC).W.V.dB : ℂ) * ((AC).W.k : ℂ) ^ 2 = (c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2 := by
  erw [(FineCut.carriedVacuum_data ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))
    (FineCut.centreCornerAt c).hmin).k, (FineCut.carriedVacuum_data ((FineCut.centreCornerAt c).realizable
      (FineCut.readersRealizable _)) (FineCut.centreCornerAt c).hmin).dB]

/-- The Gram of the product of the comparison code at the refined cut with its own scales. -/
theorem refined_jGram_of' {ρ : ℂ} (h : pairsMulCut d true * (pairsMulCut d true)ᴴ = ρ • pairLoopsProj d true) :
    (BalObj.monoidalDagger _).adjoint (AC).W.jMul ≫ (AC).W.jMul =
      (((((AC).W.V.dB : ℂ) * ((AC).W.k : ℂ) ^ 2) ^ 2) * ρ) • (AC).W.jUncutRange := by
  rw [refined_scale c]
  exact refined_jGram_of c h

/-- **The pairs of the copies of the centre at the refined cut** (Lemma 15.66): `copyPairs_laws` at the cut of `c`
refined by the numbered centre, for the Gram `ρ E_J` of the cut product of pairs. -/
theorem refined_copyPairs_laws {ρ : ℝ} (hρ : 0 < ρ)
    (h : pairsMulCut d true * (pairsMulCut d true)ᴴ = (ρ : ℂ) • pairLoopsProj d true) :
    type_of% (copyPairs_laws (AC).W (AC).hostLaws (AC).hostStd (FineCut.centreCutCopiesAt c).hnat
      (FineCut.centreCutCopiesAt c).hvac (FineCut.centreCutCopiesAt c).hloop (FineCut.centreCutCopiesAt c).hvv
      (FineCut.centreCutCopiesAt c).hv1
      (centreCut_closedScalar (FineCut.centreCornerAt c)
        ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c))
      (FineCut.centreCutCopiesAt c).hlines (FineCut.centreCutCopiesAt c).hpass (AC).hk
      ((FineCut.centreCornerAt c).summand_traceCount (FineCut.readersRealizable _) (FineCut.summandBalanced c))
      (centreCutAt_copy_ne c)
      (FineCut.carriedCrossings_pairsPass ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))
        (FineCut.centreCornerAt c).hmin) hρ (refined_jGram_of' c h)) :=
  copyPairs_laws (AC).W (AC).hostLaws (AC).hostStd (FineCut.centreCutCopiesAt c).hnat
    (FineCut.centreCutCopiesAt c).hvac (FineCut.centreCutCopiesAt c).hloop (FineCut.centreCutCopiesAt c).hvv
    (FineCut.centreCutCopiesAt c).hv1
    (centreCut_closedScalar (FineCut.centreCornerAt c)
      ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c))
    (FineCut.centreCutCopiesAt c).hlines (FineCut.centreCutCopiesAt c).hpass (AC).hk
    ((FineCut.centreCornerAt c).summand_traceCount (FineCut.readersRealizable _) (FineCut.summandBalanced c))
    (centreCutAt_copy_ne c)
    (FineCut.carriedCrossings_pairsPass ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))
      (FineCut.centreCornerAt c).hmin) hρ (refined_jGram_of' c h)

/-- **The labels of `J` over the pairs of summands at the refined cut** (Lemma 15.66): `copyPairs_labels` at the cut
of `c` refined by the numbered centre, for the Gram `ρ E_J` of the cut product of pairs. -/
theorem refined_copyPairs_labels {ρ : ℝ} (hρ : 0 < ρ)
    (h : pairsMulCut d true * (pairsMulCut d true)ᴴ = (ρ : ℂ) • pairLoopsProj d true) :
    type_of% (copyPairs_labels (AC).W (AC).hostLaws (AC).hostStd (FineCut.centreCutCopiesAt c).hnat
      (FineCut.centreCutCopiesAt c).hvac (FineCut.centreCutCopiesAt c).hloop (FineCut.centreCutCopiesAt c).hvv
      (FineCut.centreCutCopiesAt c).hv1
      (centreCut_closedScalar (FineCut.centreCornerAt c)
        ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c))
      (FineCut.centreCutCopiesAt c).hlines (FineCut.centreCutCopiesAt c).hpass (AC).hk
      ((FineCut.centreCornerAt c).summand_traceCount (FineCut.readersRealizable _) (FineCut.summandBalanced c))
      (centreCutAt_copy_ne c)
      (FineCut.carriedCrossings_pairsPass ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))
        (FineCut.centreCornerAt c).hmin) hρ (refined_jGram_of' c h)) :=
  copyPairs_labels (AC).W (AC).hostLaws (AC).hostStd (FineCut.centreCutCopiesAt c).hnat
      (FineCut.centreCutCopiesAt c).hvac (FineCut.centreCutCopiesAt c).hloop (FineCut.centreCutCopiesAt c).hvv
      (FineCut.centreCutCopiesAt c).hv1
      (centreCut_closedScalar (FineCut.centreCornerAt c)
        ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c))
      (FineCut.centreCutCopiesAt c).hlines (FineCut.centreCutCopiesAt c).hpass (AC).hk
      ((FineCut.centreCornerAt c).summand_traceCount (FineCut.readersRealizable _) (FineCut.summandBalanced c))
      (centreCutAt_copy_ne c)
      (FineCut.carriedCrossings_pairsPass ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))
        (FineCut.centreCornerAt c).hmin) hρ (refined_jGram_of' c h)

/-- **The order of the group of the grades with a loop** (Lemma 15.66, step (5a)): at the cut of `c` refined by the
numbered centre, for the Gram `ρ E_J` of the cut product of pairs, `|Γ_a| = ρ (d_B k²)²` for every summand `a`. -/
theorem card_gradesWithLoop_of_gram {ρ : ℝ} (hρ : 0 < ρ)
    (h : pairsMulCut d true * (pairsMulCut d true)ᴴ = (ρ : ℂ) • pairLoopsProj d true) (a : Fin (ZC).r) :
    (Nat.card (gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a) : ℂ) =
      (ρ : ℂ) * ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ^ 2 := by
  classical
  have h5 := (refined_copyPairs_laws c hρ h).2.2.2.2.1 a a
  simp only [and_self] at h5
  rw [refined_scale c] at h5
  rw [← h5, Nat.card_eq_fintype_card, Fintype.card_subtype]
  norm_cast
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

/-- **The groups of the grades with a loop are one group** (Lemma 15.66, step (5a)): at the cut of `c` refined by the
numbered centre, `Γ_a = Γ_b` for all summands, every pair of summands having the common count `ρ (d_B k²)²`. -/
theorem gradesWithLoop_eq_of_gram {ρ : ℝ} (hρ : 0 < ρ)
    (h : pairsMulCut d true * (pairsMulCut d true)ᴴ = (ρ : ℂ) • pairLoopsProj d true) (a b : Fin (ZC).r) :
    gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a =
      gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) b := by
  ext g
  exact iff_of_card_inter_const (fun a g => LoopSystem.loopSpace (ZC) (AC).loopAlg a g ≠ ⊥)
    (fun a b => (refined_copyPairs_laws c hρ h).2.2.2.2.1 a b) a b g

end RefinedCut


section Compress

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

/-- **The Gram of a compression of the product of pairs** is the compression of the Gram of the cut product. -/
theorem pairsMul₀_gram_eq {b : Bool} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {κ : Matrix (stringWire d (pairWord b)) Xo ℂ} (hκ : κᴴ * κ = 1) (hp : κ * κᴴ = pairLoopsProj d b) :
    pairsMul₀ d b κ * (pairsMul₀ d b κ)ᴴ = κᴴ * (pairsMulCut d b * (pairsMulCut d b)ᴴ) * κ := by
  have hc : pairsMul₀ d b κ = κᴴ * pairsMulCut d b * (κ ⊗ₖ κ) := by
    rw [pairsMul₀, pairsMulCut, compress_cut hκ hp]
  have hE := (pairLoopsProj_spec d b).2.1
  have hcut : pairsMulCut d b * (pairLoopsProj d b ⊗ₖ pairLoopsProj d b) = pairsMulCut d b := by
    rw [pairsMulCut, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hE]
  have hkk : (κ ⊗ₖ κ) * (κ ⊗ₖ κ)ᴴ = pairLoopsProj d b ⊗ₖ pairLoopsProj d b := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hp]
  rw [hc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc κᴴ * pairsMulCut d b * (κ ⊗ₖ κ) * ((κ ⊗ₖ κ)ᴴ * ((pairsMulCut d b)ᴴ * κ))
      = κᴴ * (pairsMulCut d b * ((κ ⊗ₖ κ) * (κ ⊗ₖ κ)ᴴ)) * (pairsMulCut d b)ᴴ * κ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hkk, hcut]; simp only [Matrix.mul_assoc]

/-- The projection of the pairs of loops is nonzero: it fixes `𝟙`. -/
theorem pairLoopsProj_ne_zero_of (b : Bool) : pairLoopsProj d b ≠ 0 := by
  intro h0
  apply stringOnes_ne' d (pairWord b)
  have h := (pairLoopsProj_spec d b).2.2.2.2
  rw [h0, Matrix.zero_mulVec] at h
  exact h.symm

/-- **The scale of `J′` is that of `J`**: the product of `J′` read through an isometry `ι` onto its range is the
product of `J` read through the isometry `(U ⊗ U)^* ι` onto the range of `J`. -/
theorem scale_eq_of_false {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d (pairWord false)) Xo ℂ} (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d false)
    {ρf ρt : ℂ} (hf : pairsMul₀ d false ι * (pairsMul₀ d false ι)ᴴ = ρf • 1)
    (ht : pairsMulCut d true * (pairsMulCut d true)ᴴ = ρt • pairLoopsProj d true) : ρf = ρt := by
  have hκ := swap_iso_false (d := d) hι
  have hpκ := swap_proj_false (d := d) hp
  rw [pairsMul₀_false_eq] at hf
  generalize (loopPairSwap d)ᴴ * ι = κ at hκ hpκ hf
  have key : κᴴ * pairLoopsProj d true * κ = 1 := by
    rw [← hpκ, ← Matrix.mul_assoc, hκ, Matrix.one_mul, hκ]
  rw [pairsMul₀_gram_eq hκ hpκ, ht, Matrix.mul_smul, Matrix.smul_mul, key] at hf
  obtain ⟨x⟩ : Nonempty Xo := by
    by_contra hx
    rw [not_nonempty_iff] at hx
    apply pairLoopsProj_ne_zero_of (d := d) false
    rw [← hp]
    ext i j
    simp [Matrix.mul_apply]
  have e := congrFun (congrFun hf x) x
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  exact e.symm

end Compress

section Scale

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Selection

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The Gram of the cut product of pairs is `ρ E_J`**, `ρ` the scale of the product of the bundle of `J`
(`b = true`) or `J′` (`b = false`). -/
theorem pairLoopsScale_gram (hpc : IsPlace M bundleSort pc) (b : Bool) :
    pairsMulCut d b * (pairsMulCut d b)ᴴ =
      ((pairLoopsScale M xfer roots conj keep positive d hpc b : ℝ) : ℂ) • pairLoopsProj d b :=
  pairsMulCut_gram_of (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.iso
    (pairLoopsRange_range xfer conj keep b) (pairLoopsBundle_gram M xfer roots conj keep positive d hpc b).choose_spec.2

/-- **`J` and its mirror `J′` have the same scale**: the product of `J′` is that of `J` read through the mirror
`(U ⊗ U)^*`, an isometry onto `J`. -/
theorem pairLoopsScale_false (hpc : IsPlace M bundleSort pc) :
    pairLoopsScale M xfer roots conj keep positive d hpc false =
      pairLoopsScale M xfer roots conj keep positive d hpc true := by
  set ι' := (pairLoopsBundle M xfer roots conj keep positive d hpc false).X.incl with hι'
  have hι : ι'ᴴ * ι' = 1 := (pairLoopsBundle M xfer roots conj keep positive d hpc false).X.iso
  have hp : ι' * ι'ᴴ = pairLoopsProj d false := pairLoopsRange_range xfer conj keep false
  have hf := (pairLoopsBundle_gram M xfer roots conj keep positive d hpc false).choose_spec.2
  change pairsMul₀ d false ι' * (pairsMul₀ d false ι')ᴴ =
    ((pairLoopsScale M xfer roots conj keep positive d hpc false : ℝ) : ℂ) • 1 at hf
  exact_mod_cast scale_eq_of_false hι hp hf (pairLoopsScale_gram M xfer roots conj keep positive d hpc true)

/-- **The scale of `J` and `J′` times `(d_B k²)²` is the order of the group of the grades with a loop**
(Lemma 15.66, step (5a)): at every fine cut `c` of `d`, with `d_B` and `k` the scales of its vacuum, and every summand
`a` of the cut refined by the numbered centre, `ρ (d_B k²)² = |Γ_a|`, for `J` (`b = true`) and its mirror `J′`
(`b = false`). -/
theorem pairLoopsScale_mul_sq_eq_card_gradesWithLoop (hpc : IsPlace M bundleSort pc) (b : Bool) (c : FineCut d)
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt c)).r) :
    ((pairLoopsScale M xfer roots conj keep positive d hpc b : ℝ) : ℂ) *
        ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ^ 2 =
      (Nat.card (gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a) : ℂ) := by
  have hb : pairLoopsScale M xfer roots conj keep positive d hpc b =
      pairLoopsScale M xfer roots conj keep positive d hpc true := by
    cases b
    · exact pairLoopsScale_false M xfer roots conj keep positive d hpc
    · rfl
  rw [hb]
  exact (card_gradesWithLoop_of_gram c (pairLoopsScale_pos M xfer roots conj keep positive d hpc true)
    (pairLoopsScale_gram M xfer roots conj keep positive d hpc true) a).symm

end Scale

end SymPlGH.Paper.Section15Steps
