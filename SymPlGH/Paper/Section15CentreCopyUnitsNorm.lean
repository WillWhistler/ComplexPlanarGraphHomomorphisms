module

public import SymPlGH.Paper.Section15CentreBlockUnitsInterface

/-!
# The centre decomposition and the norm of the block units at the cut refined by the numbered centre

At a cut with crossings and a vacuum `W` (product `k (e ⊗ e) μ e`, unit `k' η`, `k k' = 1`) and states `c_i` of the
host whose values `v_i` are natural loops of the vacuum, orthogonal idempotents with sum `1`, with the closed natural
arrows scalars and the trace count, the candidate block units `p_i = k⁻¹ c_i` satisfy (Lemma 15.17(b),
Section 15.12, Step 4):

* `copies_gram`: the Gram `c_i c_j^*` is `δ_ij a_i` with `a_i` real and nonzero: it is a closed natural arrow, hence a
  scalar; the left multiplications by the `v_j` are self-adjoint (central idempotents of the vacuum), which makes the
  values orthogonal;
* `centre_eq_gram`: **the centre projection is `Z = Σ_i a_i⁻¹ c_i^* c_i`**: both sides are orthogonal projections, the
  copies lie in the range of `Z`, and by the trace count the range of `Z` is spanned by the `l(t) v_j`;
* `copies_cup_scalar`: in any monoidal dagger category, the centre cup `η m^* (Z ⊗ Z) m = d_B⁻¹ η` with
  `Z = Σ_i a_i⁻¹ c_i^* c_i`, `m (c_i ⊗ c_j) = δ_ij k c_i` and `η = k' Σ_i c_i` gives `k a_j⁻¹ = d_B⁻¹ k'`;
  so `a_j = d_B k²` (`copies_gram_dB`), the products and the unit being `copies_vac_mul` and `copies_sum_unit`;
* `copyUnits_centre`, `copyUnits_norm`: **`Z = Σ_i d_B⁻¹ p_i^* p_i` and `p_i η_B^* = d_B`.**

At the cell: `RNatCell.centreCut_centre` and `RNatCell.centreCut_norm`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
  SymPlGH.Decision.Spaces.Pair.DetectorPassage
open scoped ComplexOrder

attribute [local instance] StrandComponent.positionGroup

/-! ### The centre cup in a monoidal dagger category -/

section CupAbstract

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (D : MonoidalDagger C)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem adjoint_tensorHom_copies {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    D.adjoint (f ⊗ₘ g) = D.adjoint f ⊗ₘ D.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight]
  exact (MonoidalCategory.tensorHom_def' _ _).symm

theorem smul_tensorHom_copies {X Y X' Y' : C} (r : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y') :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    ← MonoidalCategory.tensorHom_def]

theorem tensorHom_smul_copies {X Y X' Y' : C} (r : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    ← MonoidalCategory.tensorHom_def]

variable {D} {H : C} {ι : Type} [Fintype ι] [DecidableEq ι] {c : ι → (𝟙_ C ⟶ H)} {a : ι → ℂ}

/-- A state against the adjoint of a sum of states with the Gram `δ_ij a_i`. -/
theorem copies_adjoint_sum (hg : ∀ i j, c i ≫ D.adjoint (c j) = (if i = j then a i else 0) • 𝟙 (𝟙_ C))
    (κ' : ℂ) (i : ι) : c i ≫ D.adjoint (κ' • ∑ l, c l) = (starRingEnd ℂ κ' * a i) • 𝟙 (𝟙_ C) := by
  rw [LinearMap.map_smulₛₗ, map_sum, Linear.comp_smul, Preadditive.comp_sum]
  simp only [hg, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]

/-- **The centre cup read on states**: with `Z = Σ_i a_i⁻¹ c_i^* c_i`, the Gram `c_i c_j^* = δ_ij a_i` real,
`m (c_i ⊗ c_j) = δ_ij κ c_i`, `η = κ' Σ_i c_i` and `κ̄ κ' = 1`, the cup `η m^* (Z ⊗ Z) m = δ η` gives
`a_j⁻² a_j κ a_j = δ κ' a_j`. -/
theorem copies_cup_scalar (m : H ⊗ H ⟶ H) (η : 𝟙_ C ⟶ H) (Z : H ⟶ H) (κ κ' δ : ℂ)
    (hZ : Z = ∑ i, (a i)⁻¹ • (D.adjoint (c i) ≫ c i))
    (hg : ∀ i j, c i ≫ D.adjoint (c j) = (if i = j then a i else 0) • 𝟙 (𝟙_ C))
    (hra : ∀ i, starRingEnd ℂ (a i) = a i)
    (hm : ∀ i j, (λ_ (𝟙_ C)).inv ≫ (c i ⊗ₘ c j) ≫ m = if i = j then κ • c i else 0)
    (hη : η = κ' • ∑ i, c i) (hκ : starRingEnd ℂ κ * κ' = 1)
    (hcup : η ≫ D.adjoint m ≫ (Z ⊗ₘ Z) ≫ m = δ • η) (j : ι) :
    ((a j)⁻¹ * (a j)⁻¹ * a j * κ * a j) • 𝟙 (𝟙_ C) = (δ * κ' * a j) • 𝟙 (𝟙_ C) := by
  have hcη : ∀ i, c i ≫ D.adjoint η = (starRingEnd ℂ κ' * a i) • 𝟙 (𝟙_ C) := by
    intro i
    rw [hη]
    exact copies_adjoint_sum hg κ' i
  have hcc : ∀ i l, (c i ⊗ₘ c l) ≫ m = (if i = l then κ else 0) • ((λ_ (𝟙_ C)).hom ≫ c i) := by
    intro i l
    calc (c i ⊗ₘ c l) ≫ m = (λ_ (𝟙_ C)).hom ≫ ((λ_ (𝟙_ C)).inv ≫ (c i ⊗ₘ c l) ≫ m) := by
          rw [Iso.hom_inv_id_assoc]
      _ = _ := by
          rw [hm i l]
          split_ifs
          · rw [Linear.comp_smul]
          · rw [Limits.comp_zero, zero_smul]
  have h3 : ∀ i l, η ≫ D.adjoint m ≫ (D.adjoint (c i) ⊗ₘ D.adjoint (c l)) =
      (if i = l then a i else 0) • (λ_ (𝟙_ C)).inv := by
    intro i l
    have e : η ≫ D.adjoint m ≫ (D.adjoint (c i) ⊗ₘ D.adjoint (c l)) =
        D.adjoint ((c i ⊗ₘ c l) ≫ m ≫ D.adjoint η) := by
      rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, adjoint_tensorHom_copies]
      simp only [Category.assoc]
    rw [e, ← Category.assoc, hcc, Linear.smul_comp, Category.assoc, hcη, Linear.comp_smul, Category.comp_id,
      smul_smul, LinearMap.map_smulₛₗ, D.adjoint_leftUnitor]
    congr 1
    split_ifs
    · rw [map_mul, map_mul, starRingEnd_self_apply, hra]
      linear_combination (a i) * hκ
    · rw [zero_mul, map_zero]
  have hZZ : Z ⊗ₘ Z = ∑ i, ∑ l, ((a i)⁻¹ * (a l)⁻¹) •
      ((D.adjoint (c i) ⊗ₘ D.adjoint (c l)) ≫ (c i ⊗ₘ c l)) := by
    rw [hZ, sum_tensor]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_tensorHom_copies, tensorHom_smul_copies, smul_smul, MonoidalCategory.tensorHom_comp_tensorHom]
  have hL : η ≫ D.adjoint m ≫ (Z ⊗ₘ Z) ≫ m = ∑ i, ((a i)⁻¹ * (a i)⁻¹ * a i * κ) • c i := by
    rw [hZZ, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
    have hterm : ∀ l, η ≫ D.adjoint m ≫ (((a i)⁻¹ * (a l)⁻¹) •
        ((D.adjoint (c i) ⊗ₘ D.adjoint (c l)) ≫ (c i ⊗ₘ c l))) ≫ m =
        if i = l then ((a i)⁻¹ * (a i)⁻¹ * a i * κ) • c i else 0 := by
      intro l
      rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Category.assoc,
        ← Category.assoc (D.adjoint m), ← Category.assoc η, h3 i l, Linear.smul_comp, hm i l]
      by_cases h : i = l
      · subst h
        simp only [ite_true, smul_smul]
        congr 1
        ring
      · simp only [h, ite_false, smul_zero]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hR : δ • η = (δ * κ') • ∑ i, c i := by rw [hη, smul_smul]
  have key := congrArg (· ≫ D.adjoint (c j)) (hL.symm.trans (hcup.trans hR))
  simp only [Preadditive.sum_comp, Linear.smul_comp, hg, ite_smul, zero_smul, smul_ite, smul_zero, smul_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  exact key

end CupAbstract

/-! ### At a cut with its crossings and vacuum, read flat -/

section Cut

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} {W : CutVacuumCentre Cr}

/-- The matrices of the maps of the balanced word category, as an additive map. -/
def balMatHom (X Y : BalObj Aw) : (X ⟶ Y) →+ Matrix Y.bo.bim.ι X.bo.bim.ι ℂ where
  toFun f := mat (BalObj.hom f)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem balMat_sum {X Y : BalObj Aw} {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    mat (BalObj.hom (∑ i ∈ s, f i)) = ∑ i ∈ s, mat (BalObj.hom (f i)) :=
  map_sum (balMatHom X Y) f s

theorem balMat_smul {X Y : BalObj Aw} (r : ℂ) (f : X ⟶ Y) :
    mat (BalObj.hom (r • f)) = r • mat (BalObj.hom f) := rfl

theorem balMat_id (X : BalObj Aw) : mat (BalObj.hom (𝟙 X)) = 1 := rfl

theorem balMat_ext {X Y : BalObj Aw} {f g : X ⟶ Y} (h : mat (BalObj.hom f) = mat (BalObj.hom g)) : f = g :=
  BimCat.mat_injective h

/-- The trace of `1` in the reference is its dimension. -/
theorem refFrobenius_trace_one_eq (F : RefFrobenius K) : F.τ 1 = (F.k : ℂ) := by
  conv_lhs => rw [← F.sum_sq]
  rw [map_sum]
  simp [F.orthonormal]

theorem refFrobenius_one_ne_zero (F : RefFrobenius K) (hk : 0 < F.k) : (1 : K) ≠ 0 := by
  intro h
  have e := refFrobenius_trace_one_eq F
  rw [h, map_zero] at e
  have : (F.k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  exact this e.symm

/-- A state on whose value the reference acts faithfully has a nonzero value. -/
theorem hostStateVec_ne_of_faithful {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {Hs : GradedHost (BalObj.monoidalDagger Aw) Γ} (hk : 0 < Fr.k) {s : 𝟙_ (BalObj Aw) ⟶ Hs.H}
    (hf : ∀ t : K, Hs.H.bo.bim.left t * hostStateVec Hs s = 0 → t = 0) : hostStateVec Hs s ≠ 0 := by
  intro h
  apply refFrobenius_one_ne_zero Fr hk
  apply hf
  rw [map_one, Matrix.one_mul, h]

/-- Scalars of the unit object are determined by their multiple of the identity. -/
theorem unit_smul_inj (hk : 0 < Fr.k) {x y : ℂ}
    (h : x • 𝟙 (𝟙_ (BalObj Aw)) = y • 𝟙 (𝟙_ (BalObj Aw))) : x = y := by
  have e := congrArg (fun f : 𝟙_ (BalObj Aw) ⟶ 𝟙_ (BalObj Aw) =>
    (mat (BalObj.hom f) : Matrix (Fin Fr.k) (Fin Fr.k) ℂ) ⟨0, hk⟩ ⟨0, hk⟩) h
  simpa [balMat_smul, balMat_id] using e

/-- Two square matrices agreeing on every column are equal. -/
theorem mat_eq_of_mul_col {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℂ}
    (h : ∀ w : Matrix ι Unit ℂ, M * w = N * w) : M = N := by
  ext i b
  have e := congrFun (congrFun (h (basisCol b)) i) ()
  simpa [basisCol, Matrix.mul_apply] using e

variable (laws : Ks.host.FrobeniusLaws) (hstd : Ks.host.FlatStandard) {nc : ℕ}
  {c : Fin nc → (𝟙_ (BalObj Aw) ⟶ Ks.hostObj)}
  (hnat : ∀ i, NaturalStateC Cr (c i))
  (hvac : ∀ i, vacF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hloop : ∀ i, loopF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hvv : ∀ i j, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) *
    frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) =
      if i = j then frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) else 0)
  (hv1 : ∑ i, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) = 1)

include laws hstd hnat hvac hloop hvv in
/-- **The Gram of the copies** `c_i c_j^* = δ_ij a_i`, with `a_i` real and nonzero: a closed natural arrow is a
scalar, and the values are orthogonal since the left multiplications by them are self-adjoint. -/
theorem copies_gram (hk : 0 < Fr.k) (hscal : ClosedScalarC Cr) (hne : ∀ i, hostStateVec Ks.host (c i) ≠ 0) :
    ∃ a : Fin nc → ℂ, (∀ i j, c i ≫ (BalObj.monoidalDagger Aw).adjoint (c j) =
      (if i = j then a i else 0) • 𝟙 (𝟙_ (BalObj Aw))) ∧ (∀ i, starRingEnd ℂ (a i) = a i) ∧ ∀ i, a i ≠ 0 := by
  have hsc : ∀ i j, ∃ g : ℂ, c i ≫ (BalObj.monoidalDagger Aw).adjoint (c j) = g • 𝟙 (𝟙_ (BalObj Aw)) :=
    fun i j => hscal _ (fun p => natural_comp (hnat i p) (natural_adjoint (hnat j p)))
  choose g hg using hsc
  have hτ : Fr.τ 1 = (Fr.k : ℂ) := refFrobenius_trace_one_eq Fr
  have hτ0 : Fr.τ 1 ≠ 0 := by
    rw [hτ]; exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have hval : ∀ i j, (hostStateVec Ks.host (c j))ᴴ * hostStateVec Ks.host (c i) =
      (g i j * Fr.τ 1) • (1 : Matrix Unit Unit ℂ) := by
    intro i j
    have e := congrArg (fun f => mat (BalObj.hom f)) (hg i j)
    simp only [bal_mat_comp, bal_mat_adjoint, balMat_smul, balMat_id] at e
    show (mat (BalObj.hom (c j)) * refOne Fr)ᴴ * (mat (BalObj.hom (c i)) * refOne Fr) = _
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (refOne Fr), e, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
    ext u w
    rw [Matrix.smul_apply, Matrix.smul_apply, refOne_normSq]
    simp
  have hL : ∀ j, (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)))ᴴ =
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) := fun j =>
    (hostMatchingCut Ks.host laws hstd).herm_of_central_idem (copies_central laws hstd hnat hvac hloop j)
      (by have h := hvv j j; rw [ite_eq_left rfl] at h; exact h)
  have hoff : ∀ i j, i ≠ j → g i j = 0 := by
    intro i j hij
    have hvj : frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) *
        hostStateVec Ks.host (c j) = hostStateVec Ks.host (c j) := by
      rw [copy_mul_sumVec laws hvv j j, ite_eq_left rfl]
    have hvi : frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) *
        hostStateVec Ks.host (c i) = 0 := by
      rw [copy_mul_sumVec laws hvv j i, ite_eq_right (Ne.symm hij)]
    have h0 : (hostStateVec Ks.host (c j))ᴴ * hostStateVec Ks.host (c i) = 0 := by
      rw [← hvj, conjTranspose_mul, hL, Matrix.mul_assoc, hvi, Matrix.mul_zero]
    have e := congrFun (congrFun ((hval i j).symm.trans h0) ()) ()
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at e
    exact (mul_eq_zero.mp e).resolve_right hτ0
  refine ⟨fun i => g i i, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst h; rw [hg, ite_eq_left rfl]
    · rw [hg, ite_eq_right h, hoff i j h]
  · intro i
    have e1 := congrFun (congrFun (hval i i) ()) ()
    have e2 : ((hostStateVec Ks.host (c i))ᴴ * hostStateVec Ks.host (c i))ᴴ =
        (hostStateVec Ks.host (c i))ᴴ * hostStateVec Ks.host (c i) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have e3 := congrFun (congrFun e2 ()) ()
    rw [conjTranspose_apply, e1] at e3
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, star_mul', hτ] at e3
    have hkr : star (Fr.k : ℂ) = (Fr.k : ℂ) := by simp
    rw [hkr] at e3
    have hk0 : (Fr.k : ℂ) ≠ 0 := by rw [← hτ]; exact hτ0
    exact mul_right_cancel₀ hk0 e3
  · intro i h0
    apply hne i
    have e := hval i i
    simp only [h0, zero_mul, zero_smul] at e
    exact Matrix.conjTranspose_mul_self_eq_zero.mp e

include laws hvv hvac in
/-- **The copies multiply as orthogonal idempotents in the vacuum**: `m (c_i ⊗ c_j) = δ_ij k c_i`. -/
theorem copies_vac_mul (i j : Fin nc) :
    (λ_ (𝟙_ (BalObj Aw))).inv ≫ (c i ⊗ₘ c j) ≫ W.V.mul = if i = j then (W.k : ℂ) • c i else 0 := by
  have hce : ∀ i, c i ≫ W.V.e = c i := fun i =>
    hostStateVec_injective Ks.host ((hostStateVec_comp Ks.host (c i) W.V.e).trans (hvac i))
  have hr : c i ≫ stateRMul Ks.hostMul (c j) = if i = j then c i else 0 := by
    apply hostStateVec_injective Ks.host
    refine (hostStateVec_rmul Ks.host (c i) (c j)).trans ?_
    rw [copy_mul_sumVec laws hvv]
    split_ifs
    · rfl
    · unfold hostStateVec
      exact (Matrix.zero_mul _).symm
  have e2 : (λ_ (𝟙_ (BalObj Aw))).inv ≫ (c i ⊗ₘ c j) ≫ Ks.hostMul ≫ W.V.e =
      (c i ≫ stateRMul Ks.hostMul (c j)) ≫ W.V.e := by
    rw [state_rmul_eq]
    simp only [Category.assoc]
  rw [W.mul_eq, Linear.comp_smul, Linear.comp_smul, ← Category.assoc (c i ⊗ₘ c j),
    MonoidalCategory.tensorHom_comp_tensorHom, hce, hce, e2, hr]
  split_ifs
  · rw [hce]
  · rw [Limits.zero_comp, smul_zero]

include laws hv1 in
/-- **The unit of the vacuum is `k'` times the sum of the copies.** -/
theorem copies_sum_unit : W.V.unit = W.k' • ∑ i, c i := by
  rw [W.unit_eq]
  congr 1
  symm
  apply hostStateVec_injective Ks.host
  have hsum : hostStateVec Ks.host (∑ i, c i) = ∑ i, hostStateVec Ks.host (c i) := by
    show mat (BalObj.hom (∑ i, c i)) * refOne Fr = ∑ i, mat (BalObj.hom (c i)) * refOne Fr
    rw [balMat_sum, Matrix.sum_mul]
  refine hsum.trans ?_
  change _ = hostFlatUnit Ks.host
  calc ∑ i, hostStateVec Ks.host (c i) =
        ∑ i, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) * hostFlatUnit Ks.host := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [leftAction_unit_eq Ks.host laws]
    _ = hostFlatUnit Ks.host := by rw [← Matrix.sum_mul, hv1, Matrix.one_mul]

include hvac hloop in
/-- **The centre projection from the Gram of the copies**: `Z = Σ_i a_i⁻¹ c_i^* c_i`. Both sides are orthogonal
projections; the copies lie in the range of `Z`, and by the trace count the range of `Z` is spanned by the
`l(t) v_j`, which the right side fixes. -/
theorem centre_eq_gram (htr : TraceCountC W c) {a : Fin nc → ℂ}
    (hg : ∀ i j, c i ≫ (BalObj.monoidalDagger Aw).adjoint (c j) = (if i = j then a i else 0) • 𝟙 (𝟙_ (BalObj Aw)))
    (hra : ∀ i, starRingEnd ℂ (a i) = a i) (ha : ∀ i, a i ≠ 0) :
    sepMorW (BalObj.monoidalDagger Aw) W.V.mul W.V.unit W.V.self =
      ∑ i, (a i)⁻¹ • ((BalObj.monoidalDagger Aw).adjoint (c i) ≫ c i) := by
  set Z := sepMorW (BalObj.monoidalDagger Aw) W.V.mul W.V.unit W.V.self with hZdef
  obtain ⟨Cm, hCm⟩ : ∃ Cm : Fin nc → Matrix Ks.host.H.bo.bim.ι (Fin Fr.k) ℂ,
      Cm = fun i => mat (BalObj.hom (c i)) := ⟨_, rfl⟩
  obtain ⟨Zm, hZm⟩ : ∃ Zm : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ, Zm = mat (BalObj.hom Z) := ⟨_, rfl⟩
  have hCC : ∀ i j, (Cm i)ᴴ * Cm j = (if j = i then a j else 0) • (1 : Matrix (Fin Fr.k) (Fin Fr.k) ℂ) := by
    intro i j
    have e := congrArg (fun f => mat (BalObj.hom f)) (hg j i)
    simp only [bal_mat_comp, bal_mat_adjoint, balMat_smul, balMat_id] at e
    rw [hCm]
    exact e
  have hZe : W.V.e ≫ Z = Z := W.V.proj_sepMorW
  have hcF : centreF W = Zm := by
    rw [hZm]
    show mat (BalObj.hom (W.V.e ≫ Z)) = _
    rw [hZe]
  have hZh : Zmᴴ = Zm := by
    rw [hZm]
    have e := congrArg (fun f => mat (BalObj.hom f)) W.V.centre_adjoint
    exact e
  have hZidem : Zm * Zm = Zm := by
    rw [← hcF]
    exact centreF_idem W
  have hv : ∀ i, hostStateVec Ks.host (c i) = Cm i * refOne Fr := by
    intro i
    rw [hCm]
    rfl
  have hZC : ∀ i, Zm * Cm i = Cm i := by
    intro i
    have h1 : c i ≫ Z = c i := by
      apply hostStateVec_injective Ks.host
      rw [← hZe]
      exact (hostStateVec_comp Ks.host (c i) (W.V.e ≫ Z)).trans (centreF_fix W (hvac i) (hloop i))
    have e := congrArg (fun f => mat (BalObj.hom f)) h1
    rw [hZm, hCm]
    exact e
  obtain ⟨P, hPdef⟩ : ∃ P : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ,
      P = ∑ i, (a i)⁻¹ • (Cm i * (Cm i)ᴴ) := ⟨_, rfl⟩
  have hPC : ∀ j, P * Cm j = Cm j := by
    intro j
    rw [hPdef, Matrix.sum_mul, Finset.sum_eq_single j]
    · rw [Matrix.smul_mul, Matrix.mul_assoc, hCC, ite_eq_left rfl, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ (ha j), one_smul]
    · intro i _ hij
      rw [Matrix.smul_mul, Matrix.mul_assoc, hCC, ite_eq_right (Ne.symm hij), zero_smul, Matrix.mul_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hPZ : P * Zm = Zm := by
    apply mat_eq_of_mul_col
    intro w
    obtain ⟨t, ht⟩ := centre_fixed_combination hvac hloop htr (w := Zm * w)
      (by rw [hcF, ← Matrix.mul_assoc, hZidem])
    rw [Matrix.mul_assoc, ht, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have lc : Ks.host.H.bo.bim.left (t j) * Cm j =
        Cm j * ((𝟙_ (BalObj Aw)).bo.bim.left (t j) : Matrix (Fin Fr.k) (Fin Fr.k) ℂ) := by
      rw [hCm]
      exact ((BalObj.hom (c j)).left_comm (t j)).symm
    rw [hv, ← Matrix.mul_assoc (Ks.host.H.bo.bim.left (t j)), lc, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPC]
  have hZP : Zm * P = P := by
    rw [hPdef, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hZC]
  have hPh : Pᴴ = P := by
    rw [hPdef, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀]
    congr 1
    rw [show star (a i) = starRingEnd ℂ (a i) from rfl, hra]
  have key : Zm = P := calc Zm = Zmᴴ := hZh.symm
    _ = (P * Zm)ᴴ := by rw [hPZ]
    _ = Zm * P := by rw [conjTranspose_mul, hZh, hPh]
    _ = P := hZP
  have hR : mat (BalObj.hom (∑ i, (a i)⁻¹ • ((BalObj.monoidalDagger Aw).adjoint (c i) ≫ c i))) = P := by
    rw [hPdef, hCm]
    refine (balMat_sum _ _).trans ?_
    exact Finset.sum_congr rfl fun i _ => rfl
  apply balMat_ext
  rw [hR, ← key, hZm]

include laws hstd hnat hvac hloop hvv hv1 in
/-- **The Gram of the copies is `d_B k²`**: `c_i c_j^* = δ_ij d_B k²`. -/
theorem copies_gram_dB (hk : 0 < Fr.k) (hscal : ClosedScalarC Cr) (htr : TraceCountC W c)
    (hne : ∀ i, hostStateVec Ks.host (c i) ≠ 0) (i j : Fin nc) :
    c i ≫ (BalObj.monoidalDagger Aw).adjoint (c j) =
      (if i = j then (W.V.dB : ℂ) * (W.k : ℂ) ^ 2 else 0) • 𝟙 (𝟙_ (BalObj Aw)) := by
  obtain ⟨a, hg, hra, ha⟩ := copies_gram laws hstd hnat hvac hloop hvv hk hscal hne
  have hZ := centre_eq_gram hvac hloop htr hg hra ha
  have hκ : starRingEnd ℂ (W.k : ℂ) * W.k' = 1 := by rw [Complex.conj_ofReal]; exact W.k_mul
  have hk0 : (W.k : ℂ) ≠ 0 := by
    intro h; have e := W.k_mul; rw [h, zero_mul] at e; exact zero_ne_one e
  have hk' : W.k' = (W.k : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right W.k_mul
  have hdB : (W.V.dB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr W.V.dB_pos.ne'
  have hval : ∀ l, a l = (W.V.dB : ℂ) * (W.k : ℂ) ^ 2 := by
    intro l
    have e := unit_smul_inj hk (copies_cup_scalar W.V.mul W.V.unit _ (W.k : ℂ) W.k' ((W.V.dB : ℂ))⁻¹ hZ hg hra
      (copies_vac_mul laws hvac hvv) (copies_sum_unit laws hv1) hκ W.V.cup_sepMorW l)
    rw [hk'] at e
    have hal := ha l
    field_simp at e
    rw [← e]
    ring
  rw [hg]
  split_ifs with h
  · rw [hval]
  · rfl

include laws hstd hnat hvac hloop hvv hv1 in
/-- **The centre projection is `Σ_i d_B⁻¹ p_i^* p_i`** for the candidate block units `p_i = k⁻¹ c_i`. -/
theorem copyUnits_centre (hk : 0 < Fr.k) (hscal : ClosedScalarC Cr) (htr : TraceCountC W c)
    (hne : ∀ i, hostStateVec Ks.host (c i) ≠ 0) : CopyUnitsCentre W c := by
  have hg := copies_gram_dB laws hstd hnat hvac hloop hvv hv1 hk hscal htr hne
  have hk0 : (W.k : ℂ) ≠ 0 := by
    intro h; have e := W.k_mul; rw [h, zero_mul] at e; exact zero_ne_one e
  have hdB : (W.V.dB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr W.V.dB_pos.ne'
  have hne' : (W.V.dB : ℂ) * (W.k : ℂ) ^ 2 ≠ 0 := mul_ne_zero hdB (pow_ne_zero 2 hk0)
  unfold CopyUnitsCentre copyUnit
  rw [centre_eq_gram hvac hloop htr (a := fun _ => (W.V.dB : ℂ) * (W.k : ℂ) ^ 2) hg
    (fun _ => by rw [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]) (fun _ => hne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, smul_smul, map_inv₀,
    Complex.conj_ofReal]
  congr 1
  field_simp

include laws hstd hnat hvac hloop hvv hv1 in
/-- **The candidate block units have the norm `d_B`**: `p_i η_B^* = d_B` for `p_i = k⁻¹ c_i`. -/
theorem copyUnits_norm (hk : 0 < Fr.k) (hscal : ClosedScalarC Cr) (htr : TraceCountC W c)
    (hne : ∀ i, hostStateVec Ks.host (c i) ≠ 0) : CopyUnitsNorm W c := by
  have hg := copies_gram_dB laws hstd hnat hvac hloop hvv hv1 hk hscal htr hne
  have hk0 : (W.k : ℂ) ≠ 0 := by
    intro h; have e := W.k_mul; rw [h, zero_mul] at e; exact zero_ne_one e
  have hk' : W.k' = (W.k : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right W.k_mul
  intro i
  unfold copyUnit
  rw [copies_sum_unit laws hv1, Linear.smul_comp, copies_adjoint_sum hg, smul_smul, hk', map_inv₀,
    Complex.conj_ofReal]
  congr 1
  field_simp

end Cut

/-! ### At the cell -/

namespace RNatCell

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

/-- The copies of the centre at the refined cut of the cell are nonzero: the corner acts faithfully on them. -/
theorem centreCut_copy_ne (j : Fin (centreCut Yc).nc) :
    hostStateVec (centreCut Yc).Ks.host ((centreCut Yc).copy j) ≠ 0 :=
  hostStateVec_ne_of_faithful (centreCut Yc).hk fun t ht =>
    (FineCut.centreCornerAt Yc.jFineCut).summand_faithful (FineCut.readersRealizable _)
      (FineCut.summandBalanced Yc.jFineCut) j t ht

/-- **The centre projection at the refined cut of the cell** (Lemma 15.17(b), Section 15.12, Step 4):
`Z = Σ_i d_B⁻¹ p_i^* p_i` for the block units `p_i = k⁻¹ c_i`. -/
theorem centreCut_centre : CentreCutCentre Yc :=
  copyUnits_centre (centreCut Yc).hostLaws (centreCut Yc).hostStd (FineCut.centreCutCopiesAt Yc.jFineCut).hnat
    (FineCut.centreCutCopiesAt Yc.jFineCut).hvac (FineCut.centreCutCopiesAt Yc.jFineCut).hloop
    (FineCut.centreCutCopiesAt Yc.jFineCut).hvv (FineCut.centreCutCopiesAt Yc.jFineCut).hv1 (centreCut Yc).hk
    (centreCut_closedScalar (FineCut.centreCornerAt Yc.jFineCut)
      ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced Yc.jFineCut))
    ((FineCut.centreCornerAt Yc.jFineCut).summand_traceCount (FineCut.readersRealizable _)
      (FineCut.summandBalanced Yc.jFineCut))
    (centreCut_copy_ne Yc)

/-- **The norm of the block units at the refined cut of the cell** (Lemma 15.17(b), Section 15.12, Step 4):
`p_i η_B^* = d_B` for the block units `p_i = k⁻¹ c_i`. -/
theorem centreCut_norm : CentreCutNorm Yc :=
  copyUnits_norm (centreCut Yc).hostLaws (centreCut Yc).hostStd (FineCut.centreCutCopiesAt Yc.jFineCut).hnat
    (FineCut.centreCutCopiesAt Yc.jFineCut).hvac (FineCut.centreCutCopiesAt Yc.jFineCut).hloop
    (FineCut.centreCutCopiesAt Yc.jFineCut).hvv (FineCut.centreCutCopiesAt Yc.jFineCut).hv1 (centreCut Yc).hk
    (centreCut_closedScalar (FineCut.centreCornerAt Yc.jFineCut)
      ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced Yc.jFineCut))
    ((FineCut.centreCornerAt Yc.jFineCut).summand_traceCount (FineCut.readersRealizable _)
      (FineCut.summandBalanced Yc.jFineCut))
    (centreCut_copy_ne Yc)

end RNatCell

end SymPlGH.Paper.Section15
