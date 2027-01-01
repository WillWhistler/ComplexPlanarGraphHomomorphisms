module

public import SymPlGH.Paper.Section15CentreBlockUnitsInterface
public import SymPlGH.Paper.Section15GradesStab
public import SymPlGH.Evaluation.Odd.Structure.BlockUnitsCount
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJPositionUnits

/-!
# The block units of the vacuum from the copies of the centre, and the stabiliser

At a cut with a vacuum `W` (product `k (e ⊗ e) μ e`, unit `k' η`, self-passage `(e ⊗ e) c (e ⊗ e)`), let `c_i` be
states of the host, natural for both strands, in the vacuum and fixed by the loops, whose left multiplications are
orthogonal idempotents with sum `1`, passed literally by the host. With `p_i = k⁻¹ c_i`:

* `lmul_copyUnit`, `rmul_copyUnit`: the multiplications of the vacuum by `p_i` are `e L_{c_i} e` and `e R_{c_i} e`;
* `copyUnits_adj`, `copyUnits_central`, `copyUnits_selfLeft`, `copyUnits_selfRight`, `copyUnits_prod`,
  `copyUnits_sum`: the facts of block units read off the copies;
* `copyUnits_ZQ`, `copyUnits_QZQ`: `Q_i Z = Z Q_i`, and `Q_i Z Q_i = d_B⁻¹ (η Q_i)^* (η Q_i)` when
  `Z = Σ_i d_B⁻¹ p_i^* p_i`;
* `copyBlockUnits`: **complete block units of the vacuum** (`BlockUnits.ofCuts`), with `k p_i = c_i`;
* `copies_endCut_diag`: **the end cut is the diagonal cut** `x ↦ Σ_b p_b x p_b` over the block units of the
  summands (15.endcutdiag);
* `summandBlocks_gradesWithLoop_eq_stabilizer`: **the grades with a loop at a summand are the grades fixing it**.

Paper: Lemma 15.17(b), Section 15.12, Step 4 and (5a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.CopyPartition SymPlGH.Evaluation.Symmetric SymPlGH SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

/-! ### Monoidal lemmas -/

section Coherence

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {H X : C}

theorem cable_state_left' (P : H ⊗ X ⟶ X ⊗ H) (v : 𝟙_ C ⟶ H) :
    ((λ_ H).inv ▷ X) ≫ ((v ▷ H) ▷ X) ≫ liftCablePass P P =
      P ≫ (((λ_ X).inv ≫ (v ▷ X) ≫ P) ▷ H) ≫ (α_ X H H).hom := by
  simp only [liftCablePass]
  calc _ = 𝟙 _ ⊗≫ (v ▷ (H ⊗ X) ≫ H ◁ P) ⊗≫ (P ▷ H) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ P ≫ v ▷ (X ⊗ H)) ⊗≫ (P ▷ H) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

theorem literal_state_cable' (v : 𝟙_ C ⟶ H) :
    (((ρ_ X).inv ≫ (X ◁ v)) ▷ H) ≫ (α_ X H H).hom = X ◁ ((λ_ H).inv ≫ (v ▷ H)) := by
  monoidal

/-- **A state passing literally gives a left multiplication natural for the passage**, for any product natural for
the passage: if `P (v ⊗ x) = x ⊗ v`, then `P (v a ⊗ x) = (1 ⊗ v ·) P (a ⊗ x)`. -/
theorem stateLMul_natural_of_literal' {mul : H ⊗ H ⟶ H} {P : H ⊗ X ⟶ X ⊗ H}
    (hmul : (mul ▷ X) ≫ P = liftCablePass P P ≫ (X ◁ mul)) (v : 𝟙_ C ⟶ H)
    (hv : (λ_ X).inv ≫ (v ▷ X) ≫ P = (ρ_ X).inv ≫ (X ◁ v)) :
    (stateLMul mul v ▷ X) ≫ P = P ≫ (X ◁ stateLMul mul v) := by
  rw [stateLMul, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hmul,
    reassoc_of% (cable_state_left' P v), hv, reassoc_of% literal_state_cable', ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

theorem whiskerRight_tensor_eq {e f : H ⟶ H} (hfe : f ≫ e = f) (hef : e ≫ f = f) :
    (f ▷ H) ≫ (e ⊗ₘ e) = (e ⊗ₘ e) ≫ (f ▷ H) := by
  rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id, hfe, hef]

theorem whiskerLeft_tensor_eq {e f : H ⟶ H} (hfe : f ≫ e = f) (hef : e ≫ f = f) :
    (H ◁ f) ≫ (e ⊗ₘ e) = (e ⊗ₘ e) ≫ (H ◁ f) := by
  rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id, hfe, hef]

/-- **A cut `e L e` passes the restricted cable** `(e ⊗ e) c (e ⊗ e)` when `L` and `e` pass the cable. -/
theorem cut_passes_restricted {e L : H ⟶ H} {cb : H ⊗ H ⟶ H ⊗ H} (he : e ≫ e = e)
    (hL : (L ▷ H) ≫ cb = cb ≫ (H ◁ L)) (hE : (e ▷ H) ≫ cb = cb ≫ (H ◁ e)) :
    ((e ≫ L ≫ e) ▷ H) ≫ ((e ⊗ₘ e) ≫ cb ≫ (e ⊗ₘ e)) =
      ((e ⊗ₘ e) ≫ cb ≫ (e ⊗ₘ e)) ≫ (H ◁ (e ≫ L ≫ e)) := by
  have hfe : (e ≫ L ≫ e) ≫ e = e ≫ L ≫ e := by simp only [Category.assoc, he]
  have hef : e ≫ e ≫ L ≫ e = e ≫ L ≫ e := by rw [← Category.assoc, he]
  have h1 : ((e ≫ L ≫ e) ▷ H) ≫ cb = cb ≫ (H ◁ (e ≫ L ≫ e)) := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hE, reassoc_of% hL, reassoc_of% hE]
  rw [← Category.assoc, whiskerRight_tensor_eq hfe hef, Category.assoc, reassoc_of% h1,
    whiskerLeft_tensor_eq hfe hef, Category.assoc, Category.assoc]

/-- **A passage that passes a cut on the left passes it on the right**, for an involutive passage on the range. -/
theorem self_right_of_left {S : H ⊗ H ⟶ H ⊗ H} {e Q : H ⟶ H} (hSS : S ≫ S = e ⊗ₘ e)
    (hSl : S ≫ (H ◁ e) = S) (hrS : (e ▷ H) ≫ S = S) (hQe : Q ≫ e = Q) (heQ : e ≫ Q = Q)
    (hsl : (Q ▷ H) ≫ S = S ≫ (H ◁ Q)) : (H ◁ Q) ≫ S = S ≫ (Q ▷ H) := by
  have tw2 : (Q ▷ H) ≫ (e ⊗ₘ e) = Q ⊗ₘ e := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, hQe]
  have tw1 : (e ⊗ₘ e) ≫ (H ◁ Q) = e ⊗ₘ Q := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, heQ]
  have h1 : S ≫ (Q ▷ H) ≫ S ≫ S = S ≫ (Q ▷ H) := by
    rw [hSS, tw2, MonoidalCategory.tensorHom_def', ← Category.assoc, hSl]
  have h2 : S ≫ (Q ▷ H) ≫ S ≫ S = (H ◁ Q) ≫ S := by
    rw [reassoc_of% hsl, ← Category.assoc S S, hSS, ← Category.assoc, tw1, MonoidalCategory.tensorHom_def',
      Category.assoc, hrS]
  rw [← h2, h1]

end Coherence

/-! ### The multiplications of the vacuum by a scaled state -/

section Vacuum

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}
  {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

theorem CutVacuumCentre.k_ne_zero : (W.k : ℂ) ≠ 0 := fun h0 => by
  have h1 := W.k_mul
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- **The left multiplication of the vacuum by `k⁻¹ s`** is `e L_s e`, for a state `s` of the vacuum. -/
theorem lmul_copyUnit {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ W.V.e = s) :
    stateLMul W.V.mul (((W.k : ℂ))⁻¹ • s) = W.V.e ≫ stateLMul K.hostMul s ≫ W.V.e := by
  have hk := W.k_ne_zero
  unfold stateLMul
  rw [W.mul_eq]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
    mul_inv_cancel₀ hk, one_smul, Category.assoc]
  have h0 : (s ▷ K.hostObj) ≫ (W.V.e ⊗ₘ W.V.e) = (s ≫ W.V.e) ⊗ₘ W.V.e := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h1 : (s ▷ K.hostObj) ≫ (W.V.e ⊗ₘ W.V.e) = (𝟙_ C ◁ W.V.e) ≫ (s ▷ K.hostObj) := by
    rw [h0, hs, MonoidalCategory.tensorHom_def']
  rw [reassoc_of% h1, ← MonoidalCategory.leftUnitor_inv_naturality_assoc]

/-- **The right multiplication of the vacuum by `k⁻¹ s`** is `e R_s e`, for a state `s` of the vacuum. -/
theorem rmul_copyUnit {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ W.V.e = s) :
    stateRMul W.V.mul (((W.k : ℂ))⁻¹ • s) = W.V.e ≫ stateRMul K.hostMul s ≫ W.V.e := by
  have hk := W.k_ne_zero
  unfold stateRMul
  rw [W.mul_eq]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
    mul_inv_cancel₀ hk, one_smul, Category.assoc]
  have h0 : (K.hostObj ◁ s) ≫ (W.V.e ⊗ₘ W.V.e) = W.V.e ⊗ₘ (s ≫ W.V.e) := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h1 : (K.hostObj ◁ s) ≫ (W.V.e ⊗ₘ W.V.e) = (W.V.e ▷ 𝟙_ C) ≫ (K.hostObj ◁ s) := by
    rw [h0, hs, MonoidalCategory.tensorHom_def]
  rw [reassoc_of% h1, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]

end Vacuum

/-! ### The diagonal cut, read flat -/

theorem leftAction_diag_sum {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {u : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m u 1) {ι : Type} [Fintype ι] (w : ι → Matrix X Unit ℂ)
    (v : Matrix X Unit ℂ) :
    frobeniusLeftAction m ((∑ a, frobRight m (w a) * frobeniusLeftAction m (w a)) * v) =
      ∑ a, frobeniusLeftAction m (w a) * frobeniusLeftAction m v * frobeniusLeftAction m (w a) := by
  rw [Matrix.sum_mul, SymPlGH.Evaluation.Odd.Fine.leftAction_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_assoc, ← leftAction_mul_eq_frobRight_mul, leftAction_leftAction laws, leftAction_leftAction laws]

/-! ### The copies at a cut of the balanced word category -/

section Copies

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
  (hpass : ∀ i, (λ_ Ks.hostObj).inv ≫ (c i ▷ Ks.hostObj) ≫ Cr.hostCable =
    (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ c i))

theorem hostStateVec_zero' :
    hostStateVec Ks.host (0 : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj) = 0 := by
  unfold hostStateVec
  show mat (BalObj.hom (0 : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj)) * refOne Fr = 0
  rw [show mat (BalObj.hom (0 : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj)) = 0 from rfl]
  exact Matrix.zero_mul _

theorem hostStateVec_smul' (a : ℂ) (s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj) :
    hostStateVec Ks.host (a • s) = a • hostStateVec Ks.host s := by
  unfold hostStateVec
  show mat (BalObj.hom (a • s)) * refOne Fr = a • (mat (BalObj.hom s) * refOne Fr)
  rw [show mat (BalObj.hom (a • s)) = a • mat (BalObj.hom s) from rfl]
  exact Matrix.smul_mul _ _ _

theorem hostStateVec_sum' (s : Fin nc → (𝟙_ (BalObj Aw) ⟶ Ks.hostObj)) :
    hostStateVec Ks.host (∑ i, s i) = ∑ i, hostStateVec Ks.host (s i) := by
  show mat (BalObj.hom (∑ i, s i)) * refOne Fr = ∑ i, mat (BalObj.hom (s i)) * refOne Fr
  rw [show mat (BalObj.hom (∑ i, s i)) = ∑ i, mat (BalObj.hom (s i)) from mat_bal_finsum _ _]
  exact Matrix.sum_mul _ _ _

theorem hostStateVec_comp' (s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj) (f : Ks.hostObj ⟶ Ks.hostObj) :
    hostStateVec Ks.host (s ≫ f) =
      (mat (BalObj.hom f) : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) * hostStateVec Ks.host s :=
  hostStateVec_comp Ks.host s f

include hvac in
theorem copy_vac (i : Fin nc) : c i ≫ W.V.e = c i :=
  hostStateVec_injective Ks.host ((hostStateVec_comp Ks.host _ _).trans (hvac i))

include hloop in
theorem copy_whole (i : Fin nc) : c i ≫ W.whole.loopProjH = c i :=
  hostStateVec_injective Ks.host ((hostStateVec_comp Ks.host _ _).trans (hloop i))

include hvac hloop in
theorem copy_piece (i : Fin nc) : c i ≫ (W.piece 0).loopProjH = c i := by
  rw [W.piece_loopProjH_eq', ← Category.assoc, copy_whole W hloop i, ← W.e_proj_zero, copy_vac W hvac i]

include W laws hvv in
theorem copy_mul (i j : Fin nc) :
    c j ≫ stateLMul Ks.hostMul (c i) = if i = j then c i else 0 := by
  apply hostStateVec_injective Ks.host
  refine (hostStateVec_comp' _ _).trans ?_
  rw [mat_stateLMul_eq W, ← leftAction_unit_eq Ks.host laws (hostStateVec Ks.host (c j)),
    ← Matrix.mul_assoc, hvv i j]
  split_ifs with h
  · exact leftAction_unit_eq Ks.host laws _
  · rw [Matrix.zero_mul, hostStateVec_zero']

include laws hv1 in
theorem copy_sum : ∑ i, c i = Ks.host.unit := by
  apply hostStateVec_injective Ks.host
  refine (hostStateVec_sum' (Ks := Ks) c).trans ?_
  calc ∑ i, hostStateVec Ks.host (c i)
      = ∑ i, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) * hostFlatUnit Ks.host :=
        Finset.sum_congr rfl fun i _ => (leftAction_unit_eq Ks.host laws _).symm
    _ = hostFlatUnit Ks.host := by rw [← Matrix.sum_mul, hv1, Matrix.one_mul]

include laws hstd hnat hvac hloop hvv in
theorem copy_adj (i : Fin nc) :
    (BalObj.monoidalDagger Aw).adjoint (stateLMul Ks.hostMul (c i)) = stateLMul Ks.hostMul (c i) := by
  apply mat_injective
  change mat (BalObj.hom ((BalObj.monoidalDagger Aw).adjoint (stateLMul Ks.hostMul (c i)))) =
    mat (BalObj.hom (stateLMul Ks.hostMul (c i)))
  rw [bal_mat_adjoint, mat_stateLMul_eq W]
  exact (hostMatchingCut Ks.host laws hstd).herm_of_central_idem (copies_central laws hstd hnat hvac hloop i)
    (by have h := hvv i i; rw [ite_eq_left rfl] at h; exact h)

/-! #### The facts of the block units -/

include hvac in
theorem copyUnits_supp (i : Fin nc) : copyUnit W c i ≫ W.V.e = copyUnit W c i := by
  unfold copyUnit
  rw [Linear.smul_comp, copy_vac W hvac i]

include laws hv1 in
theorem copyUnits_sum : ∑ i, copyUnit W c i = W.V.unit := by
  unfold copyUnit
  rw [← Finset.smul_sum, copy_sum laws hv1, W.unit_eq, (eq_inv_of_mul_eq_one_right W.k_mul).symm]
  rfl

include laws hvac hvv in
theorem copyUnits_prod (i j : Fin nc) :
    copyUnit W c j ≫ stateLMul W.V.mul (copyUnit W c i) = if i = j then copyUnit W c i else 0 := by
  unfold copyUnit
  rw [lmul_copyUnit W (copy_vac W hvac i), Linear.smul_comp, ← Category.assoc, copy_vac W hvac j,
    ← Category.assoc, copy_mul W laws hvv i j]
  split_ifs with h
  · rw [copy_vac W hvac i]
  · rw [Limits.zero_comp, smul_zero]

include hnat hvac hloop in
theorem copyUnits_central (i : Fin nc) :
    stateLMul W.V.mul (copyUnit W c i) = stateRMul W.V.mul (copyUnit W c i) := by
  unfold copyUnit
  rw [lmul_copyUnit W (copy_vac W hvac i), rmul_copyUnit W (copy_vac W hvac i), ← Category.assoc,
    vac_lmul_eq_rmul W (hnat i) (copy_whole W hloop i), Category.assoc]

include laws hstd hnat hvac hloop hvv in
theorem copyUnits_adj : CopyUnitsAdj W c := fun i => by
  unfold copyUnit
  rw [lmul_copyUnit W (copy_vac W hvac i)]
  simp only [(BalObj.monoidalDagger Aw).adjoint_comp, W.vac_adjoint, copy_adj W laws hstd hnat hvac hloop hvv i,
    Category.assoc]

include hvac hpass in
theorem copyUnits_selfLeft (i : Fin nc) :
    (stateLMul W.V.mul (copyUnit W c i) ▷ Ks.hostObj) ≫ W.V.self =
      W.V.self ≫ (Ks.hostObj ◁ stateLMul W.V.mul (copyUnit W c i)) := by
  unfold copyUnit
  rw [lmul_copyUnit W (copy_vac W hvac i), W.self_eq]
  refine cut_passes_restricted W.vac_idem ?_ W.cable_passing_vac
  refine stateLMul_natural_of_literal' ?_ (c i) (hpass i)
  rw [Cr.hostCable_passing_mul]
  unfold liftCablePass
  simp only [Category.assoc]

include hvac hpass in
theorem copyUnits_selfRight (i : Fin nc) :
    (Ks.hostObj ◁ stateLMul W.V.mul (copyUnit W c i)) ≫ W.V.self =
      W.V.self ≫ (stateLMul W.V.mul (copyUnit W c i) ▷ Ks.hostObj) := by
  have hQ : stateLMul W.V.mul (copyUnit W c i) = W.V.e ≫ stateLMul Ks.hostMul (c i) ≫ W.V.e :=
    lmul_copyUnit W (copy_vac W hvac i)
  refine self_right_of_left W.V.self_self W.V.self_whiskerLeft W.V.whiskerRight_self ?_ ?_
    (copyUnits_selfLeft W hvac hpass i)
  · rw [hQ]; simp only [Category.assoc, W.vac_idem]
  · rw [hQ, ← Category.assoc, W.vac_idem]

include hnat hvac hloop hpass in
theorem copyUnits_ZQ : CopyUnitsZQ W c := fun i =>
  RangeCentre.stateLMul_sepMorW_comm_of_central (copyUnits_central W hnat hvac hloop i)
    (copyUnits_selfRight W hvac hpass i)

include laws hstd hnat hvac hloop hvv in
theorem copyUnits_QZQ (hZ : CopyUnitsCentre W c) : CopyUnitsQZQ W c := fun i => by
  have hprod := copyUnits_prod W laws hvac hvv
  have hadj := copyUnits_adj W laws hstd hnat hvac hloop hvv
  rw [W.V.unit_stateLMul_of_supp (copyUnits_supp W hvac i), hZ, Preadditive.sum_comp, Preadditive.comp_sum,
    Finset.sum_eq_single i]
  · rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, hprod i i, ite_eq_left rfl, ← Category.assoc,
      RangeCentre.stateLMul_adjoint_of_orth (copyUnit W c) hprod hadj i i, ite_eq_left rfl]
  · intro j _ hj
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, hprod i j, ite_eq_right (Ne.symm hj),
      Limits.comp_zero, Limits.comp_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **The block units of the vacuum from the copies** (Lemma 15.17(b), Step 4): `p_i = k⁻¹ c_i`, with the norm and
the centre projection `Z = Σ_i d_B⁻¹ p_i^* p_i`. -/
def copyBlockUnits (hN : CopyUnitsNorm W c) (hZ : CopyUnitsCentre W c) :
    W.V.BlockUnits (Fin nc) (𝟙 (𝟙_ (BalObj Aw))) :=
  RangeCentre.BlockUnits.ofCuts (copyUnit W c) (copyUnits_supp W hvac) (copyUnits_sum W laws hv1)
    (copyUnits_prod W laws hvac hvv) (copyUnits_central W hnat hvac hloop)
    (copyUnits_adj W laws hstd hnat hvac hloop hvv) (copyUnits_selfLeft W hvac hpass)
    (copyUnits_selfRight W hvac hpass) hN (copyUnits_ZQ W hnat hvac hloop hpass)
    (copyUnits_QZQ W laws hstd hnat hvac hloop hvv hZ)

theorem copyBlockUnits_complete (hN : CopyUnitsNorm W c) (hZ : CopyUnitsCentre W c) :
    (copyBlockUnits W laws hstd hnat hvac hloop hvv hv1 hpass hN hZ).Complete :=
  RangeCentre.BlockUnits.ofCuts_complete _ _ _ _ _ _ _ _ _ _ _

theorem copyBlockUnits_p (hN : CopyUnitsNorm W c) (hZ : CopyUnitsCentre W c) (i : Fin nc) :
    (copyBlockUnits W laws hstd hnat hvac hloop hvv hv1 hpass hN hZ).p i = copyUnit W c i := rfl

/-- The position state of the block unit `p_i` is the copy `c_i`. -/
theorem copyBlockUnits_posState (hN : CopyUnitsNorm W c) (hZ : CopyUnitsCentre W c) (i : Fin nc) :
    W.posState (copyBlockUnits W laws hstd hnat hvac hloop hvv hv1 hpass hN hZ) i = c i := by
  unfold CutVacuumCentre.posState
  rw [copyBlockUnits_p, copyUnits_supp W hvac i]
  unfold copyUnit
  rw [smul_smul, mul_inv_cancel₀ W.k_ne_zero, one_smul]

theorem vecCol_scaledStateVec' (s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj) :
    vecCol (scaledStateVec W s) = (W.k : ℂ) • hostStateVec Ks.host s := by
  ext i u
  simp only [vecCol, scaledStateVec, Matrix.of_apply, Pi.smul_apply, hostStateVec,
    Matrix.mulVec, dotProduct, unitVec, smul_eq_mul]
  show _ = (W.k : ℂ) * (mat (BalObj.hom s) * refOne Fr) i u
  simp only [Matrix.mul_apply, refOne, Matrix.of_apply]

theorem vecCol_scaled_copyUnit (i : Fin nc) :
    vecCol (scaledStateVec W (copyUnit W c i)) = hostStateVec Ks.host (c i) := by
  unfold copyUnit
  rw [vecCol_scaledStateVec', hostStateVec_smul', smul_smul, mul_inv_cancel₀ W.k_ne_zero, one_smul]

include laws hstd hnat hvac hloop hvv hv1 hpass in
/-- **The end cut by the copies, read flat** (15.endcutdiag): `x ↦ Σ_i c_i x c_i` on the left multiplications. -/
theorem copies_endCut_flat (hN : CopyUnitsNorm W c) (hZ : CopyUnitsCentre W c)
    (v : Matrix Ks.host.H.bo.bim.ι Unit ℂ) :
    frobeniusLeftAction (hostFlatMul Ks.host) (endCutFlat W * v) =
      ∑ i, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) *
        frobeniusLeftAction (hostFlatMul Ks.host) v *
          frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) := by
  have hlaws := hostFlat_laws Ks.host laws
  have hU := copyBlockUnits_complete W laws hstd hnat hvac hloop hvv hv1 hpass hN hZ
  have hlit : ∀ i, (λ_ Ks.hostObj).inv ≫
      (W.posState (copyBlockUnits W laws hstd hnat hvac hloop hvv hv1 hpass hN hZ) i ▷ Ks.hostObj) ≫
        Cr.hostCable =
      (ρ_ Ks.hostObj).inv ≫
        (Ks.hostObj ◁ W.posState (copyBlockUnits W laws hstd hnat hvac hloop hvv hv1 hpass hN hZ) i) := fun i => by
    rw [copyBlockUnits_posState]
    exact hpass i
  have hE := endCutPass_flat_eq_diag W hU hlit
  have hE' : endCutFlat W = ∑ i, frobRight (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) *
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) := by
    unfold endCutFlat
    rw [hE]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [copyBlockUnits_p]
    erw [vecCol_scaled_copyUnit]
  rw [hE']
  exact leftAction_diag_sum hlaws _ v

end Copies

/-! ### The sum over the nonzero copies -/

theorem CentralBlocks.sum_nonzeroCopy_fun {A : MatchingCutAlgebra} {n : ℕ} (c : Fin n → Matrix A.ι A.ι ℂ)
    {M : Type} [AddCommMonoid M] (f : Matrix A.ι A.ι ℂ → M) (hf : f 0 = 0) :
    ∑ a, f (CentralBlocks.nonzeroCopy c a) = ∑ i, f (c i) := by
  classical
  rw [show ∑ a, f (CentralBlocks.nonzeroCopy c a) = ∑ x : CentralBlocks.NonzeroCopy c, f (c x.1) from
    Fintype.sum_equiv (Fintype.equivFin (CentralBlocks.NonzeroCopy c)).symm _ _ fun _ => rfl]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => c i ≠ 0) (fun i => by simp) (fun i => f (c i))]
  refine Finset.sum_filter_of_ne fun i _ hi h0 => hi ?_
  rw [h0, hf]

/-! ### The grades with a loop at a summand are its stabiliser -/

section Stabilizer

attribute [local instance] StrandComponent.positionGroup

variable {Kk : Type} [Ring Kk] [Algebra ℂ Kk] [StarRing Kk] {Fr : RefFrobenius Kk} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} {W : CutVacuumCentre Cr} (laws : Ks.host.FrobeniusLaws) (hstd : Ks.host.FlatStandard)
  {nc : ℕ} {c : Fin nc → (𝟙_ (BalObj Aw) ⟶ Ks.hostObj)}
  (hnat : ∀ i, NaturalStateC Cr (c i))
  (hvac : ∀ i, vacF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hloop : ∀ i, loopF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hvv : ∀ i j, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) *
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) =
    if i = j then frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) else 0)
  (hv1 : ∑ i, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) = 1)
  (hscal : ClosedScalarC Cr) (hlines : CentreLinesC W c)
  (hpass : ∀ i, (λ_ Ks.hostObj).inv ≫ (c i ▷ Ks.hostObj) ≫ Cr.hostCable =
    (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ c i))
  (hN : CopyUnitsNorm W c) (hZ : CopyUnitsCentre W c)

include hpass hN hZ in
/-- **The end cut is the diagonal cut over the block units of the summands** (15.endcutdiag): for every vector
`v`, `L(D v) = Σ_b p_b L(v) p_b`. -/
theorem summandBlocks_endCut_diag (v : Matrix Ks.host.H.bo.bim.ι Unit ℂ) :
    (frobeniusLeftAction (hostFlatMul Ks.host) (endCutFlat W * v) :
        Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) =
      ∑ b, (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).p b *
        (frobeniusLeftAction (hostFlatMul Ks.host) v :
          Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) *
        (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).p b := by
  refine (copies_endCut_flat W laws hstd hnat hvac hloop hvv hv1 hpass hN hZ v).trans ?_
  exact (CentralBlocks.sum_nonzeroCopy_fun
    (A := hostMatchingCut Ks.host laws hstd)
    (fun i => (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ))
    (fun x : Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ =>
      x * (frobeniusLeftAction (hostFlatMul Ks.host) v :
        Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) * x)
    (by simp only [Matrix.zero_mul])).symm

include hpass hN hZ in
/-- **Every grade fixing a summand has a loop there** (Lemma 15.17(b), Step 4). -/
theorem summandBlocks_loopSpace_ne_bot (a : Fin (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).r)
    {g : Ks.KR.ι × Ks.KL.ι} (hg : (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).move g a = a) :
    LoopSystem.loopSpace (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines)
      (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥ := by
  obtain ⟨i, hi, -⟩ := summandBlocks_p laws hstd hnat hvac hloop hvv hv1 hscal hlines a
  exact loopSpace_ne_bot_of_move W laws hstd _ (summandBlocks_mem_loop laws hstd hnat hvac hloop hvv hv1 hscal hlines)
    hi (hnat i) (copy_piece W hvac hloop i) (hpass i)
    (summandBlocks_endCut_diag laws hstd hnat hvac hloop hvv hv1 hscal hlines hpass hN hZ) hg

include hpass hN hZ in
/-- **The grades with a loop at a summand are the grades fixing it** (Lemma 15.17(b)): `Γ_a = Stab(a)`. -/
theorem summandBlocks_gradesWithLoop_eq_stabilizer
    (hblock : ∀ a, (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).p a ∈
      hostLoopAlgebra W.hostLoopProj laws hstd)
    (hfull : FullLoops (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines)
      (hostLoopAlgebra W.hostLoopProj laws hstd))
    (a : Fin (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).r) :
    gradesWithLoopFull hblock hfull a = summandStabilizer (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines) a :=
  gradesWithLoopFull_eq_stabilizer hblock hfull fun _ hg =>
    summandBlocks_loopSpace_ne_bot laws hstd hnat hvac hloop hvv hv1 hscal hlines hpass hN hZ a hg

end Stabilizer

end SymPlGH.Paper.Section15
