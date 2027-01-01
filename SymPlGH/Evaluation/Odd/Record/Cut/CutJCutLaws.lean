module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCut
public import SymPlGH.Evaluation.Odd.Record.Cut.CutLoopCentre
public import SymPlGH.Evaluation.Odd.Structure.LiteralCentre
public import SymPlGH.Evaluation.Odd.Fine.CutLoopProducts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the end cuts and of the range of the comparison code (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z` and both ends of the
second one position `j`; the ordinary end cuts select the diagonal part, since multiplication on either side by a
block unit preserves loops by the two module laws. Thus on opened copies these are commuting orthogonal
projections, whose product is one actual orthogonal projection), Lemma 15.17 (the block units `p_i` of the
vacuum, orthogonal central idempotents in the centre `Z`).

* `stateLMul_comm_stateRMul`, `stateRMul_whiskerRight_mul`: left and right multiplications by states commute, and
  `(a x) b = a (x b)`;
* `statePinch`: **the pinching `x ↦ ∑_i P_i x P_i`** by a family of orthogonal idempotent states of a product; it is
  idempotent (`statePinch_idem`) and a bimodule map over its range (`statePinch_mul_left`, `statePinch_mul_right`);
* `CutVacuumCentre.EndCutUnits`: the laws of the block units used by the end cuts: orthogonal idempotents for the
  product of the vacuum summing to its unit, central, with self-adjoint multiplications, in the centre `Z`;
* `CutVacuumCentre.endCut_eq_statePinch`: the end cut is the pinching by the `ν`-normalised block units `P_i = k p_i`,
  orthogonal idempotents of the host product summing to the host unit (`normUnit_prod`, `normUnit_sum`);
* `endCut_idem`, `endCut_adjoint`, `endCut_hostProj_comm`, `endCut_loopProjH_comm`: **the end cut is a self-adjoint
  idempotent commuting with the grade projections and with the loop projection**; `endCut_mul_left`,
  `endCut_mul_right`: it is a bimodule map over its range;
* `jCutRange_idem`, `jCutRange_adjoint`, `jCutRange_uncut`: **the range `J` of the comparison code is a self-adjoint
  idempotent inside `J′`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Pinch

variable {H : C} {mul : H ⊗ H ⟶ H} (assoc : (mul ▷ H) ≫ mul = (α_ H H H).hom ≫ (H ◁ mul) ≫ mul)
include assoc

/-- **Left and right multiplications by states commute** (associativity). -/
theorem stateLMul_comm_stateRMul (x y : 𝟙_ C ⟶ H) :
    stateLMul mul x ≫ stateRMul mul y = stateRMul mul y ≫ stateLMul mul x := by
  unfold stateRMul
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, stateLMul_mul_left assoc]

/-- **The middle associativity**: `(a x) b = a (x b)`. -/
theorem stateRMul_whiskerRight_mul (x : 𝟙_ C ⟶ H) :
    (stateRMul mul x ▷ H) ≫ mul = (H ◁ stateLMul mul x) ≫ mul := by
  unfold stateRMul stateLMul
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [assoc]
  monoidal

omit assoc in
/-- The product of two states read by a left multiplication: `t ≫ L_s = m(s ⊗ t)`. -/
theorem state_stateLMul (s t : 𝟙_ C ⟶ H) : t ≫ stateLMul mul s = (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ mul := by
  unfold stateLMul
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → (𝟙_ C ⟶ H))
  (hprod : ∀ i j, P j ≫ stateLMul mul (P i) = if i = j then P i else 0)
include hprod

/-- Left multiplications by orthogonal idempotent states are orthogonal idempotents. -/
theorem statePinch_lmul_orth (i j : ι) :
    stateLMul mul (P i) ≫ stateLMul mul (P j) = if i = j then stateLMul mul (P i) else 0 := by
  rw [stateLMul_comp assoc, hprod j i]
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, stateLMul_zero]

/-- Right multiplications by orthogonal idempotent states are orthogonal idempotents. -/
theorem statePinch_rmul_orth (i j : ι) :
    stateRMul mul (P i) ≫ stateRMul mul (P j) = if i = j then stateRMul mul (P i) else 0 := by
  rw [stateRMul_comp assoc, comp_stateRMul_eq, hprod i j]
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right h, stateRMul_zero]

omit assoc hprod [DecidableEq ι] in
/-- **The pinching by a family of states**: `x ↦ ∑_i P_i x P_i`. -/
def statePinch : H ⟶ H := ∑ i, stateLMul mul (P i) ≫ stateRMul mul (P i)

/-- The terms of the pinch are orthogonal idempotents. -/
theorem statePinch_term_comp (i j : ι) :
    (stateLMul mul (P i) ≫ stateRMul mul (P i)) ≫ (stateLMul mul (P j) ≫ stateRMul mul (P j)) =
      if i = j then stateLMul mul (P i) ≫ stateRMul mul (P i) else 0 := by
  calc (stateLMul mul (P i) ≫ stateRMul mul (P i)) ≫ (stateLMul mul (P j) ≫ stateRMul mul (P j))
      = (stateLMul mul (P i) ≫ stateLMul mul (P j)) ≫ (stateRMul mul (P i) ≫ stateRMul mul (P j)) := by
        rw [Category.assoc, ← Category.assoc (stateRMul mul (P i)),
          ← stateLMul_comm_stateRMul assoc (P j) (P i)]
        simp only [Category.assoc]
    _ = _ := by
        rw [statePinch_lmul_orth assoc P hprod, statePinch_rmul_orth assoc P hprod]
        split_ifs <;> simp

/-- **The pinching is idempotent.** -/
theorem statePinch_idem : statePinch (mul := mul) P ≫ statePinch (mul := mul) P = statePinch (mul := mul) P := by
  unfold statePinch
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [statePinch_term_comp assoc P hprod, ite_eq_left rfl]
  · intro j _ hj
    rw [statePinch_term_comp assoc P hprod, ite_eq_right (Ne.symm hj)]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The pinch term at `i` followed by the left multiplication by `P j` is the pinch term at `i`
    when `i = j` and zero otherwise. -/
theorem statePinch_term_lmul (i j : ι) :
    (stateLMul mul (P i) ≫ stateRMul mul (P i)) ≫ stateLMul mul (P j) =
      if i = j then stateLMul mul (P i) ≫ stateRMul mul (P i) else 0 := by
  rw [Category.assoc, ← stateLMul_comm_stateRMul assoc (P j) (P i), ← Category.assoc,
    statePinch_lmul_orth assoc P hprod]
  split_ifs <;> simp

/-- The pinch term at `i` followed by the right multiplication by `P j` is the pinch term at `i`
    when `i = j` and zero otherwise. -/
theorem statePinch_term_rmul (i j : ι) :
    (stateLMul mul (P i) ≫ stateRMul mul (P i)) ≫ stateRMul mul (P j) =
      if i = j then stateLMul mul (P i) ≫ stateRMul mul (P i) else 0 := by
  rw [Category.assoc, statePinch_rmul_orth assoc P hprod]
  split_ifs <;> simp

/-- A map into the range of the pinching is multiplied alike on both sides by a state of the family:
`ℓ P_i = P_i ℓ P_i` read as `ℓ ≫ L_i = ℓ ≫ L_i ≫ R_i`. -/
theorem statePinch_fixed_lmul {Z : C} {ℓ : Z ⟶ H} (hℓ : ℓ ≫ statePinch (mul := mul) P = ℓ) (i : ι) :
    ℓ ≫ stateLMul mul (P i) = ℓ ≫ stateLMul mul (P i) ≫ stateRMul mul (P i) := by
  conv_lhs => rw [← hℓ]
  unfold statePinch
  rw [Category.assoc, Preadditive.sum_comp, Finset.sum_eq_single i]
  · rw [statePinch_term_lmul assoc P hprod, ite_eq_left rfl]
  · intro j _ hj
    rw [statePinch_term_lmul assoc P hprod, ite_eq_right hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- If `ℓ` is fixed by the pinch, then `ℓ` followed by right multiplication by `P i` equals `ℓ`
    followed by left and then right multiplication by `P i`. -/
theorem statePinch_fixed_rmul {Z : C} {ℓ : Z ⟶ H} (hℓ : ℓ ≫ statePinch (mul := mul) P = ℓ) (i : ι) :
    ℓ ≫ stateRMul mul (P i) = ℓ ≫ stateLMul mul (P i) ≫ stateRMul mul (P i) := by
  conv_lhs => rw [← hℓ]
  unfold statePinch
  rw [Category.assoc, Preadditive.sum_comp, Finset.sum_eq_single i]
  · rw [statePinch_term_rmul assoc P hprod, ite_eq_left rfl]
  · intro j _ hj
    rw [statePinch_term_rmul assoc P hprod, ite_eq_right hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **The pinching is a left module map over its range**: `Π(ℓ x) = ℓ Π(x)`. -/
theorem statePinch_mul_left {Z : C} {ℓ : Z ⟶ H} (hℓ : ℓ ≫ statePinch (mul := mul) P = ℓ) :
    ((ℓ ▷ H) ≫ mul) ≫ statePinch (mul := mul) P = (Z ◁ statePinch (mul := mul) P) ≫ (ℓ ▷ H) ≫ mul := by
  have key : ∀ i, (ℓ ▷ H) ≫ mul ≫ stateLMul mul (P i) ≫ stateRMul mul (P i) =
      (ℓ ▷ H) ≫ (H ◁ (stateLMul mul (P i) ≫ stateRMul mul (P i))) ≫ mul := by
    intro i
    have e1 := statePinch_fixed_lmul assoc P hprod hℓ i
    have e2 := statePinch_fixed_rmul assoc P hprod hℓ i
    calc (ℓ ▷ H) ≫ mul ≫ stateLMul mul (P i) ≫ stateRMul mul (P i)
        = ((ℓ ≫ stateLMul mul (P i)) ▷ H) ≫ (H ◁ stateRMul mul (P i)) ≫ mul := by
          rw [← reassoc_of% (stateLMul_mul_left assoc (P i)), ← stateRMul_mul_right assoc,
            ← comp_whiskerRight_assoc]
    _ = ((ℓ ≫ stateRMul mul (P i)) ▷ H) ≫ (H ◁ stateRMul mul (P i)) ≫ mul := by rw [e1, ← e2]
    _ = (ℓ ▷ H) ≫ (H ◁ stateRMul mul (P i)) ≫ (stateRMul mul (P i) ▷ H) ≫ mul := by
          rw [comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc]
    _ = (ℓ ▷ H) ≫ (H ◁ stateRMul mul (P i)) ≫ (H ◁ stateLMul mul (P i)) ≫ mul := by
          rw [stateRMul_whiskerRight_mul assoc]
    _ = _ := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← stateLMul_comm_stateRMul assoc]
  unfold statePinch
  rw [Preadditive.comp_sum, CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp]
  simp only [Category.assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key i, ← whisker_exchange_assoc]

/-- **The pinching is a right module map over its range**: `Π(x ℓ) = Π(x) ℓ`. -/
theorem statePinch_mul_right {Z : C} {ℓ : Z ⟶ H} (hℓ : ℓ ≫ statePinch (mul := mul) P = ℓ) :
    ((H ◁ ℓ) ≫ mul) ≫ statePinch (mul := mul) P = (statePinch (mul := mul) P ▷ Z) ≫ (H ◁ ℓ) ≫ mul := by
  have key : ∀ i, (H ◁ ℓ) ≫ mul ≫ stateLMul mul (P i) ≫ stateRMul mul (P i) =
      (H ◁ ℓ) ≫ ((stateLMul mul (P i) ≫ stateRMul mul (P i)) ▷ H) ≫ mul := by
    intro i
    have e1 := statePinch_fixed_lmul assoc P hprod hℓ i
    have e2 := statePinch_fixed_rmul assoc P hprod hℓ i
    calc (H ◁ ℓ) ≫ mul ≫ stateLMul mul (P i) ≫ stateRMul mul (P i)
        = (H ◁ ℓ) ≫ mul ≫ stateRMul mul (P i) ≫ stateLMul mul (P i) := by
          rw [stateLMul_comm_stateRMul assoc]
      _ = (H ◁ (ℓ ≫ stateRMul mul (P i))) ≫ (stateLMul mul (P i) ▷ H) ≫ mul := by
          rw [← reassoc_of% (stateRMul_mul_right assoc (P i)), ← stateLMul_mul_left assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (H ◁ (ℓ ≫ stateLMul mul (P i))) ≫ (stateLMul mul (P i) ▷ H) ≫ mul := by rw [e2, ← e1]
      _ = (H ◁ ℓ) ≫ (stateLMul mul (P i) ▷ H) ≫ (H ◁ stateLMul mul (P i)) ≫ mul := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
      _ = (H ◁ ℓ) ≫ (stateLMul mul (P i) ▷ H) ≫ (stateRMul mul (P i) ▷ H) ≫ mul := by
          rw [← stateRMul_whiskerRight_mul assoc]
      _ = _ := by rw [← comp_whiskerRight_assoc]
  unfold statePinch
  rw [Preadditive.comp_sum, CategoryTheory.sum_whiskerRight, Preadditive.sum_comp]
  simp only [Category.assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key i, whisker_exchange_assoc]

end Pinch

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

private theorem adjoint_leftUnitor_inv (X : C) : D.adjoint (λ_ X).inv = (λ_ X).hom :=
  SymPlGH.Tensor.Symmetry.MonoidalDagger.adjoint_leftUnitor_inv ..

private theorem adjoint_rightUnitor_inv (X : C) : D.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← D.adjoint_rightUnitor, D.adjoint_adjoint]

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

include Cr in
/-- **The adjoint of a left multiplication by a state of the host** is the left multiplication by its reflection
through the cup: `(L_s)^* = L_(s^*)`, `s^* = (s^* ⊗ 1) η m^*`. -/
theorem adjoint_stateLMul (s : 𝟙_ C ⟶ K.hostObj) :
    D.adjoint (stateLMul K.hostMul s) =
      stateLMul K.hostMul (K.hostCup ≫ (D.adjoint s ▷ K.hostObj) ≫ (λ_ K.hostObj).hom) := by
  unfold stateLMul
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, adjoint_leftUnitor_inv, Cr.adjoint_hostMul_left]
  simp only [Category.assoc, comp_whiskerRight]
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  monoidal

include Cr in
/-- **The adjoint of a right multiplication by a state of the host**: `(R_s)^* = R_(s^*)`,
`s^* = (1 ⊗ s^*) η m^*`. -/
theorem adjoint_stateRMul (s : 𝟙_ C ⟶ K.hostObj) :
    D.adjoint (stateRMul K.hostMul s) =
      stateRMul K.hostMul (K.hostCup ≫ (K.hostObj ◁ D.adjoint s) ≫ (ρ_ K.hostObj).hom) := by
  unfold stateRMul
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerLeft, adjoint_rightUnitor_inv, Cr.adjoint_hostMul_right]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]
  monoidal

end CutCrossingsCore

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The laws of the block units used by the end cuts** (Lemma 15.17): states of the host that are orthogonal
idempotents for the product of the vacuum summing to its unit, central, with self-adjoint multiplications, and in
the centre `Z` of the vacuum. -/
structure EndCutUnits (p : ι → (𝟙_ C ⟶ K.hostObj)) : Prop where
  prod : ∀ i j, p j ≫ stateLMul W.V.mul (p i) = if i = j then p i else 0
  sum : ∑ i, p i = W.V.unit
  central : ∀ i, stateLMul W.V.mul (p i) = stateRMul W.V.mul (p i)
  adj : ∀ i, D.adjoint (stateLMul W.V.mul (p i)) = stateLMul W.V.mul (p i)
  centre : ∀ i, p i ≫ sepMorW D W.V.mul W.V.unit W.V.self = p i

variable {W} {p : ι → (𝟙_ C ⟶ K.hostObj)}

namespace EndCutUnits

variable (hp : W.EndCutUnits p)
include hp

/-- The block units lie in the vacuum. -/
theorem supp (i : ι) : p i ≫ W.V.e = p i := by
  have h := hp.prod i i
  rw [ite_eq_left rfl] at h
  rw [← h, Category.assoc]
  unfold stateLMul
  simp only [Category.assoc, W.V.mul_proj]

/-- The adjoints of the positions lie in the vacuum. -/
theorem adjoint_supp (i : ι) : W.V.e ≫ D.adjoint (p i) = D.adjoint (p i) := by
  rw [← W.vac_adjoint, ← D.adjoint_comp, hp.supp]

/-- The unit of the vacuum multiplied by a block unit is the block unit. -/
theorem unit_lmul (i : ι) : W.V.unit ≫ stateLMul W.V.mul (p i) = p i := by
  rw [unit_stateLMul, W.V.mul_unit, hp.supp]

/-- **The reflection of a block unit through the cup of the host is the block unit**, on the left. -/
theorem star_left (i : ι) : K.hostCup ≫ (D.adjoint (p i) ▷ K.hostObj) ≫ (λ_ K.hostObj).hom = p i := by
  have hc : K.hostCup ≫ (W.V.e ▷ K.hostObj) = W.V.unit ≫ D.adjoint W.V.mul := by
    unfold CutStrands.hostCup
    rw [W.cup_vac_left, W.vac_cup, Category.assoc]
  have ha : D.adjoint (stateLMul W.V.mul (p i)) =
      D.adjoint W.V.mul ≫ (D.adjoint (p i) ▷ K.hostObj) ≫ (λ_ K.hostObj).hom := by
    unfold stateLMul
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, adjoint_leftUnitor_inv, Category.assoc]
  calc K.hostCup ≫ (D.adjoint (p i) ▷ K.hostObj) ≫ (λ_ K.hostObj).hom
      = (K.hostCup ≫ (W.V.e ▷ K.hostObj)) ≫ (D.adjoint (p i) ▷ K.hostObj) ≫ (λ_ K.hostObj).hom := by
        rw [Category.assoc, ← comp_whiskerRight_assoc, hp.adjoint_supp]
    _ = W.V.unit ≫ D.adjoint (stateLMul W.V.mul (p i)) := by rw [hc, ha, Category.assoc]
    _ = p i := by rw [hp.adj, hp.unit_lmul]

/-- **The reflection of a block unit through the cup of the host is the block unit**, on the right. -/
theorem star_right (i : ι) : K.hostCup ≫ (K.hostObj ◁ D.adjoint (p i)) ≫ (ρ_ K.hostObj).hom = p i := by
  have hc : K.hostCup ≫ (K.hostObj ◁ W.V.e) = W.V.unit ≫ D.adjoint W.V.mul := by
    unfold CutStrands.hostCup
    rw [W.cup_vac_right, W.vac_cup, Category.assoc]
  have ha : D.adjoint (stateRMul W.V.mul (p i)) =
      D.adjoint W.V.mul ≫ (K.hostObj ◁ D.adjoint (p i)) ≫ (ρ_ K.hostObj).hom := by
    unfold stateRMul
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerLeft, adjoint_rightUnitor_inv, Category.assoc]
  calc K.hostCup ≫ (K.hostObj ◁ D.adjoint (p i)) ≫ (ρ_ K.hostObj).hom
      = (K.hostCup ≫ (K.hostObj ◁ W.V.e)) ≫ (K.hostObj ◁ D.adjoint (p i)) ≫ (ρ_ K.hostObj).hom := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp.adjoint_supp]
    _ = W.V.unit ≫ D.adjoint (stateRMul W.V.mul (p i)) := by rw [hc, ha, Category.assoc]
    _ = p i := by rw [← hp.central, hp.adj, hp.unit_lmul]

end EndCutUnits

variable (W) (p)

/-- **The `ν`-normalised block units** `P_i = k p_i`, orthogonal idempotents of the host product. -/
def normUnit (i : ι) : 𝟙_ C ⟶ K.hostObj := (W.k : ℂ) • p i

variable {W} {p}

/-- The product of two states of the vacuum is the host product scaled by `k`. -/
theorem vac_state_lmul {s t : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ W.V.e = s) (ht : t ≫ W.V.e = t) :
    t ≫ stateLMul W.V.mul s = (W.k : ℂ) • (t ≫ stateLMul K.hostMul s) := by
  rw [state_stateLMul, state_stateLMul, W.vac_mul_eq, Linear.comp_smul, Linear.comp_smul,
    ← Category.assoc (s ⊗ₘ t), tensorHom_comp_tensorHom, hs, ht]

namespace EndCutUnits

variable (hp : W.EndCutUnits p)
include hp

/-- The normalized units lie in the vacuum. -/
theorem normUnit_supp (i : ι) : W.normUnit p i ≫ W.V.e = W.normUnit p i := by
  rw [normUnit, Linear.smul_comp, hp.supp]

/-- **The normalised block units are orthogonal idempotents of the host product.** -/
theorem normUnit_prod (i j : ι) :
    W.normUnit p j ≫ stateLMul K.hostMul (W.normUnit p i) = if i = j then W.normUnit p i else 0 := by
  have e : (W.k : ℂ) • (p j ≫ stateLMul K.hostMul (p i)) = if i = j then p i else 0 :=
    (vac_state_lmul (hp.supp i) (hp.supp j)).symm.trans (hp.prod i j)
  unfold normUnit
  rw [stateLMul_smul, Linear.comp_smul, Linear.smul_comp, e]
  split_ifs <;> simp

/-- **The normalised block units sum to the host unit.** -/
theorem normUnit_sum : ∑ i, W.normUnit p i = (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) := by
  unfold normUnit
  rw [← Finset.smul_sum, hp.sum, W.unit_eq, smul_smul, W.k_mul, one_smul]

/-- The normalised block units are fixed by the loop projection. -/
theorem normUnit_loop (i : ι) : W.normUnit p i ≫ W.whole.loopProjH = W.normUnit p i := by
  rw [← hp.normUnit_supp i, Category.assoc, W.vac_loopProjH, ← Category.assoc, hp.normUnit_supp,
    normUnit, Linear.smul_comp, hp.centre]

/-- Left multiplication by a normalized unit is self-adjoint. -/
theorem normUnit_lmul_adjoint (i : ι) :
    D.adjoint (stateLMul K.hostMul (W.normUnit p i)) = stateLMul K.hostMul (W.normUnit p i) := by
  rw [normUnit, stateLMul_smul, map_smulₛₗ, W.conj_k, Cr.adjoint_stateLMul, hp.star_left]

/-- Right multiplication by a normalized unit is self-adjoint. -/
theorem normUnit_rmul_adjoint (i : ι) :
    D.adjoint (stateRMul K.hostMul (W.normUnit p i)) = stateRMul K.hostMul (W.normUnit p i) := by
  rw [normUnit, stateRMul_smul, map_smulₛₗ, W.conj_k, Cr.adjoint_stateRMul, hp.star_right]

end EndCutUnits

variable (W) (p)

/-- **The end cut is the pinching by the normalised block units.** -/
theorem endCut_eq_statePinch : W.endCut p = statePinch (mul := K.hostMul) (W.normUnit p) := by
  unfold endCut statePinch normUnit
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stateLMul_smul, stateRMul_smul]

variable {W} {p}

namespace EndCutUnits

variable (hp : W.EndCutUnits p)
include hp

/-- **The end cut is idempotent.** -/
theorem endCut_idem : W.endCut p ≫ W.endCut p = W.endCut p := by
  rw [endCut_eq_statePinch]
  exact statePinch_idem Cr.hostMul_assoc _ hp.normUnit_prod

/-- **The end cut is self-adjoint.** -/
theorem endCut_adjoint : D.adjoint (W.endCut p) = W.endCut p := by
  rw [endCut_eq_statePinch]
  unfold statePinch
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.adjoint_comp, hp.normUnit_lmul_adjoint, hp.normUnit_rmul_adjoint,
    stateLMul_comm_stateRMul Cr.hostMul_assoc]

/-- **The end cut is a left module map over its range**: `D(ℓ x) = ℓ D(x)`. -/
theorem endCut_mul_left {Z : C} {ℓ : Z ⟶ K.hostObj} (hℓ : ℓ ≫ W.endCut p = ℓ) :
    ((ℓ ▷ K.hostObj) ≫ K.hostMul) ≫ W.endCut p = (Z ◁ W.endCut p) ≫ (ℓ ▷ K.hostObj) ≫ K.hostMul := by
  rw [endCut_eq_statePinch] at hℓ ⊢
  exact statePinch_mul_left Cr.hostMul_assoc _ hp.normUnit_prod hℓ

/-- **The end cut is a right module map over its range**: `D(x ℓ) = D(x) ℓ`. -/
theorem endCut_mul_right {Z : C} {ℓ : Z ⟶ K.hostObj} (hℓ : ℓ ≫ W.endCut p = ℓ) :
    ((K.hostObj ◁ ℓ) ≫ K.hostMul) ≫ W.endCut p = (W.endCut p ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫ K.hostMul := by
  rw [endCut_eq_statePinch] at hℓ ⊢
  exact statePinch_mul_right Cr.hostMul_assoc _ hp.normUnit_prod hℓ

/-- A left multiplication by a state of the vacuum commutes with every grade projection. -/
theorem lmul_hostProj_comm {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ W.V.e = s) (g : K.KR.ι × K.KL.ι) :
    stateLMul K.hostMul s ≫ K.hostProj g = K.hostProj g ≫ stateLMul K.hostMul s := by
  unfold stateLMul
  calc ((λ_ K.hostObj).inv ≫ (s ▷ K.hostObj) ≫ K.hostMul) ≫ K.hostProj g
      = (λ_ K.hostObj).inv ≫ (s ▷ K.hostObj) ≫ (W.V.e ▷ K.hostObj) ≫ K.hostMul ≫ K.hostProj g := by
        rw [← comp_whiskerRight_assoc, hs]; simp only [Category.assoc]
    _ = (λ_ K.hostObj).inv ≫ (s ▷ K.hostObj) ≫ (K.hostObj ◁ K.hostProj g) ≫ K.hostMul := by
        rw [W.vac_one_mul_proj, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]
        rw [← comp_whiskerRight_assoc, hs]
    _ = _ := by
        rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- Right multiplication by a vacuum state commutes with the host projections. -/
theorem rmul_hostProj_comm {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ W.V.e = s) (g : K.KR.ι × K.KL.ι) :
    stateRMul K.hostMul s ≫ K.hostProj g = K.hostProj g ≫ stateRMul K.hostMul s := by
  unfold stateRMul
  calc ((ρ_ K.hostObj).inv ≫ (K.hostObj ◁ s) ≫ K.hostMul) ≫ K.hostProj g
      = (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ s) ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul ≫ K.hostProj g := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hs]; simp only [Category.assoc]
    _ = (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ s) ≫ (K.hostProj g ▷ K.hostObj) ≫ K.hostMul := by
        rw [W.one_vac_mul_proj, MonoidalCategory.tensorHom_def']
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hs]
    _ = _ := by
        rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- **The end cut commutes with the grade projections** (the block units have grade zero). -/
theorem endCut_hostProj_comm (g : K.KR.ι × K.KL.ι) :
    W.endCut p ≫ K.hostProj g = K.hostProj g ≫ W.endCut p := by
  rw [endCut_eq_statePinch]
  unfold statePinch
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, hp.rmul_hostProj_comm (hp.normUnit_supp i), ← Category.assoc,
    hp.lmul_hostProj_comm (hp.normUnit_supp i), Category.assoc]

/-- **The end cut commutes with the loop projection of the whole host** (Lemma 15.17: multiplication on either side
by a block unit preserves loops by the two module laws). -/
theorem endCut_loopProjH_comm : W.endCut p ≫ W.whole.loopProjH = W.whole.loopProjH ≫ W.endCut p := by
  have hL : ∀ i, stateLMul K.hostMul (W.normUnit p i) ≫ W.whole.loopProjH =
      W.whole.loopProjH ≫ stateLMul K.hostMul (W.normUnit p i) := by
    intro i
    have h := W.loopProjH_mul_left (W.normUnit p i) (hp.normUnit_loop i)
    unfold stateLMul
    rw [Category.assoc, h, leftUnitor_inv_naturality_assoc]
  have hR : ∀ i, stateRMul K.hostMul (W.normUnit p i) ≫ W.whole.loopProjH =
      W.whole.loopProjH ≫ stateRMul K.hostMul (W.normUnit p i) := by
    intro i
    have hc := (W.bimodule_comp_loopProjH_eq_iff W.hostCut_id (W.normUnit p i) (Category.comp_id _)).mp
      (hp.normUnit_loop i)
    have h := W.loopProjH_mul_right (W.normUnit p i) hc
    unfold stateRMul
    rw [Category.assoc, h, rightUnitor_inv_naturality_assoc]
  rw [endCut_eq_statePinch]
  unfold statePinch
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, hR, ← Category.assoc, hL, Category.assoc]

/-- The end cuts on both letters commute with the range before the end cuts. -/
theorem endCutPair_comm : (W.endCut p ⊗ₘ W.endCut p) ≫ W.jUncutRange = W.jUncutRange ≫ (W.endCut p ⊗ₘ W.endCut p) := by
  have hT : (W.endCut p ⊗ₘ W.endCut p) ≫ K.totalZero = K.totalZero ≫ (W.endCut p ⊗ₘ W.endCut p) := by
    unfold CutStrands.totalZero
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hp.endCut_hostProj_comm, hp.endCut_hostProj_comm]
  unfold jUncutRange
  rw [← Category.assoc, tensorHom_comp_tensorHom, hp.endCut_loopProjH_comm, ← tensorHom_comp_tensorHom,
    Category.assoc, hT, Category.assoc]

/-- **The range `J` is idempotent.** -/
theorem jCutRange_idem : W.jCutRange p ≫ W.jCutRange p = W.jCutRange p := by
  unfold jCutRange
  rw [Category.assoc, ← Category.assoc W.jUncutRange, ← hp.endCutPair_comm, Category.assoc, W.jUncutRange_idem,
    ← Category.assoc, tensorHom_comp_tensorHom, hp.endCut_idem]

/-- **The range `J` is self-adjoint.** -/
theorem jCutRange_adjoint : D.adjoint (W.jCutRange p) = W.jCutRange p := by
  unfold jCutRange
  rw [D.adjoint_comp, W.jUncutRange_adjoint, adjoint_tensorHom', hp.endCut_adjoint, ← hp.endCutPair_comm]

end EndCutUnits

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
