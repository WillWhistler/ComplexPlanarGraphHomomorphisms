module

public import SymPlGH.Paper.Section17GradingGroupCupGrades
public import SymPlGH.Evaluation.Symmetric.GradeClosureCount
public import SymPlGH.Evaluation.Symmetric.CodeOpenedPass
public import SymPlGH.Evaluation.Structural.OpenedFiniteType
public import SymPlGH.Evaluation.Structural.OpenedFusionTable

/-!
# Lemma 17.15(a), eq. (17.grade-zero): the part of total grade zero of two colour wires is `1 ⊗ 𝓔`

The display `Σ_γ P̂⁽¹⁾_γ P̂⁽²⁾_{-γ} = 1 ⊗ 𝓔` of Lemma 17.15(a), on a unit component of the first opening of a code.

* `quarterTurn ω ε F`: the quarter turn of a map `F` of two wires, its first input bent up to the left by the cup `ω` and its
  second output bent down to the right by the cap `ε`; it is linear (`quarterTurn_sum`, `quarterTurn_smul`), and on a map through the
  unit it is the tensor of the two bent halves (`quarterTurn_comp`). For maps `P_a` that slide around the cup to their
  inverse label, the rotation of `Σ_a c ((P_a ⊗ 1) ε)(ω (P_a ⊗ 1))` is `c Σ_a P_{a⁻¹} ⊗ P_a` (`quarterTurn_rankOne_sum`).
* On a unit component, the inclusion of the code range followed by its projection is the sum over the opened points
  `q_p` of `u_p† u_p` with `u_p = q_p T = d^{-1/2} ω (P̂_p ⊗ 1)` (`codeProj_eq_sum_points`, `codePoint_codeIncl`).
* So `Σ_γ P̂_γ ⊗ P̂_{γ⁻¹} = d · quarterTurn(P_K)`, the quarter turn of the code projection `P_K` of the pair, read on the
  component (`sum_grade_tensor_inv_eq_quarterTurn`); this map of ranges is `𝓔` (its matrix is computed on the lift in
  `Section17GradingGroupGradeZeroLift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.GradeZero

open CategoryTheory MonoidalCategory

universe u v w

section Rotation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}
  (ω : 𝟙_ C ⟶ X ⊗ X) (ε : X ⊗ X ⟶ 𝟙_ C)

/-- **The quarter turn of a map of two wires**: the first input is bent up to the left by the cup `ω`, the second
output down to the right by the cap `ε`. -/
def quarterTurn (F : X ⊗ X ⟶ X ⊗ X) : X ⊗ X ⟶ X ⊗ X :=
  (λ_ (X ⊗ X)).inv ≫ (ω ▷ (X ⊗ X)) ≫ (α_ X X (X ⊗ X)).hom ≫ (X ◁ (α_ X X X).inv) ≫
    (X ◁ (F ▷ X)) ≫ (X ◁ (α_ X X X).hom) ≫ (α_ X X (X ⊗ X)).inv ≫ ((X ⊗ X) ◁ ε) ≫ (ρ_ (X ⊗ X)).hom

/-- A map of two wires to the unit, its first input bent up to the left by the cup. -/
def quarterBendIn (A : X ⊗ X ⟶ 𝟙_ C) : X ⟶ X :=
  (λ_ X).inv ≫ (ω ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ A) ≫ (ρ_ X).hom

/-- A map from the unit to two wires, its second output bent down to the right by the cap. -/
def quarterBendOut (B : 𝟙_ C ⟶ X ⊗ X) : X ⟶ X :=
  (λ_ X).inv ≫ (B ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ ε) ≫ (ρ_ X).hom

/-- The quarter turn of a map through the unit is the tensor of its two bent halves. -/
theorem quarterTurn_comp (A : X ⊗ X ⟶ 𝟙_ C) (B : 𝟙_ C ⟶ X ⊗ X) :
    quarterTurn ω ε (A ≫ B) = quarterBendIn ω A ⊗ₘ quarterBendOut ε B := by
  unfold quarterTurn quarterBendIn quarterBendOut
  rw [MonoidalCategory.tensorHom_def]
  monoidal

theorem quarterBendIn_cap (P : X ⟶ X) : quarterBendIn ω ((P ▷ X) ≫ ε) = quarterBendOut ε (ω ≫ (X ◁ P)) := by
  unfold quarterBendIn quarterBendOut
  monoidal

/-- By the snake identity, the cup followed by `P` on its first leg, bent down, is `P`. -/
theorem quarterBendOut_cup (snake : ω ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv) (P : X ⟶ X) :
    quarterBendOut ε (ω ≫ (P ▷ X)) = P := by
  unfold quarterBendOut
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality, reassoc_of% snake]
  simp

variable [Preadditive C] [MonoidalPreadditive C]

theorem quarterTurn_sum {J : Type w} (s : Finset J) (F : J → (X ⊗ X ⟶ X ⊗ X)) :
    quarterTurn ω ε (∑ j ∈ s, F j) = ∑ j ∈ s, quarterTurn ω ε (F j) := by
  unfold quarterTurn
  rw [sum_whiskerRight, whiskerLeft_sum]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]

variable [Linear ℂ C] [MonoidalLinear ℂ C]

theorem quarterTurn_smul (c : ℂ) (F : X ⊗ X ⟶ X ⊗ X) : quarterTurn ω ε (c • F) = c • quarterTurn ω ε F := by
  unfold quarterTurn
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    Linear.smul_comp]

/-- **The quarter turn of a sum of rank-one maps of the cup**: if each `P_a` slides around the cup to `P_{a⁻¹}`,
the rotation of `Σ_a c ((P_a ⊗ 1) ε)(ω (P_a ⊗ 1))` is `c Σ_a P_{a⁻¹} ⊗ P_a`. -/
theorem quarterTurn_rankOne_sum {Γ : Type w} [Group Γ] [Fintype Γ] (P : Γ → (X ⟶ X))
    (snake : ω ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv)
    (cup : ∀ a, ω ≫ (P a ▷ X) = ω ≫ (X ◁ P a⁻¹)) (c : ℂ) :
    quarterTurn ω ε (∑ a, c • (((P a ▷ X) ≫ ε) ≫ (ω ≫ (P a ▷ X)))) = c • ∑ a, (P a⁻¹ ⊗ₘ P a) := by
  rw [quarterTurn_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [quarterTurn_smul, quarterTurn_comp, quarterBendIn_cap, quarterBendOut_cup ω ε snake]
  have h := cup a⁻¹
  rw [inv_inv] at h
  rw [← h, quarterBendOut_cup ω ε snake]

omit [Preadditive C] [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C] in
/-- A point of `R` followed by the bend of a reading `R ⊗ X → X` by the cup is the cup followed by the reading
pinned at the point. -/
theorem point_bend {R : C} (q : 𝟙_ C ⟶ R) (r : R ⊗ X ⟶ X) :
    q ≫ (ρ_ R).inv ≫ (R ◁ ω) ≫ (α_ R X X).inv ≫ (r ▷ X) = ω ≫ (((λ_ X).inv ≫ (q ▷ X) ≫ r) ▷ X) := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp only [comp_whiskerRight]
  monoidal

end Rotation

section Component

open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.Evaluation SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

local instance gzInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
local instance gzInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
local instance gzInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
local instance gzInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- The native cup of the strand on the component. -/
def strandCupC : 𝟙_ (K.Component χ) ⟶ K.strandC χ ⊗ K.strandC χ := K.inC χ (strandCup Φ)

/-- The native cap of the strand on the component. -/
def strandCapC : K.strandC χ ⊗ K.strandC χ ⟶ 𝟙_ (K.Component χ) := K.inC χ (strandCap Φ)

/-- A map of ranges of two strands on the component. -/
def pairC (F : Φ.strandRange ⊗ Φ.strandRange ⟶ Φ.strandRange ⊗ Φ.strandRange) :
    K.strandC χ ⊗ K.strandC χ ⟶ K.strandC χ ⊗ K.strandC χ := K.inC χ F

/-- The inclusion of the code range at an opened point, `u_p = q_p T`. -/
def codeVecC (p : K.Point) : 𝟙_ (K.Component χ) ⟶ K.strandC χ ⊗ K.strandC χ := K.codePointC χ p ≫ K.codeInclC χ

/-- The quarter turn commutes with the reading of maps of ranges on the component. -/
theorem pairC_quarterTurn (F : Φ.strandRange ⊗ Φ.strandRange ⟶ Φ.strandRange ⊗ Φ.strandRange) :
    pairC K χ (quarterTurn (strandCup Φ) (strandCap Φ) F) = quarterTurn (strandCupC K χ) (strandCapC K χ) (pairC K χ F) := by
  unfold quarterTurn pairC strandCupC strandCapC
  simp only [inC_comp, inC_whiskerLeft, inC_whiskerRight]
  rfl

theorem strandCupC_snake : strandCupC K χ ▷ K.strandC χ ≫ (α_ _ _ _).hom ≫ K.strandC χ ◁ strandCapC K χ = (λ_ _).hom ≫ (ρ_ _).inv := by
  have h := congrArg (K.inComponent χ) (strandCup_snake_left (Φ := Φ))
  rw [inComponent_map_comp, inComponent_map_comp, inComponent_map_comp, inComponent_whiskerLeft,
    inComponent_whiskerRight] at h
  exact h

theorem strandCupC_adjoint (hcap : Φ.rangeDagger.adjoint (strandCup Φ) = strandCap Φ) :
    (K.componentDagger χ).adjoint (strandCupC K χ) = strandCapC K χ :=
  (K.inComponent_adjoint χ (strandCup Φ)).trans (congrArg (K.inComponent χ) hcap)

/-- **The opened points of the code range resolve its identity on the component.** -/
theorem codePoint_complete :
    ∑ p, (K.componentDagger χ).adjoint (K.codePointC χ p) ≫ K.codePointC χ p = 𝟙 (K.rc χ (codeRange Φ Kin)) := by
  have h := congrArg (toComponent χ).map K.codeRangePoints.complete
  rw [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_id] at h
  refine Eq.trans ?_ h
  refine (Fintype.sum_equiv (Fintype.equivFin K.Point) _ _ fun p => ?_)
  obtain ⟨i, rfl⟩ : ∃ i, p = (Fintype.equivFin K.Point).symm i := ⟨_, (Equiv.symm_apply_apply _ _).symm⟩
  rw [Equiv.apply_symm_apply, (toComponent χ).map_comp]
  rfl

/-- **The inclusion of the code range at an opened point** is the cup followed by the opened projector:
`q_p T = d^{-1/2} ω (P̂_p ⊗ 1)`. -/
theorem codeVecC_eq (hbend : CodeBendReading Φ Kin) (d : ℕ) (hd : 0 < d) (p : K.Point) :
    codeVecC K χ p = (((Real.sqrt d : ℝ) : ℂ)⁻¹) • (strandCupC K χ ≫ (K.projC χ d p ▷ K.strandC χ)) := by
  have hs : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    exact_mod_cast this.ne'
  have key : codeVecC K χ p = strandCupC K χ ≫
      (((λ_ (K.strandC χ)).inv ≫ (K.codePointC χ p ▷ K.strandC χ) ≫ K.inComponent χ (readerRange Φ Kin)) ▷
        K.strandC χ) := by
    unfold codeVecC
    rw [K.codeInclC_bend χ hbend]
    exact point_bend (strandCupC K χ) (K.codePointC χ p) (K.inComponent χ (readerRange Φ Kin))
  rw [key, projC_eq]
  erw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- **The code projection of the pair through the opened points**: `P_K = Σ_p u_p† u_p`. -/
theorem codeProj_eq_sum_points :
    pairC K χ (fromWord Φ (codeRange Φ Kin) ≫ toWord Φ (codeRange Φ Kin)) =
      ∑ p, (K.componentDagger χ).adjoint (codeVecC K χ p) ≫ codeVecC K χ p := by
  have e : pairC K χ (fromWord Φ (codeRange Φ Kin) ≫ toWord Φ (codeRange Φ Kin)) =
      K.codeOutC χ ≫ (∑ p, (K.componentDagger χ).adjoint (K.codePointC χ p) ≫ K.codePointC χ p) ≫
        K.codeInclC χ := by
    erw [codePoint_complete K χ, Category.id_comp]
    exact inC_comp K χ _ _
  rw [e]
  erw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold codeVecC
  have h := (K.componentDagger χ).adjoint_comp (K.codePointC χ p) (K.codeInclC χ)
  erw [h, codeInclC_adjoint]
  exact (congrArg (K.codeOutC χ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm

/-- **The part of total grade zero of two strands is `d` times the quarter turn of the code projection**, on a
unit component with opened grades labelled by all the points: `Σ_γ P̂_γ ⊗ P̂_{γ⁻¹} = d · quarterTurn(P_K)`. -/
theorem sum_grade_tensor_inv_eq_quarterTurn (hc : CapReading (Φ := Φ) (Kin := Kin)) (hbend : CodeBendReading Φ Kin)
    (hcap : Φ.rangeDagger.adjoint (strandCup Φ) = strandCap Φ) (G : K.OpenedGrades χ)
    (hlab : Function.Bijective G.label) :
    ∑ a : G.Γ, ((G.grades.projection a).app (K.strandC χ) ⊗ₘ (G.grades.projection a⁻¹).app (K.strandC χ)) =
      (G.d : ℂ) • pairC K χ (quarterTurn (strandCup Φ) (strandCap Φ)
        (fromWord Φ (codeRange Φ Kin) ≫ toWord Φ (codeRange Φ Kin))) := by
  have hd := G.d_pos
  have hdC : (G.d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set P : G.Γ → (K.strandC χ ⟶ K.strandC χ) := fun a => (G.grades.projection a).app (K.strandC χ) with hP
  have hPp : ∀ a, K.projC χ G.d (G.label a) = P a := fun a => (G.strand a).symm
  have hsq : (starRingEnd ℂ) (((Real.sqrt G.d : ℝ) : ℂ)⁻¹) * ((Real.sqrt G.d : ℝ) : ℂ)⁻¹ = (G.d : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hterm : ∀ p, (K.componentDagger χ).adjoint (codeVecC K χ p) ≫ codeVecC K χ p = (G.d : ℂ)⁻¹ •
        (((K.projC χ G.d p ▷ K.strandC χ) ≫ strandCapC K χ) ≫ (strandCupC K χ ≫ (K.projC χ G.d p ▷ K.strandC χ))) := fun p => by
    rw [codeVecC_eq K χ hbend G.d hd]
    erw [map_smulₛₗ]
    rw [(K.componentDagger χ).adjoint_comp, (K.componentDagger χ).adjoint_whiskerRight, projC_adjoint χ hc,
      strandCupC_adjoint K χ hcap]
    erw [Linear.smul_comp, Linear.comp_smul, smul_smul, hsq]
  have hsum : pairC K χ (fromWord Φ (codeRange Φ Kin) ≫ toWord Φ (codeRange Φ Kin)) =
      ∑ a, (G.d : ℂ)⁻¹ • (((P a ▷ K.strandC χ) ≫ strandCapC K χ) ≫ (strandCupC K χ ≫ (P a ▷ K.strandC χ))) := by
    rw [codeProj_eq_sum_points, Finset.sum_congr rfl fun p _ => hterm p]
    refine (Function.Bijective.sum_comp hlab (fun p => (G.d : ℂ)⁻¹ •
      (((K.projC χ G.d p ▷ K.strandC χ) ≫ strandCapC K χ) ≫ (strandCupC K χ ≫ (K.projC χ G.d p ▷ K.strandC χ))))).symm.trans ?_
    simp only [hPp]
  have cup : ∀ a, strandCupC K χ ≫ (P a ▷ K.strandC χ) = strandCupC K χ ≫ (K.strandC χ ◁ P a⁻¹) :=
    fun a => G.grades.comp_whiskerRight_eq _ a
  rw [pairC_quarterTurn, hsum, quarterTurn_rankOne_sum _ _ P (strandCupC_snake K χ) cup, smul_smul, mul_inv_cancel₀ hdC, one_smul]
  exact Fintype.sum_equiv (Equiv.inv G.Γ) _ _ fun a => by simp [hP]

/-- **Eq. (17.grade-zero) on a unit component**: the projection of total grade zero of two strands is `d` times
the quarter turn of the code projection, read on the component. -/
theorem gradeZero_eq_quarterTurn (hc : CapReading (Φ := Φ) (Kin := Kin)) (hbend : CodeBendReading Φ Kin)
    (hcap : Φ.rangeDagger.adjoint (strandCup Φ) = strandCap Φ) (G : K.OpenedGrades χ)
    (hlab : Function.Bijective G.label) :
    (G.grades.projection 1).app (K.strandC χ ⊗ K.strandC χ) =
      (G.d : ℂ) • pairC K χ (quarterTurn (strandCup Φ) (strandCap Φ)
        (fromWord Φ (codeRange Φ Kin) ≫ toWord Φ (codeRange Φ Kin))) := by
  rw [← G.grades.sum_tensor_inv]
  exact sum_grade_tensor_inv_eq_quarterTurn K χ hc hbend hcap G hlab

end Component

end SymPlGH.Paper.GradeZero
