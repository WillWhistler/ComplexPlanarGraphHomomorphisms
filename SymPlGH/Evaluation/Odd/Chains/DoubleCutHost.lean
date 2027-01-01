module

public import SymPlGH.Evaluation.Odd.Chains.ChartData
public import SymPlGH.Evaluation.Odd.Chains.EndLaws
public import SymPlGH.Evaluation.Odd.Fine.HostTwist

/-!
# The double cut and the fine host (Section 33)

See Section 33.

* `mul_of_actions`: for two algebra maps `jProgram`, `jQ` into an associative product `μ` and a crossing `τ` with the
  exchange `μ (jQ ⊗ jProgram) = μ (jProgram ⊗ jQ) τ`, the chart `G = μ (jProgram ⊗ jQ)` carries the product of the host through `τ`
  to `μ` (the computation of Lemma 15.16); `algMap_lact`, `algMap_ract`, `chart_outer`: an algebra map with the unit
  cut by `e` lands in the cuts by `e`, and so does the chart.
* `wireEnd cup cap s`: the algebra `W Wᵛ = End_K(W)` of a wire with its cup and cap, the product contracting the
  middle `Wᵛ W` by `s cup^*` and the unit `s⁻¹ cap^*` (at `s = m^(-1/2)` the algebra of Lemma 15.16), with its unit
  laws from the snakes; `ChainData.wireEndAlg s` at a chain datum.
* `pairHostMul P Q τ`, `pairHostUnit P Q`: the product `(m_P ⊗ m_Q)(1 ⊗ τ ⊗ 1)` and the unit `η_P ⊗ η_Q` of the host
  `P Q` through a crossing `τ : Q P → P Q`.
* `DoubleCutHost E P Q e`: **the double cut at a corner `e`**: a crossing `τ`, unitary on the cuts by `e`, and a
  chart `ι : P Q → W Wᵛ`, isometric from the cut `e P Q e` of the host onto the double cut `e W Wᵛ e`, carrying the
  product of the host to the product of `E` and the unit of the host to the unit of `E` cut by `e`.
* `DoubleCutHost.ofActions`: the double cut from the actions `jProgram`, `jQ` of the two probes on the cut wire and a
  crossing with the exchange (Lemma 15.16): `ι = μ (jProgram ⊗ jQ)`; `DoubleCutHost.ofCharts`: from the charts of the
  two orders, the crossing being the host twist `τ = μ (jQ ⊗ jProgram) (μ (jProgram ⊗ jQ))^*` (Lemma 15.16);
  `DoubleCutHost.ofScaledCharts`, `DoubleCutHost.ofScaledActions`: from algebra maps into the composition of `W Wᵛ`
  whose charts are isometric up to `κ > 0` (both orders, or one order with a crossing), at the scale `κ^(1/2)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Actions

end Actions

section Wire

variable {d : MonoidalDagger C} {W Wd : C}

/-- **The cut-wire algebra** `W Wᵛ = End_K(W)` at the scale `s` (Lemma 15.16): the product contracts the
middle `Wᵛ W` by `s cup^*`, the unit is `s⁻¹ cap^*`. At `s = m^(-1/2)` it is the double-cut algebra of Lemma 15.16. -/
abbrev wireEnd (cup : 𝟙_ C ⟶ Wd ⊗ W) (cap : W ⊗ Wd ⟶ 𝟙_ C) (s : ℝ) : EndAlgebra d where
  M := W
  Md := Wd
  ev := (s : ℂ) • d.adjoint cup
  unit := ((s⁻¹ : ℝ) : ℂ) • d.adjoint cap

variable {cup : 𝟙_ C ⟶ Wd ⊗ W} {cap : W ⊗ Wd ⟶ 𝟙_ C}

variable (snakeW : (ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom = 𝟙 W)
  (snakeWd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd)

end Wire

namespace EndAlgebra

variable {d : MonoidalDagger C} (A : EndAlgebra d)

/-- The unit of `E = M Mᵛ` is a right unit when the snake of `Mᵛ` holds. -/
theorem mul_unit_of_snakeDual (hs : A.SnakeDual) :
    (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ A.mul = 𝟙 (A.M ⊗ A.Md) := by
  have e : (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ A.mul =
      A.M ◁ ((ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫ (λ_ A.Md).hom) := by
    unfold mul; monoidal
  rw [e, show (ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫ (λ_ A.Md).hom = 𝟙 A.Md
    from hs, MonoidalCategory.whiskerLeft_id]

end EndAlgebra

/-- The two-sided cut of a map out of the unit by an idempotent scalar is the scalar. -/
theorem unit_comp_cut {X : C} (e : 𝟙_ C ⟶ 𝟙_ C) (he : e ≫ e = e) (u : 𝟙_ C ⟶ X) :
    u ≫ lact e X ≫ ract e X = e ≫ u := by
  rw [← Category.assoc, ← lact_natural, lact_unit, Category.assoc, ← ract_natural, ract_unit,
    ← Category.assoc, he]

/-- The tensor of two scalars of the unit is their product. -/
theorem leftUnitor_inv_tensorHom (e e' : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ e') = (e' ≫ e) ≫ (λ_ (𝟙_ C)).inv := by
  rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc,
    unitors_inv_equal, ← rightUnitor_inv_naturality, Category.assoc]

/-- The two-sided cut by an idempotent unit endomorphism is idempotent. -/
theorem cut_idem {X : C} {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) :
    (lact e X ≫ ract e X) ≫ (lact e X ≫ ract e X) = lact e X ≫ ract e X := by
  rw [Category.assoc, ← Category.assoc (ract e X), ← lact_ract, Category.assoc, ← Category.assoc (lact e X),
    lact_comp, ract_comp, he]

section Host

variable {d : MonoidalDagger C}

/-- **The product of the host `P Q`** through a crossing `τ : Q P → P Q` (Lemma 15.16): `(m_P ⊗ m_Q)(1 ⊗ τ ⊗ 1)`. -/
def pairHostMul (P Q : FrobeniusAlgebra d) (τ : Q.obj ⊗ P.obj ⟶ P.obj ⊗ Q.obj) :
    (P.obj ⊗ Q.obj) ⊗ (P.obj ⊗ Q.obj) ⟶ P.obj ⊗ Q.obj :=
  Fine.twist P.obj Q.obj τ ≫ (P.mul ⊗ₘ Q.mul)

/-- The unit `η_P ⊗ η_Q` of the host `P Q`. -/
def pairHostUnit (P Q : FrobeniusAlgebra d) : 𝟙_ C ⟶ P.obj ⊗ Q.obj :=
  (λ_ (𝟙_ C)).inv ≫ (P.unit ⊗ₘ Q.unit)

/-- **The double cut at a corner** (Lemma 15.16): for the algebra `E = W Wᵛ` of the cut wire, the two probes
`P`, `Q` and a corner `e` of the unit: a crossing `τ : Q P → P Q`, unitary on the cuts by `e`, and a chart
`ι : P Q → W Wᵛ`, isometric from the cut `e P Q e` of the host onto the double cut `e W Wᵛ e`, carrying the product
`(m_P ⊗ m_Q)(1 ⊗ τ ⊗ 1)` of the host to the product of `E` and the unit of the host to the unit of `E` cut by `e`. -/
structure DoubleCutHost (E : EndAlgebra d) (P Q : FrobeniusAlgebra d) (e : 𝟙_ C ⟶ 𝟙_ C) where
  /-- The crossing of the two probes. -/
  τ : Q.obj ⊗ P.obj ⟶ P.obj ⊗ Q.obj
  τ_unitary : (lact e _ ≫ ract e _) ≫ d.adjoint τ ≫ τ = lact e _ ≫ ract e _
  τ_unitary' : (lact e _ ≫ ract e _) ≫ τ ≫ d.adjoint τ = lact e _ ≫ ract e _
  /-- The chart of the host onto the double cut. -/
  ι : P.obj ⊗ Q.obj ⟶ E.M ⊗ E.Md
  ι_iso : ι ≫ d.adjoint ι = lact e _ ≫ ract e _
  ι_range : d.adjoint ι ≫ ι = lact e _ ≫ ract e _
  mul : (ι ⊗ₘ ι) ≫ E.mul = pairHostMul P Q τ ≫ ι
  unit : pairHostUnit P Q ≫ ι = E.unit ≫ lact e _ ≫ ract e _

/-- **The twist of two charts onto one range** (Lemma 15.16: `τ := G^* G'`): for partial isometries `G : A → X`,
`G' : B → X` from the projections `p_A`, `p_B` onto the same range `O`, the map `G' G^*` is unitary between `p_A` and
`p_B` and carries `G` to `G'`. -/
theorem twist_unitary {A B X : C} {G : A ⟶ X} {G' : B ⟶ X} {pA : A ⟶ A} {pB : B ⟶ B} {O : X ⟶ X}
    (hpA : pA ≫ pA = pA) (hpB : pB ≫ pB = pB)
    (hiso : G ≫ d.adjoint G = pA) (hrange : d.adjoint G ≫ G = O)
    (hiso' : G' ≫ d.adjoint G' = pB) (hrange' : d.adjoint G' ≫ G' = O)
    (hG : G ≫ O = G) (hG' : G' ≫ O = G') :
    pA ≫ d.adjoint (G' ≫ d.adjoint G) ≫ (G' ≫ d.adjoint G) = pA ∧
      pB ≫ (G' ≫ d.adjoint G) ≫ d.adjoint (G' ≫ d.adjoint G) = pB ∧
      G' = (G' ≫ d.adjoint G) ≫ G := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LiftDagger.adjoint_comp', LiftDagger.adjoint_adjoint']
    simp only [Category.assoc]
    rw [← Category.assoc (d.adjoint G') G', hrange', reassoc_of% hG, hiso, hpA]
  · rw [LiftDagger.adjoint_comp', LiftDagger.adjoint_adjoint']
    simp only [Category.assoc]
    rw [← Category.assoc (d.adjoint G) G, hrange, reassoc_of% hG', hiso', hpB]
  · rw [Category.assoc, hrange, hG']

namespace DoubleCutHost

variable {E : EndAlgebra d} {P Q : FrobeniusAlgebra d} {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e)
  (hEl : (λ_ (E.M ⊗ E.Md)).inv ≫ (E.unit ▷ (E.M ⊗ E.Md)) ≫ E.mul = 𝟙 (E.M ⊗ E.Md))
  (hEr : (ρ_ (E.M ⊗ E.Md)).inv ≫ ((E.M ⊗ E.Md) ◁ E.unit) ≫ E.mul = 𝟙 (E.M ⊗ E.Md))
  {jProgram : P.obj ⟶ E.M ⊗ E.Md} {jQ : Q.obj ⟶ E.M ⊗ E.Md}
  (hP : P.mul ≫ jProgram = (jProgram ⊗ₘ jProgram) ≫ E.mul) (hQ : Q.mul ≫ jQ = (jQ ⊗ₘ jQ) ≫ E.mul)
  (hPu : P.unit ≫ jProgram = E.unit ≫ lact e _ ≫ ract e _) (hQu : Q.unit ≫ jQ = E.unit ≫ lact e _ ≫ ract e _)

include he hEl hPu hQu in
/-- The chart of two actions with the units cut by `e` carries the unit of the host to the unit cut by `e`. -/
theorem chart_unit :
    pairHostUnit P Q ≫ (jProgram ⊗ₘ jQ) ≫ E.mul = E.unit ≫ lact e _ ≫ ract e _ := by
  have hPu' : P.unit ≫ jProgram = e ≫ E.unit := hPu.trans (unit_comp_cut e he _)
  have hQu' : Q.unit ≫ jQ = e ≫ E.unit := hQu.trans (unit_comp_cut e he _)
  have huu : (λ_ (𝟙_ C)).inv ≫ (E.unit ⊗ₘ E.unit) ≫ E.mul = E.unit := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← Category.assoc (λ_ (𝟙_ C)).inv,
      ← leftUnitor_inv_naturality, Category.assoc, hEl, Category.comp_id]
  rw [unit_comp_cut e he]
  unfold pairHostUnit
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, hPu', hQu', ← tensorHom_comp_tensorHom_assoc,
    ← Category.assoc, leftUnitor_inv_tensorHom, he, Category.assoc, huu]

end DoubleCutHost

section Scaled

variable {W Wd : C} {cup : 𝟙_ C ⟶ Wd ⊗ W} {cap : W ⊗ Wd ⟶ 𝟙_ C}
  (snakeW : (ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom = 𝟙 W)
  (snakeWd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd)
  {P Q : FrobeniusAlgebra d} {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e)
  {jProgram : P.obj ⟶ W ⊗ Wd} {jQ : Q.obj ⟶ W ⊗ Wd}

end Scaled

end Host

/-! ### The double cut at a chain datum -/

namespace ChainData

variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

end ChainData

end SymPlGH.Evaluation.Odd.Chains
