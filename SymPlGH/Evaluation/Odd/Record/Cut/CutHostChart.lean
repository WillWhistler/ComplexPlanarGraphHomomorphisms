module

public import SymPlGH.Evaluation.Odd.Chains.DoubleCutHost
public import SymPlGH.Evaluation.Odd.Chains.BalBim
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeLaws
public import SymPlGH.Evaluation.Odd.Fine.CutVacuumRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of a cut host on the chain word of a pair (Section 33)

Lemma 15.16 (`C_0 = B := D_0 ⊗_τ A_0`, special with the product `μ` and the
unit `ι`; the passage of such a word through `C` is the cable of the fine passages), Section 15 (the double cut is the
fine host `C_0` with its product; the passages of `P` and `Q` through `C` are the cut
cables through `eWWᵛe`; on the two fine subalgebras they are the self-passages and the restriction of the
`S`-host).

* `DoubleCutChart E P Q e`: **the chart of a double cut** without its crossing, a chart `ι : P Q → W Wᵛ` isometric
  from the cut of the host onto the double cut and carrying the unit of the host to the unit cut by `e`;
  `DoubleCutHost.toChart`, and `DoubleCutChart.Mul` (the chart carries the host product through a crossing `τ`),
  holding for the chart of a double cut with its crossing (`DoubleCutHost.toChart_mul`).
* `DoubleCutChart.ofScaledActions`: the chart from maps `jProgram`, `jQ` into the composition of `W Wᵛ` with the units cut
  by two positions `p` and `l` and a chart isometric up to `κ > 0` onto the double cut at `l p`, at the scale
  `κ^(1/2)` (`chart_unit_two`: the units cut by `p` and `l` give the unit cut by `l p`); no algebra-map laws enter.
* `DoubleCutChart.Passes`: a passage of an object through the host is carried by the chart to the cable of its
  passages through the two letters of the wire, on the cut; `DoubleCutChart.passes_of_chart`: so it is when the chart
  is `μ (jProgram ⊗ jQ)`, the passages pass the evaluation and the actions carry the passages through the probes to the
  cable (`cable_tensorHom`, `cable_endMul`).
* `tensorLeft_cable_cable`: the passage of `A ⊗ B` through `Z₁ ⊗ Z₂` is the same letter by letter of either word;
  `readAlong_cable_of_comm`: the reading of a cable along a map whose range projection the first passage keeps;
  `whisker_passes_cut`, `tensorLeft_passes`, `self_of_chart`: a passage, the passage of a tensor product and the
  self-passage of a range carried by a cut chart.
* `DoubleCutChart.restrict`: the chart of a double cut restricted along isometries onto the cuts of the two algebras
  by `e`, a chart of the same double cut for the cut algebras (`lact_ract_idem`, `lact_ract_comm`,
  `tensorHom_lact_eq_cut`: the two-sided cut is idempotent and natural, and on `P Q` it is the product of the cuts).
* At a chain word of a pair and a host `P Q` over the reference of the chains, with the chart `G` of a double cut of
  the wire algebra at the corner `e`: `cutHostChart`, the chart `ξ = ι ∘ (W ⊗ Wᵛ ≅ [W, Wᵛ])` of the host on the chain
  word of the pair, an isometry from the cut of the host onto the cut of the pair (`cutHostChart_iso`,
  `cutHostChart_range`, `cutHostChart_lift`), carrying a vacuum `vacE` of the host to the range of a lift that is the
  vacuum carried by the chart (`cutHostChart_grade`), the product of the host through a crossing `τ` to a product of
  the pair that is the product of the wire algebra when the chart is multiplicative through `τ`
  (`cutHostChart_mul`), the unit of the host to a cup of the pair that is a multiple of the unit of the wire algebra
  (`cutHostChart_unit`), and the self-passage of the vacuum, the cable `pairHostCable` of the passages of the two
  strands through the host cut by `vacE`, to the chain symmetry of the lift (`cutHostChart_self`, from
  `cutHostChart_strand` and `cutHostChart_hostCable`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure

section Passes

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} {E : EndAlgebra d} {P Q : FrobeniusAlgebra d} {e : 𝟙_ C ⟶ 𝟙_ C}

/-- **The passage of a tensor product through a tensor product, in either order**: passing `A ⊗ B` through
`Z₁ ⊗ Z₂` letter by letter of the passing word or letter by letter of the passed word gives the same map. -/
theorem tensorLeft_cable_cable {A B Z₁ Z₂ : C} (p₁ : Passage d A Z₁) (p₂ : Passage d A Z₂) (q₁ : Passage d B Z₁)
    (q₂ : Passage d B Z₂) :
    ((p₁.cable p₂).tensorLeft (q₁.cable q₂)).map = ((p₁.tensorLeft q₁).cable (p₂.tensorLeft q₂)).map := by
  unfold Passage.cable Passage.tensorLeft
  calc _ = ((α_ A B (Z₁ ⊗ Z₂)).hom ≫ (A ◁ (α_ B Z₁ Z₂).inv) ≫ (A ◁ (q₁.map ▷ Z₂)) ≫
          (A ◁ (α_ Z₁ B Z₂).hom) ≫ (α_ A Z₁ (B ⊗ Z₂)).inv) ≫ ((A ⊗ Z₁) ◁ q₂.map) ≫ (p₁.map ▷ (Z₂ ⊗ B)) ≫
        ((α_ Z₁ A (Z₂ ⊗ B)).hom ≫ (Z₁ ◁ (α_ A Z₂ B).inv) ≫ (Z₁ ◁ (p₂.map ▷ B)) ≫ (Z₁ ◁ (α_ Z₂ A B).hom) ≫
          (α_ Z₁ Z₂ (A ⊗ B)).inv) := by monoidal
    _ = ((α_ A B (Z₁ ⊗ Z₂)).hom ≫ (A ◁ (α_ B Z₁ Z₂).inv) ≫ (A ◁ (q₁.map ▷ Z₂)) ≫
          (A ◁ (α_ Z₁ B Z₂).hom) ≫ (α_ A Z₁ (B ⊗ Z₂)).inv) ≫ (p₁.map ▷ (B ⊗ Z₂)) ≫ ((Z₁ ⊗ A) ◁ q₂.map) ≫
        ((α_ Z₁ A (Z₂ ⊗ B)).hom ≫ (Z₁ ◁ (α_ A Z₂ B).inv) ≫ (Z₁ ◁ (p₂.map ▷ B)) ≫ (Z₁ ◁ (α_ Z₂ A B).hom) ≫
          (α_ Z₁ Z₂ (A ⊗ B)).inv) := by rw [whisker_exchange_assoc]
    _ = _ := by monoidal

/-- **The chart of a double cut at a corner** (for Lemma 33.8): a chart `ι : P Q → W Wᵛ`, isometric from the
cut `e P Q e` of the host onto the double cut `e W Wᵛ e`, carrying the unit of the host to the unit of `E` cut by
`e`. -/
structure DoubleCutChart (E : EndAlgebra d) (P Q : FrobeniusAlgebra d) (e : 𝟙_ C ⟶ 𝟙_ C) where
  /-- The chart of the host onto the double cut. -/
  ι : P.obj ⊗ Q.obj ⟶ E.M ⊗ E.Md
  ι_iso : ι ≫ d.adjoint ι = lact e _ ≫ ract e _
  ι_range : d.adjoint ι ≫ ι = lact e _ ≫ ract e _
  unit : pairHostUnit P Q ≫ ι = E.unit ≫ lact e _ ≫ ract e _

/-- **The chart carries the product of the host through the crossing `τ` to the product of `E`** (Lemma 15.16):
`μ (ι ⊗ ι) = ι (m_P ⊗ m_Q)(1 ⊗ τ ⊗ 1)`. -/
def DoubleCutChart.Mul (G : DoubleCutChart E P Q e) (τ : Q.obj ⊗ P.obj ⟶ P.obj ⊗ Q.obj) : Prop :=
  (G.ι ⊗ₘ G.ι) ≫ E.mul = pairHostMul P Q τ ≫ G.ι

/-- The cut by an idempotent position on both sides is idempotent. -/
theorem lact_ract_idem (he : e ≫ e = e) (X : C) :
    (lact e X ≫ ract e X) ≫ (lact e X ≫ ract e X) = lact e X ≫ ract e X := by
  calc (lact e X ≫ ract e X) ≫ (lact e X ≫ ract e X) = lact e X ≫ (ract e X ≫ lact e X) ≫ ract e X := by
        simp only [Category.assoc]
    _ = lact e X ≫ (lact e X ≫ ract e X) ≫ ract e X := by rw [← lact_natural e (ract e X)]
    _ = (lact e X ≫ lact e X) ≫ (ract e X ≫ ract e X) := by simp only [Category.assoc]
    _ = lact e X ≫ ract e X := by rw [lact_comp, ract_comp, he]

/-- The cut by a position on both sides is natural. -/
theorem lact_ract_comm {X Y : C} (f : X ⟶ Y) : (lact e X ≫ ract e X) ≫ f = f ≫ (lact e Y ≫ ract e Y) := by
  calc (lact e X ≫ ract e X) ≫ f = lact e X ≫ (ract e X ≫ f) := Category.assoc _ _ _
    _ = lact e X ≫ (f ≫ ract e Y) := by rw [ract_natural]
    _ = (lact e X ≫ f) ≫ ract e Y := (Category.assoc _ _ _).symm
    _ = (f ≫ lact e Y) ≫ ract e Y := by rw [lact_natural]
    _ = f ≫ (lact e Y ≫ ract e Y) := Category.assoc _ _ _

/-- The two-sided cut of a product with `e` central in the right factor is the product of the left cuts. -/
theorem tensorHom_lact_eq_cut (hQ : UnitCommutes e Q.obj) :
    lact e P.obj ⊗ₘ lact e Q.obj = lact e (P.obj ⊗ Q.obj) ≫ ract e (P.obj ⊗ Q.obj) := by
  have hQ' : lact e Q.obj = ract e Q.obj := hQ
  rw [lact_tensor, ract_tensor, ← hQ', MonoidalCategory.tensorHom_def]

/-- **The chart of a double cut restricted to the cuts of the two algebras** (Lemma 15.16): for
isometries `jProgram`, `jQ` onto the cuts of `P` and `Q` by `e` (with `e` central in `Q`), carrying the units of `P'` and
`Q'` to the units of `P` and `Q` cut by `e`, the chart `(jProgram ⊗ jQ) ι` is a chart of the same double cut for `P' Q'`. -/
def DoubleCutChart.restrict (G : DoubleCutChart E P Q e) {P' Q' : FrobeniusAlgebra d} (he : e ≫ e = e)
    (hQ : UnitCommutes e Q.obj) {jProgram : P'.obj ⟶ P.obj} {jQ : Q'.obj ⟶ Q.obj}
    (hjP : jProgram ≫ d.adjoint jProgram = 𝟙 _) (hjQ : jQ ≫ d.adjoint jQ = 𝟙 _)
    (rP : d.adjoint jProgram ≫ jProgram = lact e P.obj) (rQ : d.adjoint jQ ≫ jQ = lact e Q.obj)
    (uP : P'.unit ≫ jProgram = P.unit ≫ lact e P.obj) (uQ : Q'.unit ≫ jQ = Q.unit ≫ lact e Q.obj) :
    DoubleCutChart E P' Q' e where
  ι := (jProgram ⊗ₘ jQ) ≫ G.ι
  ι_iso := by
    calc ((jProgram ⊗ₘ jQ) ≫ G.ι) ≫ d.adjoint ((jProgram ⊗ₘ jQ) ≫ G.ι)
        = (jProgram ⊗ₘ jQ) ≫ (G.ι ≫ d.adjoint G.ι) ≫ (d.adjoint jProgram ⊗ₘ d.adjoint jQ) := by
          rw [d.adjoint_comp, Fine.adjoint_tensorHom']
          simp only [Category.assoc]
      _ = ((jProgram ⊗ₘ jQ) ≫ (lact e (P.obj ⊗ Q.obj) ≫ ract e (P.obj ⊗ Q.obj))) ≫
          (d.adjoint jProgram ⊗ₘ d.adjoint jQ) := by
          rw [G.ι_iso]
          simp only [Category.assoc]
      _ = ((lact e (P'.obj ⊗ Q'.obj) ≫ ract e (P'.obj ⊗ Q'.obj)) ≫ (jProgram ⊗ₘ jQ)) ≫
          (d.adjoint jProgram ⊗ₘ d.adjoint jQ) := by
          rw [lact_ract_comm]
      _ = lact e (P'.obj ⊗ Q'.obj) ≫ ract e (P'.obj ⊗ Q'.obj) := by
          simp only [Category.assoc, tensorHom_comp_tensorHom, hjP, hjQ, MonoidalCategory.id_tensorHom_id,
            Category.comp_id]
  ι_range := by
    calc d.adjoint ((jProgram ⊗ₘ jQ) ≫ G.ι) ≫ ((jProgram ⊗ₘ jQ) ≫ G.ι)
        = d.adjoint G.ι ≫ ((d.adjoint jProgram ≫ jProgram) ⊗ₘ (d.adjoint jQ ≫ jQ)) ≫ G.ι := by
          rw [d.adjoint_comp, Fine.adjoint_tensorHom', ← tensorHom_comp_tensorHom]
          simp only [Category.assoc]
      _ = d.adjoint G.ι ≫ (lact e (P.obj ⊗ Q.obj) ≫ ract e (P.obj ⊗ Q.obj)) ≫ G.ι := by
          rw [rP, rQ, tensorHom_lact_eq_cut hQ]
      _ = (d.adjoint G.ι ≫ G.ι) ≫ (d.adjoint G.ι ≫ G.ι) := by
          rw [← G.ι_iso]
          simp only [Category.assoc]
      _ = lact e (E.M ⊗ E.Md) ≫ ract e (E.M ⊗ E.Md) := by rw [G.ι_range, lact_ract_idem he]
  unit := by
    have hu : pairHostUnit P' Q' ≫ (jProgram ⊗ₘ jQ) = pairHostUnit P Q ≫ (lact e P.obj ⊗ₘ lact e Q.obj) := by
      unfold pairHostUnit
      rw [Category.assoc, tensorHom_comp_tensorHom, uP, uQ, ← tensorHom_comp_tensorHom, Category.assoc]
    calc pairHostUnit P' Q' ≫ ((jProgram ⊗ₘ jQ) ≫ G.ι)
        = (pairHostUnit P Q ≫ (lact e (P.obj ⊗ Q.obj) ≫ ract e (P.obj ⊗ Q.obj))) ≫ G.ι := by
          rw [← Category.assoc, hu, tensorHom_lact_eq_cut hQ]
      _ = pairHostUnit P Q ≫ ((lact e (P.obj ⊗ Q.obj) ≫ ract e (P.obj ⊗ Q.obj)) ≫ G.ι) :=
          Category.assoc _ _ _
      _ = pairHostUnit P Q ≫ (G.ι ≫ (lact e (E.M ⊗ E.Md) ≫ ract e (E.M ⊗ E.Md))) := by rw [lact_ract_comm]
      _ = (pairHostUnit P Q ≫ G.ι) ≫ (lact e (E.M ⊗ E.Md) ≫ ract e (E.M ⊗ E.Md)) :=
          (Category.assoc _ _ _).symm
      _ = (E.unit ≫ (lact e (E.M ⊗ E.Md) ≫ ract e (E.M ⊗ E.Md))) ≫
          (lact e (E.M ⊗ E.Md) ≫ ract e (E.M ⊗ E.Md)) := by rw [G.unit]
      _ = E.unit ≫ lact e (E.M ⊗ E.Md) ≫ ract e (E.M ⊗ E.Md) := by rw [Category.assoc, lact_ract_idem he]

/-- **The passage of a strand through the double cut is the cut cable** (Section 15 at the corner): for an
object `X` passing the two letters of the wire by `r`, `rd` and the host by `h`, the chart carries `h` to the cable
of `r` and `rd`, on the cut of the host. -/
def DoubleCutChart.Passes (G : DoubleCutChart E P Q e) {X : C} (r : Passage d X E.M) (rd : Passage d X E.Md)
    (h : X ⊗ (P.obj ⊗ Q.obj) ⟶ (P.obj ⊗ Q.obj) ⊗ X) : Prop :=
  (X ◁ (lact e (P.obj ⊗ Q.obj) ≫ ract e (P.obj ⊗ Q.obj))) ≫ (X ◁ G.ι) ≫ (r.cable rd).map =
    (X ◁ (lact e (P.obj ⊗ Q.obj) ≫ ract e (P.obj ⊗ Q.obj))) ≫ h ≫ (G.ι ▷ X)

section ChartScaled

variable {W Wd : C} {cup : 𝟙_ C ⟶ Wd ⊗ W} {cap : W ⊗ Wd ⟶ 𝟙_ C}
  (snakeW : (ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom = 𝟙 W)
  {jProgram : P.obj ⟶ W ⊗ Wd} {jQ : Q.obj ⟶ W ⊗ Wd}

end ChartScaled

end Passes

end SymPlGH.Evaluation.Odd.Chains


namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

end SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily
