module

public import SymPlGH.Evaluation.Odd.Chains.ChartData

/-!
# The chains of a probe on the wire of a chain datum Lemma 15.16; Section 44

Lemma 15.16 (a descended probe with its chain through `W`, the genuine mate through `Wᵛ`,
the seed passed literally), Section 44 (on each shore, the full chain at every old position).

On a `ChainData d act`, the probe of one chain together with its laws is data on the wire of the datum alone:

* `ChainData.ProbeChain D`: **a probe on the wire of `D` with its chain**: a probe side (the probe and its passages
  through `W` and `Wᵛ`) whose product and unit are actual, which commutes with the positions, whose passages are
  natural for its product and unit, the passage through `W` keeping the seed and the one through `Wᵛ` its genuine mate;
* `ChainData.leftChain`, `ChainData.rightChain`: the two chains of `D`;
* `ChainData.withChains D s t`: **the chain datum on the wire of `D` with the chains `s` and `t`**; its wire, seed,
  positions and finite type are those of `D`, so its letters and words are those of `D` (`withChains_letter`,
  `withChains_wordObj`), its probes and their passages are those of `s` and `t` (`withChains_leftSide_probe`, …),
  and the two chains of `D` give `D` back (`withChains_left_right`);
* `ChainData.PairPsi D s t c₀`: **the maps `Ψ` at `c₀` into the product of the probes of `s` and `t`**, on
  the letters of `D`, with their actuality, the coevaluation and the isometry on the corner of `c₀`; the maps of the
  chart data of `D.withChains s t` (`ChartData.toPairPsi`) and of `D` itself (`ChartData.toPairPsiSelf`).

The probe sides, the chains and the chart algebras of `D.withChains s t` are types of that datum: the families of
chains are taken on the wire of one datum `D`, and the chart data of the other pairs enter through `PairPsi`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **A probe on the wire of `D` with its chain** (Lemma 15.16): a probe side whose product and unit are actual,
commuting with the positions, with passages through `W` and `Wᵛ` natural for the product and the unit, the passage
through `W` keeping the seed and the passage through `Wᵛ` its genuine mate. -/
structure ProbeChain extends D.ProbeSide where
  mul_actual : probe.mul ∈ act.actual
  unit_actual : probe.unit ∈ act.actual
  positions : (∀ i, UnitCommutes (D.zL i) probe.obj) ∧ ∀ j, UnitCommutes (D.zR j) probe.obj
  toW_mul : toW.MulNatural probe
  toW_unit : toW.UnitFlip probe
  toWd_mul : toWd.MulNatural probe
  toWd_unit : toWd.UnitFlip probe
  toW_seed : toW.Transparent D.seed
  mate : CupPasses D.cup toW toWd

/-- The left chain of `D`: the probe `P` with `R` and `Rᵛ`. -/
def leftChain : D.ProbeChain where
  toProbeSide := D.leftSide
  mul_actual := D.P_mul_actual
  unit_actual := D.P_unit_actual
  positions := D.P_positions
  toW_mul := D.R_mul
  toW_unit := D.R_unit
  toWd_mul := D.Rd_mul
  toWd_unit := D.Rd_unit
  toW_seed := D.R_seed
  mate := D.R_mate

/-- The right chain of `D`: the probe `Q` with `S` and `Sᵛ`. -/
def rightChain : D.ProbeChain where
  toProbeSide := D.rightSide
  mul_actual := D.Q_mul_actual
  unit_actual := D.Q_unit_actual
  positions := D.Q_positions
  toW_mul := D.S_mul
  toW_unit := D.S_unit
  toWd_mul := D.Sd_mul
  toWd_unit := D.Sd_unit
  toW_seed := D.S_seed
  mate := D.S_mate

variable (s t : D.ProbeChain)

/-- **The maps `Ψ` at a position into the product of two chains on the wire of `D`** (Section 44): the maps
`Ψ` of the chart data of `D.withChains s t` at `c₀`, read on the letters of `D`: actual, supported on the corner of
`c₀`, carrying the coevaluation to a nonzero multiple of the product of the units of `s` and `t` cut at `c₀`, and
isometric up to a positive scalar on the corner. -/
structure PairPsi (c₀ : Fin D.hL × Fin D.hR) where
  Ψ : ∀ b : Bool, D.letter b ⊗ D.letter (!b) ⟶ s.probe.obj ⊗ t.probe.obj
  Ψ_actual : ∀ b, Ψ b ∈ act.actual
  Ψ_supp : ∀ b, D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) ≫ Ψ b = Ψ b
  Ψ_coev : ∀ b, ∃ x : ℂ, x ≠ 0 ∧
    D.coev b ≫ Ψ b = x • ((D.zL c₀.1 ≫ D.zR c₀.2) ≫ (λ_ (𝟙_ C)).inv ≫ (s.probe.unit ⊗ₘ t.probe.unit))
  Ψ_iso : ∀ b : Bool, ∃ κ : ℝ, 0 < κ ∧
    D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) ≫ Ψ b ≫ d.adjoint (Ψ b) ≫
        D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) =
      (κ : ℂ) • D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2)

variable {D s t}

end SymPlGH.Evaluation.Odd.Chains.ChainData
