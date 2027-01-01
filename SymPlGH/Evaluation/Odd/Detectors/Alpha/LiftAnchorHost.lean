module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPassages
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireCharts
public import SymPlGH.Evaluation.Odd.Chains.PsiCorner
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCorner
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireMates

/-!
# The passage of a lift intertwines a realized probe with its host version (Section 15)

Lemma 15.16 (on matching corners, at `p` the realised `pP` and its seed-gauge version in the
`p`-host are identified by an actual unitary keeping their units, and the passage of a neutral `X` intertwines this
identification by the anchor rule with the unit anchor at `p`; the realized unit, the nested cup of the cup of
`Wᵛ W` and the coevaluation of `W Wᵛ`, cut by a position).

* `innerCup`: the coevaluation of `W Wᵛ` cut by a position on `W`, as a state of the word `W Wᵛ`;
  `innerCup_transparent`: it is passed literally by every probe with genuine mates commuting with the cut;
* `anchor_host`: **an actual map from the realization word `Wᵛ W Wᵛ W` to `W Wᵛ` carrying the realized unit to a
  nonzero multiple of the cut coevaluation, and absorbing the right action of the cut, is natural for the passages
  of every lift satisfying the anchor rule** (Lemma 15.16 with the anchor at the position of the cut).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

variable (D) in
/-- **The coevaluation of `W Wᵛ` cut by `b` on `W`**, as a state of the word `W Wᵛ`. -/
def innerCup (b : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ C ⟶ D.wordObj [false, true] :=
  (d.adjoint D.cap ≫ (unitLeft b D.W ▷ D.Wd)) ≫ (D.W ◁ (ρ_ D.Wd).inv)

/-- **The cut coevaluation is passed literally by every probe with genuine mates commuting with the cut**
(Lemma 15.16: the dual units pass through the counits). -/
theorem innerCup_transparent (s : D.ProbeSide) (hmate : CupPasses D.cup s.toW s.toWd) {b : 𝟙_ C ⟶ 𝟙_ C}
    (hb : UnitCommutes b s.probe.obj) : (D.probeWordPassage s [false, true]).Transparent (innerCup D b) := by
  have hcap := cap_transparent_of_mate s hmate
  have hcut : s.toW.Relates s.toW (unitLeft b D.W) := relates_unitLeft s.toW hb
  have hc := (Passage.relates_cable_left (s.letterPassage true) hcut).transparent hcap
  have rw2 : (s.toW.cable (s.letterPassage true)).Relates (D.probeWordPassage s [false, true])
      (D.W ◁ (ρ_ D.Wd).inv) :=
    Passage.relates_cable_right s.toW (relates_unit_right s.toWd)
  exact rw2.transparent hc

/-- **The anchor rule at the position of the cut carries the passage of a lift from a realized probe to its host
version** (Lemma 15.16, on matching corners, with the unit anchor at `p`): an actual map `U` from the
realization word to `W Wᵛ` whose range projection on the realization is the cut `b` (`U U^* = ι^* b ι`), carrying the
realized unit to a multiple of the cut coevaluation and absorbing the right action of `b`, is natural for the
passages of the lift. -/
theorem anchor_host {s t : D.ProbeSide} (X : TotalZeroLift s) (law : AnchorLaw X.wordPassage)
    (real : D.UnitRealization t) (U : D.wordObj [true, false, true, false] ⟶ D.wordObj [false, true])
    (hU : U ∈ act.actual)
    (hut : (D.probeWordPassage s real.toReal.word).Transparent (t.probe.unit ≫ real.toReal.incl))
    (hmate : CupPasses D.cup s.toW s.toWd) {b : 𝟙_ C ⟶ 𝟙_ C} (hb : UnitCommutes b s.probe.obj)
    (κ : ℂ) (hh : t.probe.unit ≫ real.incl ≫ U = κ • innerCup D b)
    (hUU : U ≫ d.adjoint U = d.adjoint real.incl ≫ unitLeft b t.probe.obj ≫ real.incl)
    (hract : U ≫ ract b (D.wordObj [false, true]) = U) :
    WordNatural X.wordPassage U := by
  have e1 : (t.probe.unit ≫ real.incl) ≫ U = κ • innerCup D b := (Category.assoc _ _ _).trans hh
  have e2 : (κ • innerCup D b) ≫ (d.adjoint U ≫ d.adjoint real.incl ≫ real.retract) = b := by
    rw [← e1]
    calc ((t.probe.unit ≫ real.incl) ≫ U) ≫ d.adjoint U ≫ d.adjoint real.incl ≫ real.retract
        = t.probe.unit ≫ (real.incl ≫ d.adjoint real.incl) ≫ unitLeft b t.probe.obj ≫
            (real.incl ≫ d.adjoint real.incl) ≫ real.retract := by
          simp only [Category.assoc]
          rw [reassoc_of% hUU]
      _ = (t.probe.unit ≫ unitLeft b t.probe.obj) ≫ real.retract := by
          rw [real.incl_iso, Category.id_comp, Category.id_comp, Category.assoc]
      _ = b := by
          rw [show t.probe.unit ≫ unitLeft b t.probe.obj = b ≫ t.probe.unit from comp_lact_of_unit _ _,
            Category.assoc, real.unit_retract, Category.comp_id]
  exact law [true, false, true, false] [false, true] U hU (t.probe.unit ≫ real.incl) (κ • innerCup D b) b
    (d.adjoint U ≫ d.adjoint real.incl ≫ real.retract) e1
    (wordNatural_of_transparent _ _ (X.lift_transparent hut))
    (wordNatural_of_transparent _ _ (X.lift_transparent
      (Passage.transparent_smul κ (innerCup_transparent s hmate hb)))) e2 hract

/-- The inverse right unitor is actual. -/
theorem rightUnitor_inv_mem (Y : C) : (ρ_ Y).inv ∈ act.actual := by
  have h := act.adjoint_mem (act.rightUnitor_mem Y)
  rwa [d.adjoint_rightUnitor] at h

end SymPlGH.Evaluation.Odd.Detectors.Alpha
