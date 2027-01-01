module

public import SymPlGH.Evaluation.Odd.Detectors.ProbeChains
public import SymPlGH.Evaluation.Odd.Detectors.WordDensity
public import SymPlGH.Evaluation.Odd.Detectors.LetterFlip

/-!
# Families of probes on the wire of a chain datum Lemma 15.16; Section 44

Lemma 15.16 (every chain passes every realized probe), Section 44 (the full
chain of Lemma 15.16 at every old position on each shore).

On a `ChainData d act`, the lift detectors are built from a family `S : Pk → D.ProbeSide` of probe sides on the wire of
the datum, the two sides of the datum (`D.side`, `Pk = Bool`) or the chains of the positions:

* `ChainData.probeWordPassage s T`: the passage of a probe side through a word, cabled from its passages through the
  letters (`sideWordPassage a = probeWordPassage (D.side a)`);
* `ChainData.FamilyLaws D S`: the laws of the probes of a family used by the lift detectors (actual products and units,
  positions commuting with the probes, genuine mates), with the instances at the two sides of `D` and at the probe
  sides of a family of chains (`ChainData.chainSides`);
* `ChainData.SidePsi D s t c₀`: the maps `Ψ` at `c₀` into the product of two probe sides, from the maps
  into two chains (`PairPsi.toSidePsi`) or from the chart data of `D` (`ChartData.toSidePsi`);
* `FamBridge D S`: realizations of the probes of the family with the projection rule at the word passages of all
  probes of the family (Lemma 15.16), with the crossings of the probes (`FamBridge.crossing`, Lemma 15.16);
  `ChainBridge.toFam` reads the chain bridge of `D` as the bridge of its two sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The passage of a probe side through every word, cabled from its passages through the letters. -/
def probeWordPassage (s : D.ProbeSide) : ∀ T, Passage d s.probe.obj (D.wordObj T) :=
  D.cablePassage s.letterPassage

/-- **The laws of a family of probe sides used by the lift detectors** (Lemma 15.16): actual products and units, the
positions commuting with the probes, the passages through `W` keeping the seed, and the laws of the passages
(`Detectors.SideLaws`: natural for the product and the unit, the genuine mates). -/
class FamilyLaws {Pk : Type} (S : Pk → D.ProbeSide) : Prop where
  mul_actual : ∀ p, (S p).probe.mul ∈ act.actual
  unit_actual : ∀ p, (S p).probe.unit ∈ act.actual
  positions : ∀ p, (∀ i, UnitCommutes (D.zL i) (S p).probe.obj) ∧ ∀ j, UnitCommutes (D.zR j) (S p).probe.obj
  seed : ∀ p, (S p).toW.Transparent D.seed
  laws : ∀ p, Detectors.SideLaws (S p)

/-- The two sides of `D` satisfy the laws of the lift detectors. -/
instance familyLaws_side : D.FamilyLaws D.side where
  mul_actual b := by cases b; exacts [D.P_mul_actual, D.Q_mul_actual]
  unit_actual b := by cases b; exacts [D.P_unit_actual, D.Q_unit_actual]
  positions b := by cases b; exacts [D.P_positions, D.Q_positions]
  seed b := by cases b; exacts [D.R_seed, D.S_seed]
  laws b := by cases b; exacts [Detectors.leftSide_laws D, Detectors.rightSide_laws D]

/-- The probe sides of a family of chains on the wire of `D`. -/
def chainSides {Pk : Type} (T : Pk → D.ProbeChain) : Pk → D.ProbeSide := fun p => (T p).toProbeSide

/-- The probe sides of a family of chains satisfy the laws of the lift detectors. -/
instance familyLaws_chainSides {Pk : Type} (T : Pk → D.ProbeChain) : D.FamilyLaws (D.chainSides T) where
  mul_actual p := (T p).mul_actual
  unit_actual p := (T p).unit_actual
  positions p := (T p).positions
  seed p := (T p).toW_seed
  laws p := ⟨(T p).toW_mul, (T p).toWd_mul, (T p).toW_unit, (T p).toWd_unit, (T p).mate⟩

/-- **The maps at a position into the product of two probe sides** on the wire of `D` (Section 44): actual,
supported on the corner of `c₀`, carrying the coevaluation to a nonzero multiple of the product of the units cut at
`c₀`, and isometric up to a positive scalar on the corner. -/
structure SidePsi (s t : D.ProbeSide) (c₀ : Fin D.hL × Fin D.hR) where
  Ψ : ∀ b : Bool, D.letter b ⊗ D.letter (!b) ⟶ s.probe.obj ⊗ t.probe.obj
  Ψ_actual : ∀ b, Ψ b ∈ act.actual
  Ψ_supp : ∀ b, D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) ≫ Ψ b = Ψ b
  Ψ_coev : ∀ b, ∃ x : ℂ, x ≠ 0 ∧
    D.coev b ≫ Ψ b = x • ((D.zL c₀.1 ≫ D.zR c₀.2) ≫ (λ_ (𝟙_ C)).inv ≫ (s.probe.unit ⊗ₘ t.probe.unit))
  Ψ_iso : ∀ b : Bool, ∃ κ : ℝ, 0 < κ ∧
    D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) ≫ Ψ b ≫ d.adjoint (Ψ b) ≫
        D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) =
      (κ : ℂ) • D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2)

variable {D}

variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]

/-- The passage through `Wᵛ` of a probe of a lawful family is the genuine mate of its passage through `W`. -/
theorem FamilyLaws.mate (p : Pk) : CupPasses D.cup (S p).toW (S p).toWd := (FamilyLaws.laws p).mate

/-- The probes of a lawful family pass the dual seed literally. -/
theorem FamilyLaws.dualSeed (p : Pk) : (S p).toWd.Transparent (Detectors.dualSeed D) :=
  Detectors.dualSeed_transparent (S p).toW (S p).toWd (FamilyLaws.seed p) (FamilyLaws.mate p)

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- **Realized probes of a family** (Section 15) with the projection rule for the range of each realization at the
word passages of all probes of the family (Lemma 15.16). -/
structure FamBridge (D : ChainData d act) {Pk : Type} (S : Pk → D.ProbeSide) where
  real : ∀ p, ProbeRealization D (S p)
  rule : ∀ a b, ((S a).probe.obj ◁ (d.adjoint (real b).incl ≫ (real b).incl)) ≫
      (D.probeWordPassage (S a) (real b).word).map =
    (D.probeWordPassage (S a) (real b).word).map ≫
      ((d.adjoint (real b).incl ≫ (real b).incl) ▷ (S a).probe.obj)

namespace FamBridge

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} (B : FamBridge D S)

/-- **The crossing of two probes of the family** through the realization (Section 15). -/
def crossing (a b : Pk) : Passage d (S a).probe.obj (S b).probe.obj :=
  (D.probeWordPassage (S a) (B.real b).word).restrictCarrier (B.real b).incl (B.real b).incl_iso (B.rule a b)

/-- **(Section 15)**: every chain passes every realized probe of the family. -/
theorem crossing_intertwines (a b : Pk) :
    ((S a).probe.obj ◁ (B.real b).incl) ≫ (D.probeWordPassage (S a) (B.real b).word).map =
      (B.crossing a b).map ≫ ((B.real b).incl ▷ (S a).probe.obj) :=
  Passage.restrictCarrier_intertwines _ _ _ _

/-- The crossings pass the unit of the realized probe literally when the word passages pass the realized
units (Section 15). -/
theorem unit_transparent_crossing
    (hut : ∀ a b, (D.probeWordPassage (S a) (B.real b).word).Transparent ((S b).probe.unit ≫ (B.real b).incl))
    (a b : Pk) : (B.crossing a b).Transparent (S b).probe.unit :=
  transparent_restrictCarrier _ _ _ _ _ (hut a b)

end FamBridge

end SymPlGH.Evaluation.Odd.Detectors
