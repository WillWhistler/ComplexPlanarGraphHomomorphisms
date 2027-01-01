module

public import SymPlGH.Evaluation.Odd.Detectors.AmbientSums
public import SymPlGH.Evaluation.Odd.Detectors.Symmetric

/-!
# Anchored realizations of the probes and the chain detectors (Section 15)

Lemma 15.16 (every descended full probe embeds isometrically and
actually in `M_bᵛ ⊗ D_b ⊗ M_b`, so every chain passes every such realized probe and every
total-zero range on it, naturally for its structure; the proof realises `Q` inside an
independent word on `W` and `Wᵛ` by an actual isometric inclusion) and Lemma 15.16 (the crossings of
the probes).

* `ProbeRealization D s`: an actual isometric inclusion `j : P → T` of a probe into an independent
  word `T` in `W`, `Wᵛ` (Lemma 15.16; constructed from Lemma 15.16: the representative inside
  `M_bᵛ ⊗ D_b ⊗ M_b` and the left action embedding `D_b → M_b M_bᵛ` of the S-host chart).
* `ChainBridge D`: realizations of the left and the right probe, with the projection rule
  (Lemma 15.16) for the range projection `j^* j` of each realization at the word passages of both
  probes.
* `ChainBridge.crossing a b`: the passage of the probe of side `a` through the realized probe of
  side `b`, `(1 ⊗ j) r_T (j^* ⊗ 1)` (`Passage.restrictCarrier`); `crossing_intertwines`: every chain
  passes every realized probe, `r_T (1 ⊗ j) = (j ⊗ 1) c` (Section 15).
* `ChainBridge.letterPassages`: the passages of a probe through the four letters (`W`, `Wᵛ` by the
  chains, `P`, `Q` by the crossings); `powerLetterPassages n` for the power `Pⁿ`, factor after
  factor, and `powerWord`, the chain word of `Pⁿ`.
* `crossing_symm`: Lemma 15.16, `c_(b,a) c_(a,b) = 1`, from comparison (Section 15) with a common
  transparent state with a left inverse.
* `chainDetectorRanges`: `DetectorRanges` for the detectors carried by the powers of the probes
  (Section 44: the detectors are summands of chain words).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- **An anchored realization of a probe** (Section 15): an actual isometric inclusion into an
independent word in `W` and `Wᵛ`. -/
structure ProbeRealization (D : ChainData d act) (s : D.ProbeSide) where
  word : List Bool
  incl : s.probe.obj ⟶ D.wordObj word
  incl_actual : incl ∈ act.actual
  incl_iso : incl ≫ d.adjoint incl = 𝟙 s.probe.obj

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The side of a probe: `false` the left chain, `true` the right chain. -/
def side : Bool → D.ProbeSide
  | false => D.leftSide
  | true => D.rightSide

/-- The passage of the probe of a side through every word, cabled from its chains. -/
def sideWordPassage (a : Bool) :
    ∀ T, Passage d (D.side a).probe.obj (D.wordObj T) :=
  D.cablePassage (D.side a).letterPassage

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- **The chain data with realized probes** (Section 15) and the projection rule for the range of
each realization at the word passages of both probes (Lemma 15.16). -/
structure ChainBridge (D : ChainData d act) where
  real : ∀ b, ProbeRealization D (D.side b)
  rule : ∀ a b, ((D.side a).probe.obj ◁ (d.adjoint (real b).incl ≫ (real b).incl)) ≫
      (D.sideWordPassage a (real b).word).map =
    (D.sideWordPassage a (real b).word).map ≫
      ((d.adjoint (real b).incl ≫ (real b).incl) ▷ (D.side a).probe.obj)

namespace ChainBridge

variable {D : ChainData d act} (B : ChainBridge D)

/-- **The crossing of two probes** through the realization (Section 15). -/
def crossing (a b : Bool) : Passage d (D.side a).probe.obj (D.side b).probe.obj :=
  (D.sideWordPassage a (B.real b).word).restrictCarrier (B.real b).incl (B.real b).incl_iso
    (B.rule a b)

/-- **(Section 15)**: every chain passes every realized probe. -/
theorem crossing_intertwines (a b : Bool) :
    ((D.side a).probe.obj ◁ (B.real b).incl) ≫ (D.sideWordPassage a (B.real b).word).map =
      (B.crossing a b).map ≫ ((B.real b).incl ▷ (D.side a).probe.obj) :=
  Passage.restrictCarrier_intertwines _ _ _ _

/-- **The passages of a probe through the four letters.** -/
def letterPassages (a : Bool) : LetterPassages D (D.side a).probe.obj
  | .W => (D.side a).toW
  | .Wd => (D.side a).toWd
  | .P => B.crossing a false
  | .Q => B.crossing a true

end ChainBridge

end SymPlGH.Evaluation.Odd.Detectors
