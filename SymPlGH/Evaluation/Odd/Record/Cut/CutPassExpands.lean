module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutRight
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue

/-!
# Expansions of the restricted passage in families of the moving word

Lemma 15.24 (the restricted passage of a moving factor expands in a family of the moving
corner; the expansion is computed down the tree, splitting the receiving word and the moving word; a moving neutral
input passes every ordinary letter by a fixed map).

The families of the moving word `H_μ` are bimodule states `g k : [] → H_μ`, entering on the left of the receiving
word `T_ν` (`stIn`) or leaving on its right (`stOut`); the coefficients of an expansion are bimodule maps
`Pi k' k` of `T_ν`. `PassExpandsO ν μ gIn gOut Pi` states `passN ν μ ∘ stIn (gIn k) = ∑ k', stOut (gOut k') ∘ Pi k' k`.

* `passExpands_receiver` (P1): expansions over `ν₁` (from `gIn` to `gMid`) and over `ν₂` (from `gMid` to `gOut`)
  give the expansion over `ν₁ ν₂` with the coefficients `∑ k', Pi₁ k' k ⊗ Pi₂ k'' k'` (`receiverPi`).
* `passExpands_complete` (P3): a family of states with bimodule costates `gs` whose products `∑ g k ∘ gs k` are a
  neutral projection fixing the states gives an expansion, with the coefficients read by the costates (`readPi`).
* `atUnit_passN_chainComp`: an expansion on chain composites, `passN (gIn k ⋆ X) = ∑ k', (Pi k' k X) ⋆ gOut k'`
  for a right-linear `X`; `atUnit_receiverPi_chainOn`: the coefficients of the receiver split on chain composites,
  `(∑ k', Pi₁ k' k ⊗ Pi₂ k'' k') (X₁ ⋆ X₂) = ∑ k', (Pi₁ k' k X₁) ⋆ (Pi₂ k'' k' X₂)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Composition distributes over a finite sum on the right. -/
theorem ocomp_sum_right {ι : Type} {u v w : List (Fin R.letters)} (g : R.OMap v w) (s : Finset ι)
    (f : ι → R.OMap u v) : ocomp laws g (∑ i ∈ s, f i) = ∑ i ∈ s, ocomp laws g (f i) :=
  map_sum (ocompL laws g) f s

/-- Composition distributes over a finite sum on the left. -/
theorem ocomp_sum_left {ι : Type} {u v w : List (Fin R.letters)} (s : Finset ι) (g : ι → R.OMap v w)
    (f : R.OMap u v) : ocomp laws (∑ i ∈ s, g i) f = ∑ i ∈ s, ocomp laws (g i) f := by
  change ocompL laws (∑ i ∈ s, g i) f = ∑ i ∈ s, ocompL laws (g i) f
  rw [map_sum, LinearMap.sum_apply]

/-- The tensor product distributes over a finite sum on the left. -/
theorem otensor_sum_left {ι : Type} {u v u' v' : List (Fin R.letters)} (s : Finset ι) (f : ι → R.OMap u v)
    (g : R.OMap u' v') : otensor laws (∑ i ∈ s, f i) g = ∑ i ∈ s, otensor laws (f i) g := by
  change otensorL laws (∑ i ∈ s, f i) g = ∑ i ∈ s, otensorL laws (f i) g
  rw [map_sum, LinearMap.sum_apply]

/-- The tensor product distributes over a finite sum on the right. -/
theorem otensor_sum_right {ι : Type} {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (s : Finset ι)
    (g : ι → R.OMap u' v') : otensor laws f (∑ i ∈ s, g i) = ∑ i ∈ s, otensor laws f (g i) :=
  map_sum (otensorL laws f) g s

/-- Finite sums respect transport along equalities of words. -/
theorem heq_sum {ι : Type} {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (s : Finset ι)
    {f : ι → R.OMap u v} {f' : ι → R.OMap u' v'} (h : ∀ i, HEq (f i) (f' i)) :
    HEq (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  subst hu hv
  exact heq_of_eq (Finset.sum_congr rfl fun i _ => eq_of_heq (h i))

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The restricted passages are bimodule maps. -/
theorem obimod_passN (ν μ : List (Fin V.pieces)) : R.OBimod laws (V.passN ν μ) :=
  V.obimod_wireOp μ ν μ (V.obimod_neutral (V.unitLeft_neutral ν μ))

/-- A state of the moving word entering on the left of the receiving word: `g ⊗ 1_{T_ν} : T_ν → H_μ T_ν`. -/
def stIn (ν : List (Fin V.pieces)) {μ : List (Fin V.pieces)} (g : R.OMap [] (R.jflat V.base μ)) :
    R.OMap (ν.map V.base) (R.jflat V.base μ ++ ν.map V.base) :=
  ocast R (List.nil_append _) rfl (otensor laws g (oid laws (ν.map V.base)))

/-- The state entering on the left acts on a vector as the chain composite: `stIn g X = g ⋆ X`. -/
theorem atUnit_stIn_mul (ν : List (Fin V.pieces)) {μ : List (Fin V.pieces)} (g : R.OMap [] (R.jflat V.base μ))
    (hg : R.LeftLinear g) (X : Matrix (R.Reg × WordIdx R.letterDim (ν.map V.base)) (R.Reg × Unit) L.K) :
    atUnit (R.regAlgebra laws) (V.stIn ν g) * X = R.chainComp (atUnit (R.regAlgebra laws) g) X :=
  atUnit_otensor_oid_mul g hg X

end VerificationData

end SymPlGH.Evaluation.Odd.Record
