module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairRealizedTr

/-!
# The range of the realized word of two lifts at chosen probes and lifts

See Section 15. `liftPair_range` rewritten at named probe sides `ka`, `kb` and lifts
`Xa`, `Xb` equal to those of the family (`liftPair_range_tr`), along the equality of the realization words
(`liftPair_rword_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **`liftPair_range` at named probe sides and lifts**: the range projection of the realized word of two lifts
agrees, along the equality of the realization words, with the product of the named projections carried to the
realization words of the powers of the named probes. -/
theorem liftPair_range_tr (a b : Ξ) {ka kb : Pk} {Xa : TotalZeroLift (S ka)} {Xb : TotalZeroLift (S kb)}
    (ha : side a = ka) (hb : side b = kb) (hXa : HEq (X a) Xa) (hXb : HEq (X b) Xb) :
    HomTr (congrArg D.wordObj (liftPair_rword_eq real ru X hru fix hut law ha hb hXa hXb))
      (congrArg D.wordObj (liftPair_rword_eq real ru X hru fix hut law ha hb hXa hXb))
      ((liftFamily real ru X hru fix hut law).pairRange a b)
      ((D.appendIso _ _).hom ≫ ((d.adjoint (powIncl real ka Xa.n) ≫ Xa.proj ≫ powIncl real ka Xa.n) ⊗ₘ
        (d.adjoint (powIncl real kb Xb.n) ≫ Xb.proj ≫ powIncl real kb Xb.n)) ≫ (D.appendIso _ _).inv) := by
  subst ha hb
  cases hXa
  cases hXb
  rw [liftPair_range real ru X hru fix hut law a b]
  exact HomTr.refl _

end SymPlGH.Evaluation.Odd.Detectors.Alpha
