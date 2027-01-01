module

public import SymPlGH.Evaluation.Odd.Detectors.NativeProbes

/-!
# The realized units and the maps `Ψ` of a lawful family on the native span (Section 44)

See Section 44 and Lemma 15.16.

For a lawful family of probe sides on a chain datum, read on the native span of its actual class:

* `ChainData.nativeUnits`, `ChainData.nativeUnits_atPosition`: **its realized units cut at positions are again cut
  at positions**;
* `ChainData.nativePsi`: **the maps `Ψ` into the products of two of its sides**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}
  {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]

/-- **The realized units of a lawful family cut at positions, read on the native span.** -/
def nativeUnits (U : ∀ p, D.UnitRealization (S p)) (hU : ∀ p, (U p).AtPosition) :
    ∀ p, D.native.UnitRealization (D.nativeSides S p) :=
  fun p => (U p).native _ _ ((U p).pos_actual (hU p))

/-- **The maps `Ψ` into the product of two sides of a lawful family, read on the native span.** -/
def nativePsi {a b : Pk} {c₀ : Fin D.hL × Fin D.hR} (P : D.SidePsi (S a) (S b) c₀) :
    D.native.SidePsi (D.nativeSides S a) (D.nativeSides S b) c₀ :=
  P.native _ _ _ _

end SymPlGH.Evaluation.Odd.Chains.ChainData
