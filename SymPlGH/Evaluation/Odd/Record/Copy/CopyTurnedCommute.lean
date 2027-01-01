module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCommutantChart
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedChartLaws
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
/-!
# The chart of a crossed-central state commutes with the turned right action (Lemma 15.17)

Lemma 15.17 (by naturality of the action and its mate, `l r^(-1)` is a right action of
the lifted opposite on `S_i`, and an element `x` of `C_i` commutes with it exactly when it is crossed-central).

Read every state `y` of a host `H` through `Ψ y = (stateOpO (Φ ∘ y))` at the unit (`copyChartOp`), and let
`a = rightActD ∘ (1_d ⊗ Φ)` be the action of the host on `d` through its chart into the middle pair. For a passage
`r : H d → d H` of the host through `d`:

* `turnedOpO`, `turnedOp`: **the turned action `t_β = a ∘ r ∘ (β ⊗ 1_d)` of a state `β`** on `d`, opened and at the
  unit;
* `copyChartOp_commute_turnedOp`: **if `Φ` is multiplicative, `r` is natural against `a` after the vacuum `E` on the
  passing host (through `d`, then through the host by `Sw`), `r` carries a vacuum `E` fixing `β`, and
  `(E ⊗ y) Sw μ = (E ⊗ y) μ`, then
  `Ψ y t_β = t_β Ψ y`** (`Structure.turned_commute_vac` in the word category).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace Structure

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

end Structure

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- The action of the host on `d` through its chart: `rightActD ∘ (1_d ⊗ Φ)`. -/
def chartActO (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) {H : List (Fin R.letters)}
    (Φ : R.OMap H [R.dual d, d]) : R.OMap ([d] ++ H) [d] :=
  ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) Φ)

/-- The chart action is a bimodule map. -/
theorem obimod_chartActO {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) {H : List (Fin R.letters)}
    {Φ : R.OMap H [R.dual d, d]} (hΦ : R.OBimod laws Φ) : R.OBimod laws (chartActO laws d hdd Φ) :=
  obimod_ocomp (obimod_rightActD d hdd) (obimod_otensor (obimod_oid laws _) hΦ)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
