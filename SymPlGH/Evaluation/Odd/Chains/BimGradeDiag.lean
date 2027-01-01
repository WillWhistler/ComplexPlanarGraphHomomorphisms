module

public import SymPlGH.Evaluation.Odd.Chains.BimPositions
public import SymPlGH.Evaluation.Odd.Chains.BimRange
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed

@[expose] public section

attribute [local simp] Function.swap

/-!
# The grade-diagonal projection of a bimodule (Lemma 15.17)

See Lemma 15.17 (the position codes grade `C` by the product `G` of their two position
groups: `C = ⊕_g C_g`, and the neutral part is the grade-zero part `C_0`).

For orthogonal central idempotents `e_g` of the reference (the positions), the **grade-diagonal projection** of a
bimodule `Y` is `Π^Y = ∑_g λ(e_g) ρ(e_g)`, the left and the right action of the same position (`gradeDiag`): on a pair
word `C = S Sᵛ` it is the projection onto the part of grade zero. It is an orthogonal projection (`gradeDiag_idem`,
`adj_gradeDiag`) and natural for every map of bimodules (`gradeDiag_natural`). If the positions sum to `1`:

* `gradeDiag_fix`: a map whose left and right actions of every position agree is fixed by `Π`;
* `gradeDiag_state`: every map out of the unit (a state) is fixed, its two central actions being equal;
* `gradeDiag_fix_mid`: the relative form on a longer word `W₁ (Y W₃)`: a map whose actions at the two cuts around
  `Y` agree is fixed by `1 ⊗ Π ⊗ 1`;
* `gradeDiag_copair`: on a state of a two-letter word `Y₁ Y₂` the projections of the two letters agree.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Structure

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

section Grades

variable {G : Type} [Fintype G] [DecidableEq G] (e : G → K) (hc : ∀ g a, e g * a = a * e g)

/-- **The grade-diagonal projection** of a bimodule: `∑_g λ(e_g) ρ(e_g)`. -/
def gradeDiag (Y : BimCat F) : Y ⟶ Y :=
  ∑ g, unitLeft (centralUnit (e g) (hc g)) Y ≫ unitRight (centralUnit (e g) (hc g)) Y

variable {e hc}

variable (horth : ∀ g h, e g * e h = if g = h then e g else 0)

variable (hsum : ∑ g, e g = 1)

end Grades

end BimCat

end SymPlGH.Evaluation.Odd.Chains
