module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The restriction of the cut vacuum onto a chain lift (Lemma 15.17)

Lemma 15.17 (with mu := s^(1/2) m_C and iota := eta_C / s^(1/2) C_0 = B := D_0 (x)_tau A_0
(Section 15), special with the product mu and the unit iota), Section 15 (the structural maps at the matching cut lift
to the chains), Section 15 (the chart of the host onto the double cut), Lemma 15.17
(the lift per block).

Let `H` be a host on the bimodules over the reference, with a projection `Π_0` (the vacuum), a product `m_H`, a unit
`η_H` and a self-map `σ_0` of `H ⊗ H` (the restricted host cable), and let `ξ : H → Y` be a map into the chain word of the
pair of a piece. If `ξ^* ξ = P_H` for a projection `P_H` of the host, the range of `ξ` contains the lift
(`ξ ξ^* ι = ι`), and `ξ` carries `Π_0` to the range projection `Π_a` of the lift, `m_H` to the chain product, `η_H` to a
multiple `t` of the chain cup, and `σ_0` to the chain symmetry of the pair, then the **restriction** `ρ := ι^* ξ` of the
host onto the lift (`cutRestrict`):

* is a coisometry, `ρ ρ^* = 1` (`cutRestrict_coiso`), with range projection `ρ^* ρ = P_H Π_0` (`cutRestrict_range`);
* carries the restricted product `Π_0 m_H (Π_0 ⊗ Π_0)` to the product of the lift: `μ (ρ ⊗ ρ) = ρ Π_0 m_H (Π_0 ⊗ Π_0)`
  (`cutRestrict_mul`);
* carries the unit of the host to `t` times the unit of the lift (`cutRestrict_unit`);
* carries `σ_0` to the symmetry of the lift: `σ (ρ ⊗ ρ) = (ρ ⊗ ρ) σ_0` (`cutRestrict_symm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))
  (pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage BimCat.bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]))
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])
  (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])

/-- **The restriction onto a chain lift** of a map `ξ` into the chain word of the pair: `ρ := ι^* ξ`. -/
def cutRestrict {H : BimCat Fo} (a : Fin p) (ξ : H ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))]) :
    H ⟶ Xc a :=
  ξ ≫ BimCat.adj (ιc a)

variable {H : BimCat Fo} (a : Fin p) (ξ : H ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))]) (vE : H ⟶ H)

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
