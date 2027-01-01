module

public import SymPlGH.Paper.Section21ClosureSides
public import SymPlGH.Paper.Section21ClosureSignatureSet

/-!
# Lemma 21.1 as printed

`SymPlGH.Paper.SidesClosure.closure_of_sides_gadget_values_full`: Lemma 21.1 (the closure of the
gadget values) for both collections of binaries of Section 21: (a) the binary gadget values
between the two sides of a block, with the gadgets with sides with two terminals and with one
terminal, and (b) the binary gadget values of a signature set on a finite set `Ω`.

* `limits_of_sides_oneTerminal`: the first assertion of Lemma 21.1 in situation (a) for the
  gadgets with sides with one terminal: the value of such a gadget, with limits of gadget values
  in its slots, is a limit of gadget values with one terminal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.SidesClosure

open PlanarCounting.Statement SymPlGH.TwoSorted
open SymPlGH MvPolynomial PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped BigOperators Classical

section OneTerminal

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
  {K : Type} [Field K] (σ : Qbar →+* K)
local notation "Dom" => crossDomains l r

/-- The value with one terminal of a gadget with sides: the second terminal, on the other side,
is summed over its side with its weight. -/
def sidesValueOne {s : Fin 2} {V E : Type} [Fintype V] [Fintype E] (G : TwoTerminal V E)
    (tag : V → Fin 2)
    (w : ∀ e, Dom (extend s (1 - s) tag (G.src e)) × Dom (extend s (1 - s) tag (G.dst e)) → K)
    (ω : ∀ u, Dom (extend s (1 - s) tag u) → K) (x : Dom s) : K :=
  ∑ y : Dom (1 - s), sidesValue G tag w ω (x, y)

/-- Summing the second terminal carries the scalar multiples of the binary gadget values from
`s` to the other side onto the gadget values with one terminal on `s`. -/
theorem colSum_image_gadgetCone_subset (s : Fin 2) :
    polynomialTupleMap (fun x : Dom s => ∑ y : Dom (1 - s), X (x, y)) ''
        gadgetCone D σ s (1 - s) ⊆ unaryCone D σ s := by
  rintro _ ⟨_, ⟨⟨k, A⟩, rfl⟩, rfl⟩
  refine ⟨⟨k, A⟩, funext fun x => ?_⟩
  simp only [polynomialTupleMap, map_sum, MvPolynomial.eval_X, Finset.mul_sum]

/-- **Lemma 21.1, first assertion, in situation (a), for the gadgets with one terminal.** Let
`G` be a gadget with sides of the block whose terminal is on the side `s` (a plane two-terminal
graph whose second terminal, on the other side, is summed). If every edge carries a limit of
binary gadget values of its own kind and every vertex, terminals included, a limit of gadget
values with one terminal on its side, then the value of `G` with one terminal is a limit of
gadget values with one terminal on `s`. -/
theorem limits_of_sides_oneTerminal {s : Fin 2} {V E : Type} [Fintype V] [Fintype E]
    (G : TwoTerminal V E) (plane : PlanarEdgeGadget G) (tag : V → Fin 2)
    (w : ∀ e, Dom (extend s (1 - s) tag (G.src e)) × Dom (extend s (1 - s) tag (G.dst e)) → K)
    (hw : ∀ e, w e ∈ polynomialClosure
      (gadgetCone D σ (extend s (1 - s) tag (G.src e)) (extend s (1 - s) tag (G.dst e))))
    (ω : ∀ u, Dom (extend s (1 - s) tag u) → K)
    (hω : ∀ u, ω u ∈ polynomialClosure (unaryCone D σ (extend s (1 - s) tag u))) :
    sidesValueOne G tag w ω ∈ polynomialClosure (unaryCone D σ s) := by
  let P : Dom s → MvPolynomial (Dom s × Dom (1 - s)) K := fun x => ∑ y : Dom (1 - s), X (x, y)
  have two := limits_of_sides D σ G plane tag w hw ω hω
  have img := polynomialTupleMap_closure_image P (gadgetCone D σ s (1 - s)) ⟨_, two, rfl⟩
  have read : polynomialTupleMap P (sidesValue G tag w ω) = sidesValueOne G tag w ω := by
    funext x
    simp only [polynomialTupleMap, P, map_sum, MvPolynomial.eval_X, sidesValueOne]
  rw [read] at img
  exact polynomialClosure_mono (colSum_image_gadgetCone_subset D σ s) img

end OneTerminal

/-- **Lemma 21.1 (the closure of the gadget values)**, as printed, for both collections of
binaries. The value of a gadget whose edges and vertex weights are replaced by limits of the
corresponding gadget values is a limit of gadget values; and if `F` is a limit of gadget values,
so is every `F'` obtained from `F` multiplicatively.

(a) For the gadget values between the two sides of a block `D` (read in any field `K` through
`σ`): the first assertion for the gadgets with sides with two terminals (the value is a limit of
binary gadget values) and with one terminal (the value is a limit of gadget values with one
terminal), and the second assertion for the binaries and for the gadget values with one terminal
(`closure_of_sides_gadget_values`, `limits_of_sides_oneTerminal`).

(b) For a signature set `sig` on a finite set `Ω`: for the gadgets of `sig` with any number of
terminals, with two (the closure `𝓑ᶜˡ` of the binary gadget values) and with one, and the
multiplicative clause for binaries and unaries (`SignatureClosure.closure_of_gadget_values`). -/
theorem closure_of_sides_gadget_values_full :
    (∀ {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
      {K : Type} [Field K] (σ : Qbar →+* K),
      type_of% (closure_of_sides_gadget_values_core D σ) ∧
      (∀ {s : Fin 2} {V E : Type} [Fintype V] [Fintype E] (G : TwoTerminal V E),
        PlanarEdgeGadget G → ∀ (tag : V → Fin 2)
        (w : ∀ e, crossDomains l r (extend s (1 - s) tag (G.src e)) ×
          crossDomains l r (extend s (1 - s) tag (G.dst e)) → K),
        (∀ e, w e ∈ polynomialClosure
          (gadgetCone D σ (extend s (1 - s) tag (G.src e)) (extend s (1 - s) tag (G.dst e)))) →
        ∀ ω : ∀ u, crossDomains l r (extend s (1 - s) tag u) → K,
        (∀ u, ω u ∈ polynomialClosure (unaryCone D σ (extend s (1 - s) tag u))) →
        sidesValueOne G tag w ω ∈ polynomialClosure (unaryCone D σ s))) ∧
    (∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (sig : ℕ → Set (SignatureClosure.Tensor Ω)),
      type_of% (SignatureClosure.closure_of_gadget_values (sig := sig))) :=
  ⟨fun D _ _ σ => ⟨closure_of_sides_gadget_values_core D σ,
      fun G plane tag w hw ω hω => limits_of_sides_oneTerminal D σ G plane tag w hw ω hω⟩,
    fun sig => SignatureClosure.closure_of_gadget_values (sig := sig)⟩

end SymPlGH.Paper.SidesClosure
