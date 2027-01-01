module

public import SymPlGH.Evaluation.Odd.Record.StrandBasicPassages
public import SymPlGH.Evaluation.Odd.Chains.ChainData

/-!
# The passages of the strands of the chains through objects identified with the wire (Lemma 15.16)

Section 15 (one wire W, with the same seed and duality at both shores), Lemma 15.16 (the
chains `R : P W → W P` and `S : Q W → W Q`, with genuine unitary mates through `Wᵛ`, natural for the
products and the units of the probes; the joint crossing `C : P Q → Q P` passes the wire;
the vacuum projections of the probes are carried through the chains).

For one-shore chains (`ChainData`), the two strands are the probes of the two sides (`ChainData.side`: `false` the
probe `P` of the left chain, `true` the probe `Q` of the right chain), the two letters are the wire `W` and its dual
`Wᵛ` (`ChainData.letter`), and the passages of the strands through the letters are the chains `R`, `Rᵛ`, `S`, `Sᵛ`
(`ProbeSide.letterPassage`), natural for the products and the units of the strands (`letterPassage_mul`,
`letterPassage_unit`, `Alpha.side_laws`).

* `StrandBasicPassages.ofChainData`: for objects `Y x` identified with a letter by unitaries `φ x` (the opened charged
  letters, the letters of the other shore along the source identification of Section 15), the passages of the strands
  through `Y x` are the chains read through `φ x`; they are natural for the products and the units of the strands,
  for endomorphisms `v q` of the strands natural for the chains (the vacuum projections, Lemma 15.16), and for a
  passage `τ` of `P` through `Q` natural for the chains of the two strands in turn (the joint crossing, Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

namespace StrandBasicPassages

variable {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {act : ActualClass (bimMonoidalDagger (F := Fo))} (CD : ChainData (bimMonoidalDagger (F := Fo)) act)
  {ω : Type} (Y : ω → BimCat Fo) (k : ω → Bool) (φ : ∀ x, Y x ⟶ CD.letter (k x))
  (hφ : ∀ x, φ x ≫ bimMonoidalDagger.adjoint (φ x) = 𝟙 _)
  (hφ' : ∀ x, bimMonoidalDagger.adjoint (φ x) ≫ φ x = 𝟙 _)

/-- **The passage of a strand through an object identified with a letter**: the chain read through the unitary
`φ x`, `(1 ⊗ φ) R (φ^* ⊗ 1)`. -/
def chainPass (q : Bool) (x : ω) : Structure.Passage bimMonoidalDagger (CD.side q).probe.obj (Y x) :=
  ((CD.side q).letterPassage (k x)).restrictCarrier (φ x) (hφ x) (rule_of_coiso _ _ (hφ' x))

end StrandBasicPassages

end SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily
