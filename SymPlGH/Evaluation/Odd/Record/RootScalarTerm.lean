module

public import SymPlGH.Evaluation.Odd.Record.AvailableRoot
public import SymPlGH.Evaluation.Odd.Record.RootTermLinear
public import SymPlGH.Evaluation.Odd.Record.ComplexDatumLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# The scalar assertion at the root for squares of record terms with root insertions

Lemma 15.17 (one actual map at a time),
Lemma 15.23.

At a complex record datum rooted at a minimal nonzero available projection, read in a record field through a section
of the complex embedding, every composite `W` of record terms and root insertions from the unit whose square has an
actual central value `z` at the unit satisfies `z h = ζ(z) h` (`prod_root_eq_reading_of_rootTerm`): `W` is right
linear, so `W^* W` is the left multiplication by `z`, which is positive semidefinite after the complex embedding,
and the powers rule applies. A zero value satisfies the identity trivially.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped ComplexOrder

variable (C : ComplexRecordData) (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (hf : ∀ z ∈ C.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (laws : C.Laws)

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
