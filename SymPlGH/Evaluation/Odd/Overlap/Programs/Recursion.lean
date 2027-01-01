module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.PinChains

/-!
# The recursion of (Section 15)

See Section 15.

* Step 1 (`Step1Reduction`) gives data with full one-site marginals.
* Steps 2–3 (`ResolvedStep`): when some site type is resolvable in the pin convention
  (`¬ PinUnresolved`), every site type is resolved at once by a resolution with the largest available
  number of terms. The overlap is summed over the points of the resolutions; every term and every
  witness test is an overlap over the corner sites, whose measure `siteMeasure` is smaller, and whose
  spinors again have full marginals (fullness after conditioning, by maximality).
* Steps 4–5 (`TerminalCase`): when every site type is unresolved in the pin convention, it is
  geometrically unresolved, and the overlap is computed directly.

`overlapPartExists_of_steps`: part (a) for all data, by induction on `siteMeasure`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open PlanarCounting.Statement (ExactFieldPresentation)

/-- Part (a) for all data with full marginals below a measure. -/
def OverlapBelow (n : ℕ) : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → siteMeasure S < n → Nonempty (OverlapProgram spinors conj)

/-- **The resolution step** (Theorem 15.22): with full marginals and a site type that is
resolvable in the pin convention, the overlap program exists when it exists for all data of smaller
measure. -/
def ResolvedStep : Prop :=
  ∀ (n : ℕ), OverlapBelow n →
    ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
      (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
      FullMarginals spinors conj → siteMeasure S = n → (∃ t, ¬ PinUnresolved C t) →
      Nonempty (OverlapProgram spinors conj)

/-- Unresolved in the pin convention implies geometrically unresolved. -/
theorem PinUnresolved.geometrically_unresolved {L : ExactFieldPresentation} {S : SiteAlphabet}
    {conj : L.K →+* L.K} {C : ActualCollection L S conj} {t : Fin S.types} (h : PinUnresolved C t) :
    GeometricallyUnresolved C t :=
  fun L' ι conj' hι hconj' hemb m r hr =>
    h m ⟨L', conj', ι, _, PinChain.map C ι conj' hι hconj' hemb, r, hr⟩

/-- Given the resolved step and the terminal case, the overlap programs exist at every size. -/
theorem overlapBelow_all (hr : ResolvedStep) (ht : TerminalCase) :
    ∀ n, OverlapBelow n := by
  intro n
  induction n with
  | zero => intro L S conj C spinors _ _ h; omega
  | succ n ih =>
    intro L S conj C spinors hsp hfull hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact ih conj C spinors hsp hfull h
    · by_cases hall : ∀ t, PinUnresolved C t
      · exact ht conj C spinors hsp hfull fun t => (hall t).geometrically_unresolved
      · exact hr n ih conj C spinors hsp hfull h (not_forall.mp hall)

/-- **Theorem 15.22 from the resolution steps.** -/
theorem overlapPartExists_of_steps (h1 : Step1Reduction) (hr : ResolvedStep) (ht : TerminalCase) :
    OverlapPartExists := by
  intro L S conj C spinors hsp
  obtain ⟨L', S', conj', C', spinors', hsp', hfull, reduce⟩ := h1 conj C spinors hsp
  exact reduce (overlapBelow_all hr ht (siteMeasure S' + 1) conj' C' spinors' hsp' hfull
    (Nat.lt_succ_self _))

end SymPlGH.Evaluation.Odd.Overlap
