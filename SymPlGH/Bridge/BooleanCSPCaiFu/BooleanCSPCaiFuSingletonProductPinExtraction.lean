module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWholeFactorSupportConverse

/-!
# Antipodal support forces a nonzero singleton product to pin

A product of unary Boolean factors has Cartesian support. On at
least two physical ports it cannot have two antipodal support
points without also having a mixed support point. Thus if its
support lies in one antipodal pair and the product is nonzero, all
unary factors are pinned coherently to one point of that pair.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Replace exactly one physical Boolean port of an assignment. -/
noncomputable def caiFuReplaceOnePort
    {Port : Type} (bits : Port → Fin 2)
    (selected : Port) (state : Fin 2) : Port → Fin 2 := by
  classical
  exact fun port => if port = selected then state else bits port

/-- Replacing one port sets the selected port to the new state. -/
@[simp] theorem caiFuReplaceOnePort_selected
    {Port : Type} (bits : Port → Fin 2)
    (selected : Port) (state : Fin 2) :
    caiFuReplaceOnePort bits selected state selected = state := by
  simp [caiFuReplaceOnePort]

/-- Replacing one port keeps the other ports. -/
theorem caiFuReplaceOnePort_other
    {Port : Type} (bits : Port → Fin 2)
    (selected other : Port) (state : Fin 2)
    (hother : other ≠ selected) :
    caiFuReplaceOnePort bits selected state other =
      bits other := by
  simp [caiFuReplaceOnePort, hother]

/-- On a port type with at least two points, every selected port
has a distinct other port. -/
theorem caiFuOtherPort_of_two
    {Port : Type}
    (hports : ∃ first second : Port,
      first ≠ second)
    (selected : Port) :
    ∃ other : Port, other ≠ selected := by
  obtain ⟨first, second, hdistinct⟩ := hports
  by_cases hfirst : first = selected
  · exact ⟨second, by
      intro hsecond
      exact hdistinct (hfirst.trans hsecond.symm)⟩
  · exact ⟨first, hfirst⟩

/-- Changing one bit of one antipodal pattern leaves the two-point
antipodal pair when another physical port is present. -/
theorem caiFuReplaceOnePort_outsideAntipodal
    {Port : Type}
    (alpha beta : Port → Fin 2)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (selected other : Port)
    (hother : other ≠ selected)
    (state : Fin 2)
    (hchanged : state ≠ alpha selected) :
    caiFuReplaceOnePort alpha selected state ≠ alpha ∧
      caiFuReplaceOnePort alpha selected state ≠ beta := by
  constructor
  · intro heq
    exact hchanged (by
      simpa only [caiFuReplaceOnePort_selected]
        using congrFun heq selected)
  · intro heq
    exact hantipodal other (by
      simpa only [caiFuReplaceOnePort_other
        alpha selected other state hother]
        using congrFun heq other)

/-- A nonzero unary product contained in an antipodal support pair
is pinned to one pair member on every physical port. -/
theorem caiFuSingletonFactorProduct_antipodalSupport_pinned
    {K Port : Type} [Field K] [Fintype Port]
    (unary : Port → Fin 2 → K)
    (alpha beta : Port → Fin 2)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hports : ∃ first second : Port,
      first ≠ second)
    (hsupport : ∀ bits,
      caiFuSingletonFactorProduct unary bits ≠ 0 →
        bits = alpha ∨ bits = beta)
    (hnonzero : ∃ bits,
      caiFuSingletonFactorProduct unary bits ≠ 0) :
    ∃ pinned : Port → Fin 2,
      (pinned = alpha ∨ pinned = beta) ∧
      ∀ port state, unary port state ≠ 0 →
        state = pinned port := by
  classical
  obtain ⟨reference, hreferenceValue⟩ := hnonzero
  have hreferencePair := hsupport reference hreferenceValue
  refine ⟨reference, hreferencePair, ?_⟩
  intro selected state hstate
  by_contra hchanged
  let changed := caiFuReplaceOnePort reference selected state
  have hreferenceFactor : ∀ port,
      unary port (reference port) ≠ 0 := by
    intro port
    exact (Finset.prod_ne_zero_iff.mp hreferenceValue)
      port (Finset.mem_univ port)
  have hchangedValue :
      caiFuSingletonFactorProduct unary changed ≠ 0 := by
    unfold caiFuSingletonFactorProduct
    apply Finset.prod_ne_zero_iff.mpr
    intro port _
    by_cases hport : port = selected
    · subst port
      simpa [changed] using hstate
    · simpa [changed, caiFuReplaceOnePort_other,
        hport] using hreferenceFactor port
  obtain ⟨other, hother⟩ :=
    caiFuOtherPort_of_two hports selected
  rcases hreferencePair with hrefAlpha | hrefBeta
  · have houtside :=
      caiFuReplaceOnePort_outsideAntipodal
        alpha beta hantipodal selected other hother
        state (by simpa [hrefAlpha] using hchanged)
    have hchangedEq : changed =
        caiFuReplaceOnePort alpha selected state := by
      simp [changed, hrefAlpha]
    rcases hsupport changed hchangedValue with h | h
    · exact houtside.1 (hchangedEq.symm.trans h)
    · exact houtside.2 (hchangedEq.symm.trans h)
  · have houtside :=
      caiFuReplaceOnePort_outsideAntipodal
        beta alpha (fun port =>
          Ne.symm (hantipodal port))
        selected other hother state
        (by simpa [hrefBeta] using hchanged)
    have hchangedEq : changed =
        caiFuReplaceOnePort beta selected state := by
      simp [changed, hrefBeta]
    rcases hsupport changed hchangedValue with h | h
    · exact houtside.2 (hchangedEq.symm.trans h)
    · exact houtside.1 (hchangedEq.symm.trans h)

end SymPlGH.Bridge
