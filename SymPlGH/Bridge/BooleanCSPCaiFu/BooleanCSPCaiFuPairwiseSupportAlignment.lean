module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveBlockPrimitivity
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCommonSupportRegrouping
/-!
# Aligning pairwise Cai–Fu support on a common block

A nonzero primitive factor with two distinct support points fixes the
unordered antipodal pair for that block. Any pairwise compatible
factorization containing that factor must use the same pair, up to
exchange of the two points. Consequently its companions in two
pairwise comparisons share one common two-point support set. This
is the local algebraic alignment used in Cai–Fu Lemma 2.25.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Two distinct assignments contained in another two-element set
exhaust that set, up to swapping its order. -/
theorem caiFuTwoPointPair_uniqueUpToSwap
    {Assignment : Type}
    (alpha beta gamma delta : Assignment)
    (hdistinct : alpha ≠ beta)
    (halpha : alpha = gamma ∨ alpha = delta)
    (hbeta : beta = gamma ∨ beta = delta) :
    (alpha = gamma ∧ beta = delta) ∨
      (alpha = delta ∧ beta = gamma) := by
  rcases halpha with hα | hα <;>
    rcases hbeta with hβ | hβ
  · exact False.elim (hdistinct (hα.trans hβ.symm))
  · exact Or.inl ⟨hα, hβ⟩
  · exact Or.inr ⟨hα, hβ⟩
  · exact False.elim (hdistinct (hα.trans hβ.symm))

/-- If one factor is nonzero at both of its distinct support points,
its pairwise compatibility with two other factors aligns all three
on that same two-point set. -/
theorem caiFuPairwiseTwoPointSupport_alignOnAnchor
    {K Assignment : Type} [Zero K]
    (first second third : Assignment → K)
    (alpha beta : Assignment)
    (hdistinct : alpha ≠ beta)
    (hfirstAlpha : first alpha ≠ 0)
    (hfirstBeta : first beta ≠ 0)
    (hfirstSupport : ∀ bits : Assignment,
      first bits ≠ 0 → bits = alpha ∨ bits = beta)
    (hfirstSecond : ∃ gamma delta : Assignment,
      (∀ bits, first bits ≠ 0 →
        bits = gamma ∨ bits = delta) ∧
      (∀ bits, second bits ≠ 0 →
        bits = gamma ∨ bits = delta))
    (hfirstThird : ∃ gamma delta : Assignment,
      (∀ bits, first bits ≠ 0 →
        bits = gamma ∨ bits = delta) ∧
      (∀ bits, third bits ≠ 0 →
        bits = gamma ∨ bits = delta)) :
    (∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta) ∧
    (∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta) ∧
    (∀ bits, third bits ≠ 0 →
      bits = alpha ∨ bits = beta) := by
  obtain ⟨gamma, delta, hfirstFG, hsecondFG⟩ :=
    hfirstSecond
  obtain ⟨epsilon, zeta, hfirstFH, hthirdFH⟩ :=
    hfirstThird
  have hpairFG := caiFuTwoPointPair_uniqueUpToSwap
    alpha beta gamma delta hdistinct
      (hfirstFG alpha hfirstAlpha)
      (hfirstFG beta hfirstBeta)
  have hpairFH := caiFuTwoPointPair_uniqueUpToSwap
    alpha beta epsilon zeta hdistinct
      (hfirstFH alpha hfirstAlpha)
      (hfirstFH beta hfirstBeta)
  refine ⟨hfirstSupport, ?_, ?_⟩
  · intro bits hvalue
    rcases hsecondFG bits hvalue with h | h
    · rcases hpairFG with ⟨hα, _⟩ | ⟨_, hβ⟩
      · exact Or.inl (h.trans hα.symm)

      · exact Or.inr (h.trans hβ.symm)
    · rcases hpairFG with ⟨_, hβ⟩ | ⟨hα, _⟩
      · exact Or.inr (h.trans hβ.symm)
      · exact Or.inl (h.trans hα.symm)
  · intro bits hvalue
    rcases hthirdFH bits hvalue with h | h
    · rcases hpairFH with ⟨hα, _⟩ | ⟨_, hβ⟩
      · exact Or.inl (h.trans hα.symm)
      · exact Or.inr (h.trans hβ.symm)
    · rcases hpairFH with ⟨_, hβ⟩ | ⟨hα, _⟩
      · exact Or.inr (h.trans hβ.symm)
      · exact Or.inl (h.trans hα.symm)

/-- Two factors admit a common two-point support envelope. The
concrete compatible-type clauses imply this after regrouping. -/
def CaiFuPairSupport
    {K Assignment : Type} [Zero K]
    (first second : Assignment → K) : Prop :=
  ∃ alpha beta : Assignment,
    (∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta) ∧
    (∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)

/-- The pairwise support relation of two factors is symmetric. -/
theorem CaiFuPairSupport.symm
    {K Assignment : Type} [Zero K]
    {first second : Assignment → K}
    (hpair : CaiFuPairSupport first second) :
    CaiFuPairSupport second first := by
  obtain ⟨alpha, beta, hfirst, hsecond⟩ := hpair
  exact ⟨alpha, beta, hsecond, hfirst⟩

/-- A factor with two nonzero, distinct support points fixes the
common support pair for both of its pairwise companions. -/
def CaiFuTwoPointAnchor
    {K Assignment : Type} [Zero K]
    (factor : Assignment → K) : Prop :=
  ∃ alpha beta : Assignment,
    alpha ≠ beta ∧ factor alpha ≠ 0 ∧
      factor beta ≠ 0 ∧
      ∀ bits, factor bits ≠ 0 →
        bits = alpha ∨ bits = beta

/-- A two-point anchor whose patterns differ at every Boolean port,
as in the generalized-equality class of Cai–Fu's paper. -/
def CaiFuAntipodalTwoPointAnchor
    {K Port : Type} [Zero K]
    (factor : (Port → Fin 2) → K) : Prop :=
  ∃ alpha beta : Port → Fin 2,
    (∀ port, alpha port ≠ beta port) ∧
    alpha ≠ beta ∧ factor alpha ≠ 0 ∧
      factor beta ≠ 0 ∧
      ∀ bits, factor bits ≠ 0 →
        bits = alpha ∨ bits = beta

/-- An antipodal two-point anchor of a factor is a two-point anchor. -/
theorem CaiFuAntipodalTwoPointAnchor.to_two_point_anchor
    {K Port : Type} [Zero K]
    {factor : (Port → Fin 2) → K}
    (hanchor : CaiFuAntipodalTwoPointAnchor factor) :
    CaiFuTwoPointAnchor factor := by
  obtain ⟨alpha, beta, _, hne, hα, hβ, hsupport⟩ :=
    hanchor
  exact ⟨alpha, beta, hne, hα, hβ, hsupport⟩

/-- The concrete compatible-type alternatives imply a pairwise
support envelope for the two regrouped factors. -/
theorem caiFuGroupedFactors_pairSupport_of_fineCompatibility
    {K Port : Type} [Field K] [Fintype Port]
    (first second common : Setoid Port)
    (hfirst : ∀ {left right : Port},
      first.r left right → common.r left right)
    (hsecond : ∀ {left right : Port},
      second.r left right → common.r left right)
    (factorFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (factorSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (block : Quotient common)
    (hcompatible : ∃ alpha beta,
      CaiFuFineFactorPairCompatible first common hfirst
        factorFirst block alpha beta ∧
      CaiFuFineFactorPairCompatible second common hsecond
        factorSecond block alpha beta) :
    CaiFuPairSupport
      (caiFuGroupedPartitionFactor first common hfirst
        factorFirst block)
      (caiFuGroupedPartitionFactor second common hsecond
        factorSecond block) := by
  obtain ⟨alpha, beta, hfirstCompatible,
    hsecondCompatible⟩ := hcompatible
  exact ⟨alpha, beta,
    fun bits hvalue =>
      caiFuGroupedPartitionFactor_twoPointSupport
        first common hfirst factorFirst block
        alpha beta hfirstCompatible bits hvalue,
    fun bits hvalue =>
      caiFuGroupedPartitionFactor_twoPointSupport
        second common hsecond factorSecond block
        alpha beta hsecondCompatible bits hvalue⟩

end SymPlGH.Bridge
