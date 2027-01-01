module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGoodWeightExactFactors

/-!
# Choosing a third physical port

Two distinct witness ports leave a third physical port when arity
exceeds two. That port is either inside their common block or in a
different common block, allowing the two deletion lemmas to cover
the two geometric cases.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- A finite physical port type of arity above two has a port
different from any specified pair of ports. -/
theorem caiFu_exists_third_port
    {Port : Type} [Fintype Port]
    (hcard : 2 < Fintype.card Port)
    (same different : Port)
    (hdistinct : same ≠ different) :
    ∃ removed : Port,
      removed ≠ same ∧ removed ≠ different := by
  classical
  by_contra hnone
  push Not at hnone
  have hsub : (Finset.univ : Finset Port) ⊆
      {same, different} := by
    intro port _
    by_cases hsame : port = same
    · simp [hsame]
    · have hdifferent : port = different := by
        by_contra hdifferent
        exact hdifferent (hnone port hsame)
      simp [hdifferent]
  have hbound := Finset.card_le_card hsub
  have hpair : ({same, different} : Finset Port).card = 2 := by
    simp [hdistinct]
  simp only [Finset.card_univ, hpair] at hbound
  omega

/-- Two distinct local witness ports and total arity above two
give either a third port in their block or a port in another block. -/
theorem caiFu_third_port_inside_or_outside
    {Port : Type} [Fintype Port]
    (coarse : Setoid Port)
    (block : Quotient coarse)
    (hcard : 2 < Fintype.card Port)
    (same different : caiFuPartitionPorts coarse block)
    (hdistinct : same ≠ different) :
    (∃ removed : caiFuPartitionPorts coarse block,
      removed ≠ same ∧ removed ≠ different) ∨
    (∃ removed : Port,
      Quotient.mk coarse removed ≠ block) := by
  classical
  have hphysical : same.val ≠ different.val := by
    intro h
    exact hdistinct (Subtype.ext h)
  obtain ⟨removed, hsame, hdifferent⟩ :=
    caiFu_exists_third_port hcard same.val different.val
      hphysical
  by_cases hblock : Quotient.mk coarse removed = block
  · left
    refine ⟨⟨removed, hblock⟩, ?_, ?_⟩
    · intro h
      exact hsame (congrArg Subtype.val h)
    · intro h
      exact hdifferent (congrArg Subtype.val h)
  · exact Or.inr ⟨removed, hblock⟩

end SymPlGH.Bridge
