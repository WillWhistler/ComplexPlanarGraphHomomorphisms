module

public import SymPlGH.Source.Map.MapModTwoEdgeDimension

/-!
# Physical edges as paired dart classes

Two darts describe the same physical edge when they are equal or
exchanged by the map pairing. The relation is an equivalence for a
well-formed map, including loop edges and parallel edges.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation
open scoped Classical

/-- Two darts are equal or paired, so belong to the same physical edge. -/
def SamePhysicalEdge (code : MapCode)
    (first second : Fin code.dartCount) : Prop :=
  first = second ∨ first = code.pairing second

/-- Lying on the same physical edge is symmetric. -/
theorem samePhysicalEdge_symm
    (code : MapCode) (hwell : code.WellFormed)
    {first second : Fin code.dartCount}
    (hsame : code.SamePhysicalEdge first second) :
    code.SamePhysicalEdge second first := by
  rcases hsame with h | h
  · exact Or.inl h.symm
  · right
    rw [h, hwell.2.1]

/-- Lying on the same physical edge is transitive. -/
theorem samePhysicalEdge_trans
    (code : MapCode) (hwell : code.WellFormed)
    {first second third : Fin code.dartCount}
    (hfirst : code.SamePhysicalEdge first second)
    (hsecond : code.SamePhysicalEdge second third) :
    code.SamePhysicalEdge first third := by
  rcases hfirst with hfirst | hfirst
  · subst first
    exact hsecond
  rcases hsecond with hsecond | hsecond
  · subst second
    exact Or.inr hfirst
  · left
    rw [hfirst, hsecond, hwell.2.1]

/-- The two-dart physical-edge relation is the orbit relation of the
fixed-point-free pairing permutation. -/
theorem samePhysicalEdge_iff_pairingSameCycle
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    code.SamePhysicalEdge first second ↔
      (code.pairingPermutation hwell).SameCycle first second := by
  constructor
  · rintro (heq | heq)
    · subst second
      exact Equiv.Perm.SameCycle.rfl
    · have hstep :
          (code.pairingPermutation hwell).SameCycle
            second first := by
        refine ⟨1, ?_⟩
        simpa using heq.symm
      exact hstep.symm
  · intro hcycle
    obtain ⟨power, hpower, hvalue⟩ := hcycle.exists_pow_eq'
    have hsquare :
        (code.pairingPermutation hwell) ^ 2 = 1 := by
      simpa only [pow_two] using
        code.pairingPermutation_mul_self hwell
    have horder : orderOf
        (code.pairingPermutation hwell) ∣ 2 := by
      exact (orderOf_dvd_iff_pow_eq_one).2 hsquare
    have hle : orderOf
        (code.pairingPermutation hwell) ≤ 2 :=
      Nat.le_of_dvd (by omega) horder
    have hpowerTwo : power < 2 := by omega
    interval_cases power
    · exact Or.inl (by simpa using hvalue)
    · right
      have hpair : code.pairing first = second := by
        simpa using hvalue
      rw [← hpair, hwell.2.1]

end SymPlGH.Source.MapCode
