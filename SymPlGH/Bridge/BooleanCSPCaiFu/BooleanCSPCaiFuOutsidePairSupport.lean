module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGeneralDeleteWeight
/-!
# A second factor outside an antipodal support pair

The remaining compatible-geometry but incompatible-type case of
Cai–Fu Theorem 3.5 has one whole antipodal primitive block on the
first side and singleton factors on the second side. A nonzero
assignment of the grouped second factor outside the first pair
cannot fit any common two-point support envelope.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- A genuine two-point factor fixes any shared two-point envelope,
so a nonzero second value outside its support refutes pair support. -/
theorem caiFuPairSupport_false_of_twoPoint_outside
    {K Assignment : Type} [Zero K]
    (first second : Assignment → K)
    (hanchor : CaiFuTwoPointAnchor first)
    (outside : Assignment)
    (hfirstZero : first outside = 0)
    (hsecondValue : second outside ≠ 0) :
    ¬ CaiFuPairSupport first second := by
  rintro ⟨gamma, delta, hfirst, hsecond⟩
  obtain ⟨alpha, beta, hab, halpha, hbeta, _⟩ :=
    hanchor
  have hnotAlpha : outside ≠ alpha := by
    intro h
    rw [h] at hfirstZero
    exact halpha hfirstZero
  have hnotBeta : outside ≠ beta := by
    intro h
    rw [h] at hfirstZero
    exact hbeta hfirstZero
  rcases hfirst alpha halpha with hαγ | hαδ
  · rcases hfirst beta hbeta with hβγ | hβδ
    · exact hab (hαγ.trans hβγ.symm)
    · rcases hsecond outside hsecondValue with h | h
      · exact hnotAlpha (h.trans hαγ.symm)
      · exact hnotBeta (h.trans hβδ.symm)
  · rcases hfirst beta hbeta with hβγ | hβδ
    · rcases hsecond outside hsecondValue with h | h
      · exact hnotBeta (h.trans hβγ.symm)
      · exact hnotAlpha (h.trans hαδ.symm)
    · exact hab (hαδ.trans hβδ.symm)

end SymPlGH.Bridge
