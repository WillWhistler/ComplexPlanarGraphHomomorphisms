module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOutsidePairSupport

/-!
# An outside assignment survives a third-port deletion

In Cai–Fu Theorem 3.5's finer-singleton mismatch case, the
second grouped factor has a nonzero assignment outside the first
block's antipodal support pair. Matching and differing witness
ports keep that assignment outside the projected pair after any
third port is deleted. Consequently the contracted first factor
vanishes at the projected outside assignment.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- A matching and a differing witness port keep an outside
assignment distinct from both antipodal support points after
deleting a third port. -/
theorem caiFuOutsideAntipodalPair_deleteThird
    {Port : Type}
    (alpha antipode outside : Port → Fin 2)
    (hantipodal : ∀ port,
      alpha port ≠ antipode port)
    (same different removed : Port)
    (hsame : alpha same = outside same)
    (hdifferent : alpha different ≠ outside different)
    (hsameRemoved : same ≠ removed)
    (hdifferentRemoved : different ≠ removed) :
    caiFuWithoutPort removed outside ≠
        caiFuWithoutPort removed alpha ∧
      caiFuWithoutPort removed outside ≠
        caiFuWithoutPort removed antipode := by
  constructor
  · intro h
    exact hdifferent
      (congrFun h ⟨different, hdifferentRemoved⟩).symm
  · intro h
    have hsameProjected :=
      congrFun h ⟨same, hsameRemoved⟩
    exact hantipodal same
      (hsame.trans hsameProjected)

/-- Every assignment outside an antipodal support pair has both
one matching and one differing coordinate relative to the first
support point. These are the two coordinates retained in the
published arity-reduction argument. -/
theorem caiFuOutsideAntipodalPair_witnessPorts
    {Port : Type}
    (alpha antipode outside : Port → Fin 2)
    (hantipodal : ∀ port,
      alpha port ≠ antipode port)
    (houtsideAlpha : outside ≠ alpha)
    (houtsideAntipode : outside ≠ antipode) :
    ∃ same different : Port,
      same ≠ different ∧
      alpha same = outside same ∧
      alpha different ≠ outside different := by
  obtain ⟨same, different, hdistinct,
      hsame, hdifferent⟩ :=
    caiFuDistinctAntipodalPairs_witnessPorts
      outside alpha antipode hantipodal
      houtsideAlpha houtsideAntipode
  exact ⟨same, different, hdistinct,
    hsame.symm, Ne.symm hdifferent⟩

/-- The contracted antipodal factor vanishes at any projected
outside assignment whose two mismatch witnesses survive. -/
theorem caiFuDeletePortUnary_outsideAntipodal_zero
    {K Port : Type} [Field K]
    (factor : (Port → Fin 2) → K)
    (alpha antipode outside : Port → Fin 2)
    (hantipodal : ∀ port,
      alpha port ≠ antipode port)
    (hsupport : ∀ bits, factor bits ≠ 0 →
      bits = alpha ∨ bits = antipode)
    (same different removed : Port)
    (hsame : alpha same = outside same)
    (hdifferent : alpha different ≠ outside different)
    (hsameRemoved : same ≠ removed)
    (hdifferentRemoved : different ≠ removed)
    (weight : K) :
    caiFuDeletePortUnary factor removed weight
      (caiFuWithoutPort removed outside) = 0 := by
  obtain ⟨hnotAlpha, hnotAntipode⟩ :=
    caiFuOutsideAntipodalPair_deleteThird
      alpha antipode outside hantipodal
      same different removed hsame hdifferent
      hsameRemoved hdifferentRemoved
  by_contra hvalue
  rcases caiFuDeletePortUnary_support
    factor alpha antipode removed hsupport weight
    (caiFuWithoutPort removed outside) hvalue with
    hα | hβ
  · exact hnotAlpha hα
  · exact hnotAntipode hβ

end SymPlGH.Bridge
